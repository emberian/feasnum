//! Bounded search for refutations of `T1[S^n 0]` in the six-rule implication/universal
//! calculus `Ax, Hyp, Lam (ImpI), Gen (AllI), Mp (ImpE), Inst (AllE)`. Logical shape is unified
//! before looking at terms. A failed test in a relaxation is an admissible branch cut.
//!
//! Scope of every "excluded_through" line this module prints:
//! - The proofs enumerated use those six rules only. `Types::translate` is `unreachable!` on any
//!   other connective. The kernel's `And`, `Or`, `Iff`, `Ex`, `BotE` and `BotC` rules are outside
//!   the search space, so a minimum here is a minimum over six-rule proofs. No theorem in this
//!   repository says that the other rules cannot shorten a refutation.
//! - `symbols` and `bytes` use all eight axioms of `t1_theory`. `dag`, `tree`, `prop-dag` and
//!   `prop-tree` use `Zero0`, `Step0`, `NotTheta` only.
//! - `bytes` is the length of `stream::encode_stream` on the proof, which writes every conclusion
//!   and hypothesis formula. It is not the length of the shortest stream `verify_stream` accepts:
//!   the verifier rebuilds the axioms itself, and `teeth` below checks a 12-byte accepted
//!   refutation of `T1[0]` against the encoder's 23.
//! - What the exhaustion rests on, per metric:
//!   * all metrics: `Types` shape unification (every six-rule proof has a shape typing) and
//!     `bound`, a lower bound on the cost of any completion of a partial skeleton. For bytes,
//!     `bound` charges 2 per `Ax`/`Hyp` record and 3 per other record, which are the least
//!     lengths `encode_stream` writes for those records, and `mandatory_bytes` charges the header
//!     and the formulas of the axioms every refutation must use.
//!   * `symbols`: `concrete_filter` (Robinson unification on elimination-only skeletons; it
//!     keeps every skeleton containing `Hyp`, `Gen` or `Lam`) and then `Stock::complete`.
//!   * `bytes`: `concrete_filter` only. `Stock` is not called. A skeleton with `Hyp`, `Gen` or
//!     `Lam` inside the budget is counted as unresolved, not excluded.
//!   * `dag`/`tree` at or above the direct bound (`2n+4`, `3n+3`): `trace`, `concrete_filter`
//!     and `fo_complete` with `depths_possible`.
//!   * `dag`/`tree` below the direct bound: the `b-4` split. A proof below the direct bound
//!     needs a hypothesis, a discharge, a generalisation and two instantiations; the search
//!     enumerates propositional skeletons with budget `b-4` (`trace` with quantifier rules
//!     erased) and `decorations` re-inserts `Gen`/`Inst` chains up to `b` lines, checking each
//!     candidate by `trace` and `fo_complete`. That the erasure loses no proof, and that
//!     `depths_possible` rejects no solvable system, are arguments in comments here.
//! - The search is a computation by this code. Its completeness is not machine-checked.
use feasnum_kernel::{arena::{Arena,ExprId,Tag},derivations::*,kernel::{Proof,StepId,Theory},stream::encode_stream};
use std::collections::BTreeSet;

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
enum Shape { Hole, Bot, F, Eq, Imp(usize,usize), All(usize), Link(usize) }
#[derive(Clone,Default)]
struct Types(Vec<Shape>);
impl Types {
    fn put(&mut self,t:Shape)->usize {let i=self.0.len();self.0.push(t);i}
    fn root(&self,mut i:usize)->usize {while let Shape::Link(j)=self.0[i]{i=j;}i}
    fn occurs(&self,i:usize,t:usize)->bool {
        let t=self.root(t);
        if i==t {return true;}
        match self.0[t]{Shape::All(x)=>self.occurs(i,x),Shape::Imp(x,y)=>self.occurs(i,x)||self.occurs(i,y),_=>false}
    }
    fn unify(&mut self,a:usize,b:usize)->bool {
        let a=self.root(a); let b=self.root(b);
        if a==b{return true;}
        match (self.0[a],self.0[b]) {
            (Shape::Hole,_)=>{if self.occurs(a,b){return false;} self.0[a]=Shape::Link(b);true}
            (_,Shape::Hole)=>self.unify(b,a),
            (Shape::Imp(l,r),Shape::Imp(x,y))=>self.unify(l,x)&&self.unify(r,y),
            (Shape::All(x),Shape::All(y))=>self.unify(x,y), (x,y)=>x==y
        }
    }
    fn min_size(&self,t:usize)->usize {
        match self.0[self.root(t)] {Shape::Imp(x,y)=>1+self.min_size(x)+self.min_size(y),Shape::All(x)=>1+self.min_size(x),Shape::F=>2,Shape::Eq=>3,_=>1}
    }
    fn translate(&mut self,a:&Arena,id:ExprId)->usize {
        let nd=a.node(id);let h=match nd.tag {Tag::Bot=>Shape::Bot,Tag::Eq=>Shape::Eq,Tag::PredF=>Shape::F,
            Tag::Imp=>Shape::Imp(self.translate(a,nd.args[0]),self.translate(a,nd.args[1])),
            Tag::All(_)=>Shape::All(self.translate(a,nd.args[0])),_=>unreachable!()};
        self.put(h)
    }
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
enum Op { Ax(usize), Hyp(usize), Lam(usize), Gen, Mp, Inst }
#[derive(Clone,Copy,Debug)]
struct Line { op:Op, typ:usize, lhs:usize, rhs:usize, hyps:u64 }
#[derive(Clone,Copy)]
enum Job { Goal(usize,u64,u8), Finish(Op,usize), Let(usize,usize,usize) }
#[derive(Clone)]
struct State {
    types:Types, jobs:Vec<Job>, vals:Vec<usize>, lines:Vec<Line>, hyptypes:Vec<usize>,
    started:Vec<(Op,usize)>, leaves:u16, nonlinear:Vec<usize>,
}
#[derive(Clone,Copy,PartialEq,Eq)]
enum Metric { Dag, Tree, Symbols, Bytes }
struct Limit { metric:Metric, budget:usize, n:usize, full:bool, prop:bool, prop_floor:usize, needs_cut:bool, decorate:Option<usize> }
struct Scan<'a> {
    lim:Limit, arena:&'a Arena, theory:&'a Theory, axs:Vec<(usize,usize)>, must:u16,
    visited:u64, survivors:u64, example:Vec<Line>,
}
// Ordinary beta reduction here concerns *only search skeletons*. It is never
// used in the 1961/1981 checker. Reify just the head spine of a closed proof.
// At a Step0 occurrence observe which Inst and Mp produced the ground step.
// A single site in a single first-order environment has one fixed judgement.
#[derive(Clone,Copy)]
struct Closure { line:usize, env:usize, tenv:usize }
enum Arg { Object(usize,usize), Proof(Closure,usize,usize) }
fn trace(lines:&[Line],root:usize,n:usize,prop:bool)->bool {
    use std::collections::BTreeMap;
    let mut envs=vec![(usize::MAX,0,Closure{line:0,env:0,tenv:0})];
    // An object supplied by a site is a function of its caller's first-order
    // environment. Distinguish even irrelevant variables, a safe relaxation.
    let mut env_ids=BTreeMap::new();let mut seen=BTreeMap::new();
    let mut cl=Closure{line:root,env:0,tenv:0};
    let mut stack=Vec::new();let mut want=n;let mut bottom=true;
    loop {
        let l=lines[cl.line];
        match l.op {
            Op::Ax(0)=>return !bottom && want==0 && stack.is_empty(),
            Op::Ax(1)|Op::Ax(3)=>{
                let step=l.op==Op::Ax(1);
                if step && (bottom||want==0) || !step && !bottom{return false;}
                if step && !prop {
                    let Some(Arg::Object(site,e))=stack.pop() else{return false};
                    if seen.insert((site,e),want).is_some_and(|v|v!=want){return false;}
                }
                let Some(Arg::Proof(arg,site,e))=stack.pop() else{return false};
                if (!prop && seen.insert((site,e),want).is_some_and(|v|v!=want)) || !stack.is_empty(){return false;}
                if step {want-=1;} else {bottom=false;}
                cl=arg;
            }
            // The head-spine argument covers Zero0, Step0, NotTheta only. Callers pass
            // skeletons whose leaves lie in that set; anything else is a caller bug, not a
            // skeleton to keep.
            Op::Ax(k)=>panic!("trace: axiom {k} is outside {{Zero0, Step0, NotTheta}}"),
            Op::Mp=>{stack.push(Arg::Proof(Closure{line:l.rhs,..cl},cl.line,cl.tenv));cl.line=l.lhs;}
            Op::Inst=>{stack.push(Arg::Object(cl.line,cl.tenv));cl.line=l.lhs;}
            Op::Lam(v)=>{
                let Some(Arg::Proof(value,_,_))=stack.pop() else{return false};
                let e=envs.len();envs.push((v,cl.env,value));cl.env=e;cl.line=l.lhs;
            }
            Op::Hyp(v)=>{
                let mut e=cl.env;
                while e!=0 && envs[e].0!=v {e=envs[e].1;}
                if e==0{return false;}cl=envs[e].2;
            }
            Op::Gen=>{
                let Some(Arg::Object(site,caller))=stack.pop() else{return false};
                let fresh=env_ids.len()+1;
                cl.tenv=*env_ids.entry((cl.line,cl.tenv,site,caller)).or_insert(fresh);cl.line=l.lhs;
            }
        }
    }
}

fn hyp_uses(lines:&[Line],i:usize,v:usize)->usize{
    let l=lines[i];match l.op{
        Op::Hyp(w)=>usize::from(v==w),Op::Ax(_)=>0,Op::Lam(w) if w==v=>0,
        Op::Mp=>hyp_uses(lines,l.lhs,v)+hyp_uses(lines,l.rhs,v),_=>hyp_uses(lines,l.lhs,v)
    }
}

impl Scan<'_> {
    fn bound(&self,s:&State)->usize {
        let mut size=0; let mut binary=0;let mut leaves=0;let mut quant=0;let mut gens=0;let mut lams=0;let mut hyps=0;
        for &(op,typ) in &s.started {
            size+=match self.lim.metric {
                Metric::Symbols=>if let Op::Ax(i)=op {self.axs[i].1} else {s.types.min_size(typ)},
                Metric::Bytes=>if matches!(op,Op::Ax(_)|Op::Hyp(_)){2}else{3},
                _=>1,
            };
            gens+=usize::from(op==Op::Gen);lams+=usize::from(matches!(op,Op::Lam(_)));hyps+=usize::from(matches!(op,Op::Hyp(_)));binary+=usize::from(op==Op::Mp);quant+=usize::from(matches!(op,Op::Gen|Op::Inst));
            leaves+=usize::from(matches!(op,Op::Ax(_)|Op::Hyp(_)));
        }
        let mut missing=0;
        for i in 0..self.axs.len() {
            if self.must & !s.leaves & (1<<i)!=0 {
                missing+=1;
                size+=match self.lim.metric {Metric::Symbols=>self.axs[i].1,Metric::Bytes=>2,_=>1};
            }
        }
        let mut prop_required=0;
        let mut q_required=0;
        if self.lim.needs_cut {
            missing+=usize::from(hyps==0);prop_required+=usize::from(lams==0);
            if !self.lim.prop {q_required=usize::from(gens==0)+2usize.saturating_sub(quant-gens);}
            size+=usize::from(hyps==0)+prop_required+q_required;
        }
        if self.lim.metric==Metric::Tree && self.lim.prop && !s.nonlinear.is_empty(){
            let lacking:usize=s.nonlinear.iter().map(|&v|2usize.saturating_sub(s.started.iter().filter(|(op,_)|*op==Op::Hyp(v)).count())).sum();
            let extra=lacking.saturating_sub(usize::from(self.lim.needs_cut && hyps==0));
            missing+=extra;size+=extra;
        }
        let joins=(leaves+missing).saturating_sub(binary+1);
        (size+if self.lim.metric==Metric::Tree{(binary+1).saturating_sub(leaves+missing)}else{0}+joins*if self.lim.metric==Metric::Bytes{3}else{1}).max(self.lim.prop_floor+quant+q_required)
    }
    fn neutral(&self,s:&State,t:usize,ctx:u64)->bool{
        let mut available=vec![self.axs[0].0,self.axs[1].0,self.axs[3].0];
        for (i,&h) in s.hyptypes.iter().enumerate(){if ctx&(1<<i)!=0{available.push(h);}}
        for mut src in available{
            loop{
                let src_repr=s.types.0[s.types.root(src)];
                if src_repr==Shape::Hole || s.types.clone().unify(src,t){return true;}
                if let Shape::Imp(_,b)=src_repr{src=b;}else{break;}
            }
        }false
    }
    fn visit(&mut self, mut s:State) {
        if self.bound(&s)>self.lim.budget{return;}
        self.visited+=1;
        let Some(job)=s.jobs.pop() else {
            if s.leaves&self.must!=self.must{return;}
            if self.lim.needs_cut && (!s.started.iter().any(|(op,_)|matches!(op,Op::Hyp(_))) || !s.started.iter().any(|(op,_)|matches!(op,Op::Lam(_)))) {return;}
            // Without arithmetic axioms the normal closed refutation is unique.
            if s.leaves & !0b1011 == 0 && !trace(&s.lines,s.vals[0],self.lim.n,self.lim.prop){return;}
            if let Some(total)=self.lim.decorate {
                if !decorations(&s,self.lim.n,total,self.lim.metric==Metric::Tree) {return;}
            }
            if !self.lim.prop && !self.concrete_filter(&s){return;}
            if self.lim.metric==Metric::Symbols && !Stock::new(self.lim.n,self.lim.budget).complete(&s,self.lim.budget){return;}
            if !self.lim.full && !self.lim.prop && !fo_complete(&s,self.lim.n,FoState{out:vec![],hyps:vec![None;s.hyptypes.len()],eqs:vec![],names:1,depths:0}){return;}
            self.survivors+=1;
            if self.example.is_empty(){self.example=s.lines;}
            return;
        };
        match job {
            Job::Let(v,imp,typ)=>{
                let body=s.vals.pop().unwrap();let arg=s.vals.pop().unwrap();
                if hyp_uses(&s.lines,body,v)<2{return;}
                let hyps=s.lines[body].hyps & !(1<<v);let major=s.lines.len();
                s.lines.push(Line{op:Op::Lam(v),typ:imp,lhs:body,rhs:0,hyps});
                s.vals.push(major+1);
                s.lines.push(Line{op:Op::Mp,typ,lhs:major,rhs:arg,hyps:hyps|s.lines[arg].hyps});self.visit(s);
            }
            Job::Finish(op,typ)=>{
                let rhs=if op==Op::Mp{s.vals.pop().unwrap()}else{0};
                let lhs=s.vals.pop().unwrap();let mut hyps=s.lines[lhs].hyps;
                if self.lim.prop && self.lim.metric==Metric::Tree && op==Op::Mp {
                    if let Op::Lam(v)=s.lines[lhs].op {
                        if hyp_uses(&s.lines,s.lines[lhs].lhs,v)<2{return;}
                    }
                }
                if op==Op::Mp {hyps|=s.lines[rhs].hyps;}
                if let Op::Lam(v)=op {hyps &= !(1<<v);}
                s.vals.push(s.lines.len());s.lines.push(Line{op,typ,lhs,rhs,hyps});self.visit(s);
            }
            Job::Goal(typ,ctx,role)=>{
                if self.lim.prop && self.lim.metric==Metric::Tree && role!=0 && !self.neutral(&s,typ,ctx){return;}
                if self.lim.metric!=Metric::Tree {
                    for i in 0..s.lines.len() {
                        let l=s.lines[i];
                        if l.hyps & !ctx !=0 {continue;}
                        let mut t=s.clone();if t.types.unify(typ,l.typ){t.vals.push(i);self.visit(t);}
                    }
                }
                for i in 0..self.axs.len() {
                    if !self.lim.full && !matches!(i,0|1|3){continue;}
                    if self.lim.metric!=Metric::Tree && s.leaves & (1<<i)!=0 {continue;}
                    let mut t=s.clone();if !t.types.unify(typ,self.axs[i].0){continue;}
                    t.leaves|=1<<i;self.leaf(t,Op::Ax(i),typ,0);
                }
                for v in 0..s.hyptypes.len() {
                    if ctx&(1<<v)==0 {continue;}
                    let mut t=s.clone();if t.types.unify(typ,s.hyptypes[v]) {self.leaf(t,Op::Hyp(v),typ,1<<v);}
                }
                if s.started.len()>=self.lim.budget {return;}
                let tree_nf=self.lim.prop && self.lim.metric==Metric::Tree;
                if tree_nf && role==0 {
                    let mut t=s.clone();let v=t.hyptypes.len();assert!(v<63);
                    let x=t.types.put(Shape::Hole);let imp=t.types.put(Shape::Imp(x,typ));
                    t.hyptypes.push(x);t.nonlinear.push(v);t.started.push((Op::Lam(v),imp));t.started.push((Op::Mp,typ));
                    t.jobs.push(Job::Let(v,imp,typ));t.jobs.push(Job::Goal(typ,ctx|(1<<v),0));t.jobs.push(Job::Goal(x,ctx,0));self.visit(t);
                }
                for op in [Op::Lam(s.hyptypes.len()),Op::Gen,Op::Mp,Op::Inst] {
                    if self.lim.prop && matches!(op,Op::Gen|Op::Inst){continue;}
                    if tree_nf && role!=0 && matches!(op,Op::Lam(_)){continue;}
                    let mut t=s.clone();t.started.push((op,typ));t.jobs.push(Job::Finish(op,typ));
                    let x=t.types.put(Shape::Hole);
                    match op {
                        Op::Lam(v)=>{
                            let y=t.types.put(Shape::Hole);let f=t.types.put(Shape::Imp(x,y));
                            if !t.types.unify(typ,f){continue;}
                            // A reused open proof may later be discharged under a
                            // different binder of the same formula. The alternative
                            // of reusing that hypothesis label is enumerated too.
                            for w in 0..if self.lim.metric==Metric::Tree{0}else{v} {
                                let mut u=t.clone();
                                if !u.types.unify(x,u.hyptypes[w]) {continue;}
                                *u.started.last_mut().unwrap()=(Op::Lam(w),typ);
                                *u.jobs.last_mut().unwrap()=Job::Finish(Op::Lam(w),typ);
                                u.jobs.push(Job::Goal(y,ctx|(1<<w),0));self.visit(u);
                            }
                            if v>=63 {panic!("hypothesis mask exhausted");}
                            t.hyptypes.push(x); t.jobs.push(Job::Goal(y,ctx|(1<<v),0));
                        }
                        Op::Gen=>{let f=t.types.put(Shape::All(x));if !t.types.unify(f,typ){continue;}
                            t.jobs.push(Job::Goal(x,ctx,0));}
                        Op::Mp=>{let f=t.types.put(Shape::Imp(x,typ));t.jobs.push(Job::Goal(x,ctx,0));t.jobs.push(Job::Goal(f,ctx,if role==0{1}else{2}));}
                        Op::Inst=>{let f=t.types.put(Shape::All(typ));t.jobs.push(Job::Goal(f,ctx,if role==0{1}else{2}));}
                        _=>unreachable!()
                    }
                    self.visit(t);
                }
            }
        }
    }
    fn leaf(&mut self,mut s:State,op:Op,typ:usize,hyps:u64) {
        s.started.push((op,typ));s.vals.push(s.lines.len());s.lines.push(Line{op,typ,lhs:0,rhs:0,hyps});self.visit(s);
    }
    fn concrete_filter(&self,s:&State)->bool {
        // Every elimination-only proof is a sequence of first-order instances
        // of rigid axioms. Robinson unification recovers its principal proof.
        if s.lines.iter().any(|l|matches!(l.op,Op::Hyp(_)|Op::Gen|Op::Lam(_))){return true;}
        let mut u=Terms::default();let mut exprs=Vec::new();let mut params=Vec::new();
        for line in &s.lines {
            let f=match line.op {
                Op::Ax(i)=>u.read(self.arena,self.theory.axioms()[i].1,&mut vec![]),
                Op::Inst=>{
                    let v=u.new(Form::Meta);params.push(v);
                    let x=u.root(exprs[line.lhs]);
                    let Form::Forall(body)=u.nodes[x] else{return false};
                    u.open(body,v,0)
                }
                Op::Mp=>{
                    let result=u.new(Form::Meta);
                    let imp=u.new(Form::Node(Tag::Imp,vec![exprs[line.rhs],result]));
                    if !u.unify(exprs[line.lhs],imp){return false;}
                    result
                }
                _=>unreachable!()
            };
            exprs.push(f);
        }
        let bot=u.new(Form::Node(Tag::Bot,vec![]));
        if !u.unify(*exprs.last().unwrap(),bot){return false;}
        match self.lim.metric{
            Metric::Symbols=>exprs.iter().map(|&e|u.size(e)).sum::<usize>()<=self.lim.budget,
            Metric::Bytes=>{
                let mut seen=BTreeSet::new();let mut names=BTreeSet::new();let mut overhead=0;
                for i in 0..self.axs.len(){if self.must&(1<<i)!=0 {
                    let f=u.read(self.arena,self.theory.axioms()[i].1,&mut vec![]);
                    u.seed_bytes(f,self.arena,&mut seen,&mut names);
                }}
                u.seed_bytes(bot,self.arena,&mut seen,&mut names);
                for &e in exprs.iter().chain(&params){u.byte_nodes(e,self.arena,&mut seen,&mut names,&mut overhead);}
                overhead+s.started.iter().map(|(op,_)|if matches!(op,Op::Ax(_)){2}else{3}).sum::<usize>()<=self.lim.budget
            }
            _=>true
        }
    }
}

#[derive(Clone)]
enum Form { Meta, Link(usize), Bound(usize), Forall(usize), Node(Tag,Vec<usize>) }
#[derive(Default)]
struct Terms{nodes:Vec<Form>}
impl Terms {
    fn new(&mut self,f:Form)->usize{let i=self.nodes.len();self.nodes.push(f);i}
    fn root(&self,mut x:usize)->usize{while let Form::Link(v)=self.nodes[x]{x=v;}x}
    fn read(&mut self,a:&Arena,f:ExprId,bs:&mut Vec<feasnum_kernel::arena::SymId>)->usize{
        let nd=a.node(f);
        if let Tag::All(v)=nd.tag {bs.push(v);let b=self.read(a,nd.args[0],bs);bs.pop();return self.new(Form::Forall(b));}
        if let Tag::Var(v)=nd.tag {if let Some(k)=bs.iter().rev().position(|&b|b==v){return self.new(Form::Bound(k));}}
        let cs=nd.args.iter().map(|&c|self.read(a,c,bs)).collect();self.new(Form::Node(nd.tag,cs))
    }
    fn open(&mut self,f:usize,v:usize,d:usize)->usize{
        let x=self.root(f);match self.nodes[x].clone(){
            Form::Bound(k) if k==d=>v,Form::Bound(k) if k>d=>self.new(Form::Bound(k-1)),
            Form::Forall(b)=>{let a=self.open(b,v,d+1);self.new(Form::Forall(a))}
            Form::Node(h,cs)=>{let parts=cs.into_iter().map(|c|self.open(c,v,d)).collect();self.new(Form::Node(h,parts))}
            _=>x
        }
    }
    fn occurs(&self,v:usize,x:usize)->bool{let x=self.root(x);v==x||match &self.nodes[x]{Form::Forall(b)=>self.occurs(v,*b),Form::Node(_,cs)=>cs.iter().any(|&c|self.occurs(v,c)),_=>false}}
    fn unify(&mut self,a:usize,b:usize)->bool{
        let a=self.root(a);let b=self.root(b);if a==b{return true;}
        match (self.nodes[a].clone(),self.nodes[b].clone()){
            (Form::Meta,_)=>{if self.occurs(a,b){return false;}self.nodes[a]=Form::Link(b);true}
            (_,Form::Meta)=>self.unify(b,a),
            (Form::Bound(x),Form::Bound(y))=>x==y,
            (Form::Forall(x),Form::Forall(y))=>self.unify(x,y),
            (Form::Node(h,cs),Form::Node(k,ds))=>h==k&&cs.len()==ds.len()&&cs.into_iter().zip(ds).all(|(x,y)|self.unify(x,y)),
            _=>false
        }
    }
    fn size(&self,x:usize)->usize{1+match &self.nodes[self.root(x)]{Form::Forall(b)=>self.size(*b),Form::Node(_,cs)=>cs.iter().map(|&c|self.size(c)).sum(),_=>0}}
    fn seed_bytes(&self,x:usize,a:&Arena,seen:&mut BTreeSet<String>,names:&mut BTreeSet<String>){
        match &self.nodes[self.root(x)]{Form::Forall(b)=>self.seed_bytes(*b,a,seen,names),Form::Node(_,cs)=>{for &c in cs{self.seed_bytes(c,a,seen,names);}self.byte_nodes(x,a,seen,names,&mut 0);},_=>{}}
    }
    fn byte_nodes(&self,x:usize,a:&Arena,seen:&mut BTreeSet<String>,names:&mut BTreeSet<String>,bytes:&mut usize)->Option<String>{
        // Omit binder-dependent subexpressions: FNP1 preserves names whereas this
        // relaxation is nameless. Mandatory axiom bytes are charged separately.
        let Form::Node(h,cs)=&self.nodes[self.root(x)] else{return None};
        let parts:Option<Vec<_>>=cs.iter().map(|&c|self.byte_nodes(c,a,seen,names,bytes)).collect();
        let key=format!("{h:?}{:?}",parts?);
        if seen.insert(key.clone()){
            *bytes+=1+cs.len();
            if let Tag::Fn(s)=h {
                *bytes+=2;let name=a.sym_name(*s);if names.insert(name.into()){*bytes+=1+name.len();}
            }
        }
        Some(key)
    }
}

fn scan(a:&Arena,t:&Theory,lim:Limit)->(u64,u64){
    let mut types=Types::default();let bot=types.put(Shape::Bot);
    let mut axs:Vec<_>=t.axioms().iter().map(|(_,f)|(types.translate(a,*f),a.node(*f).tree_size as usize)).collect();
    if lim.prop {let Shape::All(body)=types.0[axs[1].0] else{unreachable!()};axs[1].0=body;}
    let must=if lim.n==0{0b1001}else{0b1011};
    let mut scan=Scan{lim,arena:a,theory:t,axs,must,visited:0,survivors:0,example:Vec::new()};
    scan.visit(State{types,jobs:vec![Job::Goal(bot,0,0)],vals:vec![],lines:vec![],hyptypes:vec![],started:vec![],leaves:0,nonlinear:vec![]});
    (scan.visited,scan.survivors)
}

fn pair_witness(a:&mut Arena,t:&Theory,p:&mut Proof,n:usize,d:usize,tree:bool)->Result<StepId,String>{
    let res=(|| {
        let x=a.var("x");let fx=a.pred_f(x);let sx=a.sym("x");
        let mut proof=p.assume(a,fx)?;let mut term=x;
        let step=p.axiom(t,"Step0")?;
        for _ in 0..d{let s=p.all_e(a,step,term)?;proof=p.imp_e(a,s,proof)?;term=a.succ(term);}
        let imp=p.imp_i(a,proof,fx)?;let lem=p.all_i(a,imp,sx)?;
        let f=p.step(lem).concl;
        let uses=if tree{p.assume(a,f)?}else{lem};
        let mut th=p.axiom(t,"Zero0")?;let mut i=0;
        while i<n{let l=if i+d<=n {uses}else{step};let tm=a.numeral(i);
            let s=p.all_e(a,l,tm)?;th=p.imp_e(a,s,th)?;i+=if l==uses{d}else{1};}
        let neg=p.axiom(t,"NotTheta")?;th=p.imp_e(a,neg,th)?;
        if tree{let body=p.imp_i(a,th,f)?;th=p.imp_e(a,body,lem)?;}
        Ok::<_,feasnum_kernel::kernel::Reject>(th)
    })();res.map_err(|e|e.0)
}
fn upper(a:&mut Arena,t:&Theory,n:usize,metric:Metric)->Result<usize,String>{
    let mut best=usize::MAX;
    for d in 1..=n.max(1) {
        let mut p=Proof::new();
        let r=if d==1 {refute_direct(a,t,&mut p,n).map_err(|e|e.0)?}else{pair_witness(a,t,&mut p,n,d,metric==Metric::Tree)?};
        let order=feasnum_kernel::kernel::reachable_postorder(&p,r);
        let cost=match metric {
            Metric::Dag=>order.len(),
            Metric::Symbols=>order.iter().map(|&s|a.node(p.step(s).concl).tree_size as usize).sum(),
            Metric::Tree=>{let mut sizes=vec![0;p.len()];for s in order{sizes[s.index()]=1+p.step(s).rule.premises().iter().map(|c|sizes[c.index()]).sum::<usize>();}sizes[r.index()]},
            Metric::Bytes=>encode_stream(a,t,&p,r).len(),
        };best=best.min(cost);
    }Ok(best)
}

pub fn run(args:&[String])->Result<(),String>{
    if args.is_empty(){
        for m in ["symbols","bytes","dag","tree"] {for n in 0..=1 {run(&[m.into(),n.to_string()])?;}}
        return Ok(());
    }
    let prop=args[0].starts_with("prop-");let metric=match args[0].trim_start_matches("prop-"){"dag"=>Metric::Dag,"tree"=>Metric::Tree,"symbols"=>Metric::Symbols,"bytes"=>Metric::Bytes,_=>return Err("expected dag, tree, symbols or bytes".into())};
    let n:usize=args.get(1).ok_or("missing n")?.parse().map_err(|_|"invalid n")?;
    let mut a=Arena::new();let theta=a.numeral(n);let t=t1_theory(&mut a,theta).map_err(|e|e.0)?;
    let ub=if prop {if n==0{3}else if metric==Metric::Dag{n+4}else{2*n+3}}else{upper(&mut a,&t,n,metric)?};
    let mut b=args.get(2).map_or(Ok(ub-1),|s|s.parse::<usize>()).map_err(|_|"invalid bound")?;
    let lower=if metric==Metric::Bytes {mandatory_bytes(&a,&t,n)}else{0};
    let orig=b;
    if metric==Metric::Bytes {b=b.saturating_sub(lower);}
    let full=matches!(metric,Metric::Symbols|Metric::Bytes);
    let needs_cut=prop || (!full && n>0 && orig < if metric==Metric::Dag{2*n+4}else{3*n+3});
    let floor=0;
    // Below the direct bound, deleting quantifier rules gives a much
    // smaller finite propositional DAG. Reconstruct all unary chains on
    // its uses only after its normal spine has the required length.
    let split=needs_cut && !prop;
    let (states,survivors)=if metric==Metric::Bytes && lower>orig || split && b<4 {(0,0)}else{
        scan(&a,&t,Limit{metric,budget:if split{b-4}else{b},n,full,prop:prop||split,prop_floor:floor,needs_cut,decorate:split.then_some(b)})
    };
    println!("{} n={n} upper={ub} excluded_through={} budget={orig} states={states} unresolved={survivors}",args[0],if survivors==0{orig.to_string()}else{"unknown".into()});
    Ok(())
}
fn mandatory_bytes(a:&Arena,t:&Theory,n:usize)->usize{
    let mut roots=vec![a.bot(),t.axioms()[0].1,t.axioms()[3].1];
    if n>0{roots.push(t.axioms()[1].1);}
    let mut seen=BTreeSet::new();let mut names=BTreeSet::new();let mut bytes=5;
    while let Some(i)=roots.pop(){if !seen.insert(i){continue;}let nd=a.node(i);roots.extend(nd.args.iter().copied());bytes+=1+nd.args.len();
        match nd.tag{Tag::Var(v)|Tag::All(v)=>{names.insert(v);bytes+=1;}Tag::Fn(v)=>{names.insert(v);bytes+=2;}_=>{}}
    }
    bytes+names.into_iter().map(|v|1+a.sym_name(v).len()).sum::<usize>()
}
pub fn teeth()->Result<(),String>{
    let mut t=Types::default();let x=t.put(Shape::Hole);let f=t.put(Shape::All(x));assert!(!t.unify(x,f));
    println!("teeth search occurs-check: a shape cannot contain itself");
    // `trace` refuses a skeleton with an arithmetic axiom instead of keeping it.
    {
        let lines=[Line{op:Op::Ax(2),typ:0,lhs:0,rhs:0,hyps:0}];
        let hook=std::panic::take_hook();std::panic::set_hook(Box::new(|_|{}));
        let kept=std::panic::catch_unwind(||trace(&lines,0,0,false));
        std::panic::set_hook(hook);
        if kept.is_ok(){return Err("trace kept a skeleton outside its three axioms".into());}
        println!("teeth search trace: a leaf outside Zero0, Step0, NotTheta is refused, not kept");
    }
    // The byte accountant against the encoder on every upper-bound witness: the mandatory bytes
    // plus the least record lengths never exceed the encoded length.
    for n in 0..=6usize {
        let mut a=Arena::new();let theta=a.numeral(n);let th=t1_theory(&mut a,theta).map_err(|e|e.0)?;
        for d in 1..=n.max(1) {
            let mut p=Proof::new();
            let r=if d==1 {refute_direct(&mut a,&th,&mut p,n).map_err(|e|e.0)?}else{pair_witness(&mut a,&th,&mut p,n,d,false)?};
            let records:usize=feasnum_kernel::kernel::reachable_postorder(&p,r).iter().map(|&s|{
                use feasnum_kernel::kernel::Rule;
                match p.step(s).rule{Rule::Axiom(_)|Rule::Assume(_)=>2,Rule::ImpI{..}|Rule::ImpE{..}|Rule::AllI{..}|Rule::AllE{..}=>3,_=>unreachable!()}
            }).sum();
            let floor=mandatory_bytes(&a,&th,n)+records;let actual=encode_stream(&a,&th,&p,r).len();
            if floor>actual{return Err(format!("byte floor {floor} exceeds the encoder's {actual} at n={n}, d={d}"));}
        }
    }
    println!("teeth search bytes: mandatory bytes plus least record lengths never exceed encode_stream on 22 witness proofs (n = 0..6)");
    // The encoder's length is not the least accepted stream: axioms need not be written out.
    {
        let mut a=Arena::new();let theta=a.numeral(0);let th=t1_theory(&mut a,theta).map_err(|e|e.0)?;
        let mut p=Proof::new();let r=refute_direct(&mut a,&th,&mut p,0).map_err(|e|e.0)?;
        let encoded=encode_stream(&a,&th,&p,r).len();
        let zero=th.lookup("Zero0").map_err(|e|e.0)?.0;let neg=th.lookup("NotTheta").map_err(|e|e.0)?.0;
        if zero>=128||neg>=128{return Err("axiom index does not fit one byte".into());}
        let hand=[b'F',b'N',b'P',b'1',0,0x11,zero as u8,0x11,neg as u8,0x13,1,0];
        let (a2,_,p2,r2)=feasnum_kernel::stream::verify_stream(&hand,Some(hand.len()),|ar|{let th=ar.numeral(0);t1_theory(ar,th)}).map_err(|e|format!("hand-written stream refused: {}",e.0))?;
        let root=p2.step(r2);
        if !root.hyps.is_empty()||root.concl!=a2.bot(){return Err("hand-written stream is not a closed refutation".into());}
        println!("teeth search stream: verify_stream accepts a {}-byte closed refutation of T1[0]; encode_stream writes {encoded}",hand.len());
    }
    Ok(())
}

// Concrete completion of a bounded logical skeleton. Variables are names here,
// following the input kernel's capture-refusing rule. Rename all non-theory
// names injectively into B fresh names. A nonvacuous witness is a subterm of
// its conclusion; a vacuous witness can always be replaced by zero.
struct Stock {
    arena:Arena, theory:Theory, vars:Vec<feasnum_kernel::arena::SymId>,
    terms:Vec<Vec<ExprId>>,
}
impl Stock {
    fn new(n:usize,b:usize)->Self{
        let mut arena=Arena::new();let th=arena.numeral(n);let theory=t1_theory(&mut arena,th).unwrap();
        let mut vars=vec![];
        for s in ["x","y","a","b"] {vars.push(arena.sym(s));}
        for i in 0..b {vars.push(arena.sym(&format!("v{i}")));}
        Stock {arena,theory,vars,terms:vec![vec![]]}
    }
    fn terms(&mut self,k:usize)->Vec<ExprId>{
        while self.terms.len()<=k{
            let n=self.terms.len();let mut ts=Vec::new();
            if n==1 {ts.push(self.arena.zero());for &v in &self.vars {ts.push(self.arena.var_sym(v));}}
            else{
                for &a in &self.terms[n-1]{ts.push(self.arena.succ(a));ts.push(self.arena.exp(a));}
                for i in 1..n-1{for &a in &self.terms[i]{for &b in &self.terms[n-1-i]{ts.push(self.arena.add(a,b));}}}
            }
            self.terms.push(ts);
        }
        self.terms[k].clone()
    }
    fn formulas(&mut self,types:&Types,typ:usize,k:usize)->Vec<ExprId>{
        let mut fs=Vec::new();if types.min_size(typ)>k{return fs;}
        match types.0[types.root(typ)] {
            Shape::Bot|Shape::Hole if k==1=>fs.push(self.arena.bot()),
            Shape::F=>for t in self.terms(k-1){fs.push(self.arena.pred_f(t));},
            Shape::Eq=>for i in 1..k-1{for a in self.terms(i){for b in self.terms(k-1-i){fs.push(self.arena.eq(a,b));}}},
            Shape::All(body)=>for b in self.formulas(types,body,k-1){for &v in &self.vars{fs.push(self.arena.all(v,b));}},
            Shape::Imp(l,r)=>for i in types.min_size(l)..k-types.min_size(r){
                let rs=self.formulas(types,r,k-1-i);
                for a in self.formulas(types,l,i){for &b in &rs{fs.push(self.arena.imp(a,b));}}
            },
            _=>{}
        }
        fs
    }
    fn complete(&mut self,s:&State,budget:usize)->bool {
        self.build(s,budget,0,&mut vec![],&mut vec![None;s.hyptypes.len()],&Proof::new())
    }
    fn build(&mut self,s:&State,rem:usize,i:usize,done:&mut Vec<StepId>,hs:&mut[Option<ExprId>],p:&Proof)->bool{
        if i==s.lines.len(){let th=p.step(*done.last().unwrap());return th.hyps.is_empty()&&th.concl==self.arena.bot();}
        let future=s.lines[i+1..].iter().map(|l|match l.op {Op::Ax(k)=>self.arena.node(self.theory.axioms()[k].1).tree_size as usize,_=>s.types.min_size(l.typ)}).sum::<usize>();
        let Some(room)=rem.checked_sub(future) else{return false};
        let l=s.lines[i];
        let use_step=|this:&mut Self,p:Proof,r:StepId,hs:&mut [Option<ExprId>],done:&mut Vec<StepId>|{
            let cost=this.arena.node(p.step(r).concl).tree_size as usize;
            if cost>room{return false;}done.push(r);let ok=this.build(s,rem-cost,i+1,done,hs,&p);done.pop();ok
        };
        match l.op {
            Op::Ax(k)=>{let mut q=p.clone();let r=q.axiom_idx(&self.theory,k as u16).unwrap();use_step(self,q,r,hs,done)}
            Op::Hyp(v)|Op::Lam(v)=>{
                let body=if matches!(l.op,Op::Lam(_)){Some(done[l.lhs])}else{None};
                let max=match body{Some(r)=>room.saturating_sub(1+self.arena.node(p.step(r).concl).tree_size as usize),None=>room};
                let old=hs[v];
                for k in s.types.min_size(s.hyptypes[v])..=max {
                    let forms=match old {Some(f) if self.arena.node(f).tree_size as usize==k=>vec![f],Some(_)=>vec![],None=>self.formulas(&s.types,s.hyptypes[v],k)};
                    for f in forms{
                        let mut q=p.clone();
                        let r=if let Some(r)=body{q.imp_i(&mut self.arena,r,f)}else{q.assume_fresh(&self.arena,f)};
                        hs[v]=Some(f);if let Ok(r)=r {if use_step(self,q,r,hs,done){return true;}} hs[v]=old;
                    }
                }
                false
            }
            Op::Mp=>{let mut q=p.clone();let r=q.imp_e(&self.arena,done[l.lhs],done[l.rhs]);r.is_ok_and(|r|use_step(self,q,r,hs,done))}
            Op::Gen=>{
                let r=done[l.lhs];for v in self.vars.clone(){let mut q=p.clone();if let Ok(r)=q.all_i(&mut self.arena,r,v){if use_step(self,q,r,hs,done){return true;}}}false
            }
            Op::Inst=>{
                let r=done[l.lhs];let cn=self.arena.node(p.step(r).concl);
                let Tag::All(v)=cn.tag else{return false};
                let body=cn.args[0];let size=self.arena.node(body).tree_size as usize;
                if size>room{return false;}
                let max=if self.arena.has_fv(body,v){room-size+1}else{1};
                for k in 1..=max {for t in self.terms(k){let mut q=p.clone();if let Ok(r)=q.all_e(&mut self.arena,r,t){if use_step(self,q,r,hs,done){return true;}}}}
                false
            }
        }
    }
}

// S^k z is completely described by its base name (or 0) and a natural
// coefficient. Capture-free substitution adds exponents. No numeral cutoff
// is involved in this stage.
type Depth=Vec<i64>; // constant followed by coefficients of unknown exponents
fn add_depth(x:&Depth,y:&Depth,sign:i64)->Depth{
    let mut z=x.clone();z.resize(z.len().max(y.len()),0);
    for (a,b) in z.iter_mut().zip(y){*a=a.checked_add(b.checked_mul(sign).expect("coefficient overflow")).expect("coefficient overflow");}
    while z.last()==Some(&0){z.pop();}z
}
fn depths_possible(eqs:&[Depth])->bool{
    use std::collections::{HashSet,VecDeque};
    let rows:Vec<_>=eqs.iter().filter(|r|!r.is_empty()).collect();
    if rows.iter().any(|r|r.len()==1){return false;}
    let width=rows.iter().map(|r|r.len()).max().unwrap_or(1);
    let mut cols=Vec::new();
    for i in 1..width{
        let col:Vec<i64>=rows.iter().map(|r|r.get(i).copied().unwrap_or(0)).collect();
        if col.iter().any(|&v|v!=0)&&!cols.contains(&col){cols.push(col);}
    }
    // Equal columns may be merged: their nonnegative variables enter only by sum.
    let mut bits=HashSet::from([vec![0i64;rows.len()]]);
    for col in cols {let add:Vec<_>=bits.iter().map(|b|b.iter().zip(&col).map(|(x,y)|x.checked_add(*y).unwrap()).collect()).collect();bits.extend(add);}
    let start:Vec<i64>=rows.iter().map(|r|r[0]).collect();
    let mut seen=HashSet::from([start.clone()]);let mut queue=VecDeque::from([start]);
    while let Some(c)=queue.pop_front(){
        if c.iter().all(|&x|x==0){return true;}
        for b in &bits{if c.iter().zip(b).any(|(x,y)|(x&1)!=(y&1)){continue;}
            let d:Vec<_>=c.iter().zip(b).map(|(x,y)|i64::try_from((i128::from(*x)+i128::from(*y))/2).unwrap()).collect();
            if seen.insert(d.clone()){queue.push_back(d);}
        }
    }false
}
#[derive(Clone,Debug)]
enum Fo { Bot,F(usize,Depth),Imp(Box<Fo>,Box<Fo>),All(usize,Box<Fo>) }
impl Fo {
    fn imp(a:Fo,b:Fo)->Self {Fo::Imp(Box::new(a),Box::new(b))}
    fn free(&self,v:usize)->bool{match self {Self::F(x,_)=>*x==v,Self::Imp(a,b)=>a.free(v)||b.free(v),Self::All(x,b)=>*x!=v&&b.free(v),_=>false}}
    fn subst(&self,v:usize,name:usize,d:&Depth)->Option<Self>{
        if !self.free(v){return Some(self.clone());}
        Some(match self{
            Self::F(_,k)=>Self::F(name,add_depth(k,d,1)),
            Self::Imp(a,b)=>Self::imp(a.subst(v,name,d)?,b.subst(v,name,d)?),
            Self::All(x,b)=>{if *x==name{return None;}Self::All(*x,Box::new(b.subst(v,name,d)?))}
            _=>unreachable!()
        })
    }
    fn matches(&self,b:&Self,eqs:&mut Vec<Depth>)->bool{
        match (self,b){
            (Self::Bot,Self::Bot)=>true,
            (Self::F(x,k),Self::F(y,l)) if x==y=>{eqs.push(add_depth(k,l,-1));true},
            (Self::All(x,a),Self::All(y,b))=>x==y&&a.matches(b,eqs),
            (Self::Imp(a,b),Self::Imp(c,d))=>a.matches(c,eqs)&&b.matches(d,eqs),
            _=>false
        }
    }
}
#[derive(Clone)]
struct FoState {out:Vec<Fo>,hyps:Vec<Option<Fo>>,eqs:Vec<Depth>,names:usize,depths:usize}
impl FoState {
    fn length(&mut self)->Depth{self.depths+=1;let mut d=vec![0;self.depths+1];d[self.depths]=1;d}
    fn name(&mut self,v:usize){self.names=self.names.max(v);}
}
// Every leaf base/binder either repeats a previous name or introduces exactly
// the next fresh name. Name 0 denotes the constant, name 1 the binder of Step0.
fn formulas(t:&Types,k:usize,st:FoState)->Vec<(Fo,FoState)>{
    match t.0[t.root(k)]{
        Shape::Hole|Shape::Bot=>vec![(Fo::Bot,st)],
        Shape::F=>(0..=st.names+1).map(|v|{let mut s=st.clone();s.name(v);(Fo::F(v,s.length()),s)}).collect(),
        Shape::Imp(a,b)=>{
            let mut xs=vec![];for (l,s) in formulas(t,a,st){for (r,s) in formulas(t,b,s){xs.push((Fo::imp(l.clone(),r),s));}}xs
        }
        Shape::All(b)=>{let mut xs=vec![];for v in 1..=st.names+1{let mut s=st.clone();s.name(v);
            for (body,s) in formulas(t,b,s){xs.push((Fo::All(v,Box::new(body)),s));}}xs}
        _=>unreachable!()
    }
}
fn fo_complete(s:&State,n:usize,st:FoState)->bool{
    let i=st.out.len();
    if i==s.lines.len(){return matches!(st.out.last(),Some(Fo::Bot))&&depths_possible(&st.eqs);}
    let l=s.lines[i];
    let next=|mut t:FoState,f:Fo|{t.out.push(f);fo_complete(s,n,t)};
    match l.op {
        Op::Ax(k)=>{
            let f=match k{0=>Fo::F(0,vec![]),1=>Fo::All(1,Box::new(Fo::imp(Fo::F(1,vec![]),Fo::F(1,vec![1])))),
                3=>Fo::imp(Fo::F(0,vec![n as i64]),Fo::Bot),_=>unreachable!()};next(st,f)
        }
        Op::Hyp(v)|Op::Lam(v)=>{
            let fs=if let Some(f)=st.hyps[v].clone(){vec![(f,st)]}else{formulas(&s.types,s.hyptypes[v],st)};
            for (f,mut t) in fs {t.hyps[v]=Some(f.clone());
                let out=if l.op==Op::Hyp(v){f}else{Fo::imp(f,t.out[l.lhs].clone())};
                if next(t,out){return true;}
            }false
        }
        Op::Mp=>{
            let Fo::Imp(a,b)=&st.out[l.lhs] else{return false};let out=(**b).clone();let mut t=st.clone();
            a.matches(&st.out[l.rhs],&mut t.eqs)&&depths_possible(&t.eqs)&&next(t,out)
        }
        Op::Gen=>{
            for v in 1..=st.names+1{
                if (0..s.hyptypes.len()).any(|j|l.hyps&(1<<j)!=0&&st.hyps[j].as_ref().unwrap().free(v)){continue;}
                let mut t=st.clone();t.name(v);let out=Fo::All(v,Box::new(t.out[l.lhs].clone()));if next(t,out){return true;}
            }false
        }
        Op::Inst=>{
            let Fo::All(v,b)=&st.out[l.lhs] else{return false};
            for name in 0..=st.names+1 {let mut t=st.clone();t.name(name);let d=t.length();
                if let Some(out)=b.subst(*v,name,&d){if next(t,out){return true;}}
            }false
        }
    }
}

// Inverse of erasing the unary quantifier rules. Above each propositional
// producer they form a rooted tree of extensions. Process consumer ports in
// topological order: reuse a prefix already present, then append a fresh chain.
#[derive(Clone)]
struct Decor {
    types:Types, out:Vec<Line>, base:Vec<usize>, extensions:Vec<Vec<usize>>,
    hyp_types:Vec<usize>, left:usize, tree:bool, n:usize,
}
fn decorations(p:&State,n:usize,total:usize,tree:bool)->bool{
    let mut types=Types::default();let hs=(0..p.hyptypes.len()).map(|_|types.put(Shape::Hole)).collect();
    let d=Decor{types,out:vec![],base:vec![],extensions:vec![],hyp_types:hs,left:total-p.lines.len(),tree,n};
    d.producer(p,0)
}
impl Decor {
    fn producer(self,p:&State,i:usize)->bool{
        if i==p.lines.len(){
            return self.edge(p,i,0,i-1,&[],true);
        }
        let l=p.lines[i];
        if matches!(l.op,Op::Ax(_)|Op::Hyp(_)){return self.finish(p,i,&[]);}
        self.edge(p,i,0,l.lhs,&[],false)
    }
    fn edge(&self,p:&State,i:usize,port:usize,src:usize,selected:&[usize],root:bool)->bool{
        for &a in &self.extensions[src]{
            if self.tree && a!=self.base[src]{continue;}
            if self.chain(p,i,port,a,src,selected,root){return true;}
        }false
    }
    fn chain(&self,p:&State,i:usize,port:usize,at:usize,src:usize,selected:&[usize],root:bool)->bool{
        if root{
            let mut d=self.clone();let b=d.types.put(Shape::Bot);
            if d.types.unify(d.out[at].typ,b) && trace(&d.out,at,d.n,false){
                let s=State{types:d.types,jobs:vec![],vals:vec![at],lines:d.out,hyptypes:d.hyp_types,started:vec![],leaves:0,nonlinear:vec![]};
                if fo_complete(&s,d.n,FoState{out:vec![],hyps:vec![None;s.hyptypes.len()],eqs:vec![],names:1,depths:0}) {return true;}
            }
        } else {
            let mut inputs=selected.to_vec();inputs.push(at);
            if p.lines[i].op==Op::Mp && port==0{
                // The major port must deliver an implication.
                let mut d=self.clone();let a=d.types.put(Shape::Hole);let b=d.types.put(Shape::Hole);
                let f=d.types.put(Shape::Imp(a,b));
                if d.types.unify(self.out[at].typ,f) && d.edge(p,i,1,p.lines[i].rhs,&inputs,false){return true;}
            }else if self.clone().finish(p,i,&inputs){return true;}
        }
        if self.left==0{return false;}
        for op in [Op::Gen,Op::Inst]{
            if self.tree && op==Op::Inst && self.out[at].op==Op::Gen{continue;}
            let mut d=self.clone();d.left-=1;let old=d.out[at];
            let typ=if op==Op::Gen{d.types.put(Shape::All(old.typ))}else{
                let h=d.types.put(Shape::Hole);let q=d.types.put(Shape::All(h));if !d.types.unify(q,old.typ){continue;}h};
            let j=d.out.len();d.out.push(Line{op,typ,lhs:at,rhs:0,hyps:old.hyps});d.extensions[src].push(j);
            if d.chain(p,i,port,j,src,selected,root){return true;}
        }false
    }
    fn finish(mut self,p:&State,i:usize,ins:&[usize])->bool{
        let l=p.lines[i];let types=&mut self.types;
        let typ=match l.op{
            Op::Ax(0)=>types.put(Shape::F),
            Op::Ax(1)=>{let f=types.put(Shape::F);let st=types.put(Shape::Imp(f,f));types.put(Shape::All(st))}
            Op::Ax(3)=>{let f=types.put(Shape::F);let b=types.put(Shape::Bot);types.put(Shape::Imp(f,b))}
            Op::Hyp(v)=>self.hyp_types[v],Op::Lam(v)=>types.put(Shape::Imp(self.hyp_types[v],self.out[ins[0]].typ)),
            Op::Mp=>{let x=types.put(Shape::Hole);let f=types.put(Shape::Imp(self.out[ins[1]].typ,x));if !types.unify(f,self.out[ins[0]].typ){return false;}x}
            _=>unreachable!(),
        };
        let j=self.out.len();self.out.push(Line{typ,lhs:ins.first().copied().unwrap_or(0),rhs:ins.get(1).copied().unwrap_or(0),..l});
        self.base.push(j);self.extensions.push(vec![j]);self.producer(p,i+1)
    }
}

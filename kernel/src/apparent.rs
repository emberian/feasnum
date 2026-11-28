//! Concrete postorder syntax. An interval is a written occurrence, including all its
//! parts. Indices address events. They never witness identity of two expressions.
use feasnum_kernel::arena::{Arena, ExprId, SymId, Tag};
use feasnum_kernel::kernel::{Proof, Rule, StepId, Theory};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct OccId(u32);
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct IdCert(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Head {
    Free(SymId), Bound(u32), Fn(SymId, u32), Bot, F, Eq, Le, Imp, And, Or, Iff, All, Ex,
}
impl Head {
    fn arity(self) -> usize {
        match self {
            Self::Free(_) | Self::Bound(_) | Self::Bot => 0,
            Self::Fn(_, k) => k as usize,
            Self::F | Self::All | Self::Ex => 1,
            _ => 2,
        }
    }
    fn term(self) -> bool { matches!(self, Self::Free(_) | Self::Bound(_) | Self::Fn(..)) }
}
#[derive(Clone, Copy)]
struct Node { head: Head, span: u32, tick: u64 }
struct Certificate { left: OccId, right: OccId, tick: u64 }
#[derive(Default)]
struct Store { clock: u64, nodes: Vec<Node>, certs: Vec<Certificate> }

impl Store {
    fn advance(&mut self) -> u64 {
        self.clock = self.clock.checked_add(1).expect("clock exhausted");
        self.clock
    }
    fn node(&self, o: OccId) -> Node { self.nodes[o.0 as usize] }
    fn start(&self, o: OccId) -> u32 { o.0 + 1 - self.node(o).span }
    fn children(&self, o: OccId) -> Vec<OccId> {
        let mut end = o.0;
        let mut cs = Vec::with_capacity(self.node(o).head.arity());
        for _ in 0..self.node(o).head.arity() {
            let child = OccId(end - 1);
            cs.push(child);
            end = self.start(child);
        }
        cs.reverse();
        cs
    }
    fn word(&self, o: OccId) -> Vec<Head> {
        self.nodes[self.start(o) as usize..=o.0 as usize].iter().map(|n| n.head).collect()
    }
    fn write(&mut self, word: &[Head]) -> Result<OccId> {
        let mut forest: Vec<OccId> = Vec::new();
        for &h in word {
            let split = forest.len().checked_sub(h.arity()).ok_or("missing parts")?;
            let needs_terms = matches!(h, Head::Fn(..) | Head::F | Head::Eq | Head::Le);
            if forest[split..].iter().any(|&c| self.node(c).head.term() != needs_terms) {
                return Err("ill-sorted constructor".into());
            }
            let id = OccId(u32::try_from(self.nodes.len()).map_err(|_| "occurrence limit")?);
            let start = forest.get(split).map_or(id.0, |&c| self.start(c));
            let tick = self.advance();
            self.nodes.push(Node { head: h, span: id.0 - start + 1, tick });
            forest.truncate(split);
            forest.push(id);
        }
        if forest.len() != 1 { return Err("malformed word".into()); }
        Ok(forest[0])
    }
    fn copy(&mut self, o: OccId) -> Result<OccId> { self.write(&self.word(o)) }
    fn join(&mut self, head: Head, parts: &[OccId]) -> Result<OccId> {
        let mut w = Vec::new();
        for &p in parts { w.extend(self.word(p)); }
        w.push(head);
        self.write(&w)
    }
    fn operands(&self, o: OccId, head: Head) -> Result<Vec<OccId>> {
        if self.node(o).head != head { return Err(format!("expected {head:?}")); }
        Ok(self.children(o))
    }
    fn arrived(&self, o: OccId, at: u64) -> bool {
        self.nodes.get(o.0 as usize).is_some_and(|n| n.tick < at)
    }
    fn endpoints(&self, c: IdCert, at: u64) -> Result<(OccId, OccId)> {
        self.certs.get(c.0 as usize).filter(|r| r.tick < at)
            .map(|r| (r.left, r.right)).ok_or_else(|| "missing or untimely identity".into())
    }
    fn issue(&mut self, left: OccId, right: OccId) -> Result<IdCert> {
        let c = IdCert(u32::try_from(self.certs.len()).map_err(|_| "certificate limit")?);
        let tick = self.advance();
        self.certs.push(Certificate { left, right, tick });
        Ok(c)
    }
    fn id_parts(&mut self, a: OccId, b: OccId, parts: &[IdCert], at: u64) -> Result<IdCert> {
        if !self.arrived(a, at) || !self.arrived(b, at) || at != self.clock + 1 {
            return Err("occurrences must precede the current act".into());
        }
        let head = self.node(a).head;
        if head != self.node(b).head || parts.len() != head.arity() {
            return Err("identity head or part count".into());
        }
        for ((x,y), &c) in self.children(a).into_iter().zip(self.children(b)).zip(parts) {
            if self.endpoints(c, at)? != (x,y) { return Err("wrong ordered part identity".into()); }
        }
        self.issue(a,b)
    }
    fn sym(&mut self, c: IdCert) -> Result<IdCert> {
        let (a,b) = self.endpoints(c,self.clock+1)?;
        self.issue(b,a)
    }
    fn trans(&mut self, c: IdCert, d: IdCert) -> Result<IdCert> {
        let (a,b) = self.endpoints(c,self.clock+1)?;
        let (mid,z) = self.endpoints(d,self.clock+1)?;
        if b != mid { return Err("different middle occurrences".into()); }
        self.issue(a,z)
    }
    // The producer supplies an IdAtom (arity zero) or IdComp at every position.
    fn identify(&mut self, a: OccId, b: OccId) -> Result<IdCert> {
        if self.node(a).span != self.node(b).span { return Err("different lengths".into()); }
        let mut stack: Vec<IdCert> = Vec::new();
        for (x,y) in (self.start(a)..=a.0).zip(self.start(b)..=b.0) {
            let n = self.node(OccId(x)).head.arity();
            let i = stack.len().checked_sub(n).ok_or("missing identity")?;
            let c = self.id_parts(OccId(x), OccId(y), &stack[i..], self.clock+1)?;
            stack.truncate(i);
            stack.push(c);
        }
        Ok(stack[0])
    }
    fn mp(&self, fact: OccId, implication: OccId, c: IdCert) -> Result<OccId> {
        let ab = self.operands(implication, Head::Imp)?;
        if self.endpoints(c,self.clock+1)? != (fact,ab[0]) { return Err("MP identity".into()); }
        Ok(ab[1])
    }
    fn contradict(&self, fact: OccId, neg: OccId, c: IdCert) -> Result<OccId> {
        let bot = self.mp(fact,neg,c)?;
        self.operands(bot,Head::Bot)?;
        Ok(bot)
    }
    fn free(&self, root: OccId, v: SymId) -> bool {
        self.nodes[self.start(root) as usize..=root.0 as usize].iter().any(|n| n.head == Head::Free(v))
    }
    // Turn free v into the outer binder, or open that binder with a locally closed term.
    fn rebind(&mut self, body: OccId, binding: Binding) -> Result<OccId> {
        let mut out = Vec::new();
        let mut todo = vec![(body,0,false)];
        while let Some((o,depth,done)) = todo.pop() {
            let head = self.node(o).head;
            if !done && head.arity() > 0 {
                todo.push((o,depth,true));
                let next = depth + u32::from(matches!(head, Head::All | Head::Ex));
                todo.extend(self.children(o).into_iter().rev().map(|c| (c,next,false)));
            } else {
                match (binding,head) {
                    (Binding::Close(v),Head::Free(w)) if v==w => out.push(Head::Bound(depth)),
                    (Binding::Open(t),Head::Bound(i)) if i==depth => out.extend(self.word(t)),
                    (Binding::Open(_),Head::Bound(i)) if i>depth => out.push(Head::Bound(i-1)),
                    _ => out.push(head),
                }
            }
        }
        self.write(&out)
    }
}
#[derive(Clone,Copy)]
enum Binding { Close(SymId), Open(OccId) }

// Adapter only. Source addresses drive traversal, never matching. Each variable is
// resolved in its local binder stack even if its source ExprId occurs in other scopes.
fn import(s: &mut Store, a: &Arena, root: ExprId) -> Result<OccId> {
    let mut binders = vec![];
    let mut out = vec![];
    let mut todo = vec![(root,false)];
    while let Some((id,done)) = todo.pop() {
        let n = a.node(id);
        if !done && !n.args.is_empty() {
            if let Tag::All(v) | Tag::Ex(v) = n.tag { binders.push(v); }
            todo.push((id,true));
            todo.extend(n.args.iter().rev().map(|&c|(c,false)));
            continue;
        }
        out.push(match n.tag {
            Tag::Var(v) => binders.iter().rev().position(|w| *w==v).map_or(Head::Free(v), |i|Head::Bound(i as u32)),
            Tag::Fn(f) => Head::Fn(f,n.args.len() as u32),
            Tag::Bot => Head::Bot, Tag::PredF => Head::F, Tag::Eq => Head::Eq, Tag::Le => Head::Le,
            Tag::Imp => Head::Imp, Tag::And => Head::And, Tag::Or => Head::Or, Tag::Iff => Head::Iff,
            Tag::All(_) => { binders.pop(); Head::All }, Tag::Ex(_) => { binders.pop(); Head::Ex },
        });
    }
    s.write(&out)
}

#[derive(Clone)]
struct Line { source: StepId, prems: Vec<usize> }
fn layout(p: &Proof, root: StepId, tree: bool) -> Vec<Line> {
    let mut seen = BTreeMap::new();
    let mut lines = Vec::new();
    let mut ids = Vec::new();
    let mut tasks = vec![(root,false)];
    while let Some((id,done)) = tasks.pop() {
        if !tree {
            if let Some(&i) = seen.get(&id) { ids.push(i); continue; }
        }
        let ps = p.step(id).rule.premises();
        if !done {
            tasks.push((id,true));
            tasks.extend(ps.into_iter().rev().map(|c|(c,false)));
        } else {
            let prems = ids.split_off(ids.len()-ps.len());
            let i = lines.len();
            lines.push(Line { source:id, prems });
            ids.push(i);
            seen.insert(id,i);
        }
    }
    lines
}
#[derive(Clone)]
struct Proven { conclusion: OccId, hyps: BTreeSet<OccId> }
fn discharge(s: &mut Store, hyps: &mut BTreeSet<OccId>, target: OccId) {
    // An unsuccessful candidate produces no judgement of sameness. Successful
    // discharges have full certificates, including when the two handles coincide.
    hyps.retain(|&h| s.identify(h,target).is_err());
}

pub struct Replay {
    pub lines: usize, pub final_id: u64, pub writes: usize, pub ids: usize,
    pub before_final_id: u64, pub arrows: Option<ArrowStats>,
}
pub fn replay(a: &Arena, theory: &Theory, p: &Proof, root: StepId, tree: bool, mode: Option<LinkMode>) -> Result<Replay> {
    let lines = layout(p,root,tree);
    let mut s = Store::default();
    let mut proven: Vec<Proven> = Vec::new();
    let mut projection = Projection::default();
    let mut final_id = 0;
    let mut before_final_id = 0;
    for (index,line) in lines.iter().enumerate() {
        let ps: Vec<_> = line.prems.iter().map(|&i| &proven[i]).collect();
        let c = |i:usize| ps[i].conclusion;
        let mut hyps: BTreeSet<_> = ps.iter().flat_map(|p| p.hyps.iter().copied()).collect();
        let conclusion = match p.step(line.source).rule {
            Rule::Axiom(i) => import(&mut s,a,theory.get_by_index(i).map_err(|e| e.0)?.1)?,
            Rule::Assume(f) => { let h=import(&mut s,a,f)?; hyps.insert(h); h }
            Rule::ImpI { discharged,.. } => {
                let h=import(&mut s,a,discharged)?;
                discharge(&mut s,&mut hyps,h);
                s.join(Head::Imp,&[h,c(0)])?
            }
            Rule::ImpE { .. } => {
                let ant=s.operands(c(0),Head::Imp)?[0];
                let start=s.clock;
                let cert=s.identify(c(1),ant)?;
                let res=if index+1==lines.len() {
                    final_id=s.clock-start; before_final_id=start;
                    s.contradict(c(1),c(0),cert)?
                } else { s.mp(c(1),c(0),cert)? };
                s.copy(res)?
            }
            Rule::AllI { var,.. } => {
                if hyps.iter().any(|&h|s.free(h,var)) {return Err("eigenvariable in assumption".into());}
                let body=s.rebind(c(0),Binding::Close(var))?;
                s.join(Head::All,&[body])?
            }
            Rule::AllE { term,.. } => {
                let body=s.operands(c(0),Head::All)?[0];
                let t=import(&mut s,a,term)?;
                if !s.node(t).head.term() {return Err("non-term instance".into());}
                s.rebind(body,Binding::Open(t))?
            }
            Rule::AndI {..} => s.join(Head::And,&[c(0),c(1)])?,
            Rule::AndEL {..} | Rule::AndER {..} => {
                let right=matches!(p.step(line.source).rule,Rule::AndER{..});
                s.copy(s.operands(c(0),Head::And)?[usize::from(right)])?
            }
            Rule::OrIL {right_fml,..} => {let r=import(&mut s,a,right_fml)?; s.join(Head::Or,&[c(0),r])?}
            Rule::OrIR {left_fml,..} => {let l=import(&mut s,a,left_fml)?; s.join(Head::Or,&[l,c(0)])?}
            Rule::OrE {..} | Rule::IffI {..} => {
                if let Rule::IffI {fwd_hyp,bwd_hyp,..}=p.step(line.source).rule {
                    let l=import(&mut s,a,fwd_hyp)?; let r=import(&mut s,a,bwd_hyp)?;
                    s.identify(c(0),r)?; s.identify(c(1),l)?;
                    let mut lh=ps[0].hyps.clone(); let mut rh=ps[1].hyps.clone();
                    discharge(&mut s,&mut lh,l); discharge(&mut s,&mut rh,r);
                    lh.extend(rh); hyps=lh; s.join(Head::Iff,&[l,r])?
                } else {
                    let lr=s.operands(c(0),Head::Or)?;
                    let mut lh=ps[1].hyps.clone(); let mut rh=ps[2].hyps.clone();
                    discharge(&mut s,&mut lh,lr[0]); discharge(&mut s,&mut rh,lr[1]);
                    hyps=ps[0].hyps.clone(); hyps.extend(lh); hyps.extend(rh);
                    s.identify(c(1),c(2))?; s.copy(c(1))?
                }
            }
            Rule::IffEL {..} | Rule::IffER {..} => {
                let lr=s.operands(c(0),Head::Iff)?;
                let i=usize::from(matches!(p.step(line.source).rule,Rule::IffER{..}));
                s.identify(c(1),lr[i])?; s.copy(lr[1-i])?
            }
            Rule::ExI {var,body_fml,witness,..} => {
                let body=import(&mut s,a,body_fml)?; let wit=import(&mut s,a,witness)?;
                if !s.node(wit).head.term() {return Err("non-term witness".into());}
                let bound=s.rebind(body,Binding::Close(var))?;
                let test=s.rebind(bound,Binding::Open(wit))?; s.identify(c(0),test)?;
                s.join(Head::Ex,&[bound])?
            }
            Rule::ExE {witness_var,..} => {
                let body=s.operands(c(0),Head::Ex)?[0]; let v=s.write(&[Head::Free(witness_var)])?;
                let pattern=s.rebind(body,Binding::Open(v))?;
                hyps=ps[1].hyps.clone(); discharge(&mut s,&mut hyps,pattern);
                hyps.extend(&ps[0].hyps);
                if s.free(c(1),witness_var) || hyps.iter().any(|&h|s.free(h,witness_var)) {
                    return Err("escaping existential witness".into());
                }
                s.copy(c(1))?
            }
            Rule::BotE {target,..} | Rule::BotC {target,..} => {
                s.operands(c(0),Head::Bot)?;
                let f=import(&mut s,a,target)?;
                if matches!(p.step(line.source).rule,Rule::BotC{..}) {
                    let neg=s.join(Head::Imp,&[f,c(0)])?; discharge(&mut s,&mut hyps,neg);
                }
                f
            }
        };
        if s.node(conclusion).head.term() {return Err("non-formula line".into());}
        let result=Proven { conclusion, hyps };
        if let Some(mode)=mode {
            projection.line(a,p,line,&ps,&result,&s,mode)?;
        }
        proven.push(result);
    }
    let last=proven.last().ok_or("empty proof")?;
    s.operands(last.conclusion,Head::Bot)?;
    if !last.hyps.is_empty() || final_id==0 {return Err("expected closed final contradiction".into());}
    Ok(Replay { lines:lines.len(), final_id, writes:s.nodes.len(), ids:s.certs.len(), before_final_id, arrows: if mode.is_some() { Some(projection.measure(&lines)?) } else { None } })
}

// The projection below assigns names to ports in already checked inference
// interfaces. Its equivalence classes are alphabet symbols in an arrow family.
// They cannot be passed to Store::mp as identity certificates.
type Slot = usize;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum LinkMode { Local, Detach, Sealed }
#[derive(Default)]
struct Ports { names: Vec<Slot> }
impl Ports {
    fn new_slot(&mut self) -> Slot {
        let i=self.names.len(); self.names.push(i); i
    }
    fn root(&mut self, mut i: Slot) -> Slot {
        while i!=self.names[i] {
            self.names[i]=self.names[self.names[i]]; i=self.names[i];
        }
        i
    }
    fn link(&mut self, a:Slot,b:Slot) {let a=self.root(a);let b=self.root(b); self.names[b]=a;}
}

#[derive(Clone,Copy,Debug,PartialEq,Eq,Ord,PartialOrd)]
enum Op { Var(Slot), Zero, Succ, Add, Exp }

#[derive(Clone,Debug,PartialEq,Eq,Ord,PartialOrd)]
struct Arrow { target: Slot, term: Vec<Op> }
impl Arrow {
    fn substitutes(&self, other:&Arrow) -> bool { other.term.contains(&Op::Var(self.target)) }
    fn product(&self, other:&Arrow) -> Arrow {
        let mut term=Vec::new();
        for &op in &other.term {
            if op==Op::Var(self.target) { term.extend_from_slice(&self.term); } else {term.push(op);}
        }
        Arrow {target:other.target,term}
    }
}
type Family = BTreeSet<Arrow>;
fn extend(star:&mut Family, f:Arrow) -> u128 {
    // Charge one substitution act and one write per RHS token, also on
    // no-match products. Set insertion/deduplication is bookkeeping.
    let mut ticks=0u128;
    let mut product=|a:&Arrow,b:&Arrow,out:&mut Family|{
        if a.substitutes(b) {
            let c=a.product(b);ticks+=1+c.term.len() as u128;out.insert(c);
        }else{ticks+=1+b.term.len() as u128;}
    };
    let mut g=Family::from([f.clone()]);
    for a in star.iter() { product(a,&f,&mut g); }
    let mut h=Family::new();
    for b in star.iter() { for a in &g { product(a,b,&mut h); } }
    star.append(&mut g); star.append(&mut h); ticks
}

// 1981 uses a supplied identification at a compositional act. Keep the
// occurrence list (including duplicates) and the two sources of each new arrow.
#[derive(Default)]
struct Compositions { entries: Vec<(Arrow,Option<(usize,usize)>)> }
impl Compositions {
    fn compose(&mut self, outer:usize, inner:usize, links:&Ports) -> Result<usize> {
        let canonical=|mut x:Slot| {
            while links.names[x]!=x {x=links.names[x];} x
        };
        let outer_arrow=&self.entries.get(outer).ok_or("unknown outer arrow")?.0;
        let inner_arrow=&self.entries.get(inner).ok_or("unknown inner arrow")?.0;
        let mut text=outer_arrow.clone();
        let mut used=false;
        text.term.clear();
        for &op in &outer_arrow.term {
            if matches!(op,Op::Var(v) if canonical(v)==canonical(inner_arrow.target)) {
                text.term.extend_from_slice(&inner_arrow.term); used=true;
            } else {text.term.push(op);}
        }
        if !used {return Err("no identified intermediate slot".into());}
        let i=self.entries.len(); self.entries.push((text,Some((outer,inner)))); Ok(i)
    }
}

/// Extensional saturation when *all* supplied slot links remain licensed.
/// Seed multiplicity and the generating acts are kept in the event log.
/// A cap reports incomplete closure (including for a productive cycle).
fn close_1981(seeds:&[Arrow],ports:&Ports,cap:usize)->Result<Compositions>{
    let mut log=Compositions::default();let mut known=Family::new();
    for a in seeds{known.insert(a.clone());log.entries.push((a.clone(),None));}
    if known.len()>cap{return Err("1981 closure cap at seeds".into());}
    let mut i=0;
    while i<log.entries.len(){
        for j in 0..=i{
            for (outer,inner) in [(i,j),(j,i)]{
                if let Ok(k)=log.compose(outer,inner,ports){
                    if !known.insert(log.entries[k].0.clone()){log.entries.pop();}
                    else if known.len()>cap{return Err("1981 closure cap before saturation".into());}
                }
            }
        }
        i+=1;
    }Ok(log)
}

#[derive(Default)]
struct Interface {
    quant:Vec<Slot>, free:BTreeMap<SymId,Slot>, arrow:Option<Arrow>, seal:bool,
}
#[derive(Default)]
struct Projection {
    ports:Ports, faces:Vec<Interface>, hypotheses:BTreeMap<OccId,Vec<Slot>>,
}
impl Projection {
    fn line(&mut self, a:&Arena,p:&Proof,line:&Line, ps:&[&Proven], res:&Proven,s:&Store,mode:LinkMode) -> Result<()> {
        let quant=s.word(res.conclusion).iter().filter(|h|matches!(h,Head::All|Head::Ex)).count();
        let mut face=Interface { quant:(0..quant).map(|_|self.ports.new_slot()).collect(), ..Default::default() };
        let mut free=BTreeMap::new();
        for &i in &line.prems {
            for (&v,&slot) in &self.faces[i].free {
                if let Some(old)=free.insert(v,slot) {self.ports.link(old,slot);}
            }
        }
        let q=|i:usize| &self.faces[line.prems[i]].quant;
        let mut connect=|xs:&[Slot],ys:&[Slot]| -> Result<()> {
            if xs.len()!=ys.len() { return Err("quantifier interface length".into()); }
            for (&x,&y) in xs.iter().zip(ys) {self.ports.link(x,y);}
            Ok(())
        };
        match p.step(line.source).rule {
            Rule::Assume(_) => {self.hypotheses.insert(res.conclusion,face.quant.clone());}
            Rule::Axiom(_) => {}
            Rule::ImpE {..} => {
                let k=q(1).len();
                if mode!=LinkMode::Local {connect(q(1),&q(0)[..k])?;}
                connect(&q(0)[k..],&face.quant)?;
            }
            Rule::ImpI {..} => {
                let k=face.quant.len()-q(0).len();
                connect(q(0),&face.quant[k..])?;
                for h in ps[0].hyps.difference(&res.hyps) {
                    connect(&self.hypotheses[h],&face.quant[..k])?;
                }
            }
            Rule::AllI {var,..} => {
                face.seal=mode==LinkMode::Sealed && res.hyps.is_empty() && !s.word(res.conclusion).iter().any(|h|matches!(h,Head::Free(_)));
                if !face.seal {
                    connect(q(0),&face.quant[1..])?;
                    if let Some(slot)=free.remove(&var) {self.ports.link(slot,face.quant[0]);}
                } else {free.clear();}
            }
            Rule::AllE {term,..} => {
                connect(&q(0)[1..],&face.quant)?;
                let mut term_ops=Vec::new();
                let mut todo=vec![(term,false)];
                while let Some((id,done))=todo.pop() {
                    let n=a.node(id);
                    if !done && !n.args.is_empty() {
                        todo.push((id,true)); todo.extend(n.args.iter().rev().map(|&c|(c,false))); continue;
                    }
                    term_ops.push(match n.tag {
                        Tag::Var(v) => Op::Var(*free.entry(v).or_insert_with(||self.ports.new_slot())),
                        Tag::Fn(f) if f==a.s_zero && n.args.is_empty() => Op::Zero,
                        Tag::Fn(f) if f==a.s_succ && n.args.len()==1 => Op::Succ,
                        Tag::Fn(f) if f==a.s_exp && n.args.len()==1 => Op::Exp,
                        Tag::Fn(f) if f==a.s_add && n.args.len()==2 => Op::Add,
                        _ => return Err("unsupported arrow term".into()),
                    });
                }
                face.arrow=Some(Arrow {target:q(0)[0],term:term_ops});
            }
            _ => return Err("arrow projection requires the six-rule calculus".into()),
        }
        face.free=free; self.faces.push(face); Ok(())
    }
    fn measure(mut self, lines:&[Line]) -> Result<ArrowStats> {
        let mut at:Vec<Family>=Vec::new();
        let mut all=Family::new(); let mut seeds=0;let mut ticks=0;
        for (line,face) in lines.iter().zip(self.faces) {
            let mut inherited=Family::new();
            for &i in &line.prems {inherited.extend(at[i].iter().cloned());}
            if let Some(mut f)=face.arrow {
                f.target=self.ports.root(f.target);
                for op in &mut f.term {if let Op::Var(v)=op {*v=self.ports.root(*v);}}
                ticks+=extend(&mut inherited,f); seeds+=1;
                all.extend(inherited.iter().cloned());
            }
            at.push(if face.seal {Family::new()} else {inherited});
        }
        let mut report=stats(&all,seeds)?;report.product_ticks=ticks;Ok(report)
    }
}

pub struct ArrowStats {
    pub product_ticks:u128, pub seeds:usize, pub count:usize, pub max_size:usize, pub ground:String, pub open:bool,
}
// Decimal integers in base 10^9. The measured runs need at most 2^1024.
#[derive(Clone,Eq,PartialEq)]
struct Nat(Vec<u32>);
impl Nat {
    fn add(&self,b:&Nat) -> Nat {
        let mut v=Vec::new(); let mut carry=0;
        for i in 0..self.0.len().max(b.0.len()) {
            let n=self.0.get(i).copied().unwrap_or(0)+b.0.get(i).copied().unwrap_or(0)+carry;
            v.push(n%1_000_000_000); carry=n/1_000_000_000;
        }
        if carry!=0 {v.push(carry);} Nat(v)
    }
    fn exp(&self) -> Result<Nat> {
        if self.0.len()!=1 || self.0[0]>100_000 {return Err("exact numeral exceeds display budget".into());}
        let mut v=Nat(vec![1]); for _ in 0..self.0[0] {v=v.add(&v);} Ok(v)
    }
    fn larger(&self,b:&Nat) -> bool {(self.0.len(), self.0.iter().rev().collect::<Vec<_>>())>(b.0.len(),b.0.iter().rev().collect())}
    fn decimal(&self) -> String {
        let mut it=self.0.iter().rev(); let mut s=it.next().unwrap().to_string();
        for x in it { s.push_str(&format!("{x:09}")); } s
    }
}
fn stats(set:&Family,seeds:usize) -> Result<ArrowStats> {
    let mut max=Nat(vec![0]); let mut open=false; let mut size=0;
    for a in set {
        size=size.max(a.term.len()); let mut stack:Vec<Option<Nat>>=Vec::new();
        for &op in &a.term {
            let value=match op {
                Op::Var(_)=>{open=true;None}, Op::Zero=>Some(Nat(vec![0])),
                Op::Succ=>stack.pop().unwrap().map(|n|n.add(&Nat(vec![1]))),
                Op::Exp=>stack.pop().unwrap().map(|n|n.exp()).transpose()?,
                Op::Add=>{let r=stack.pop().unwrap();stack.pop().unwrap().zip(r).map(|(x,y)|x.add(&y))}
            };
            if let Some(v)=&value {if v.larger(&max) {max=v.clone();}}
            stack.push(value);
        }
    }
    Ok(ArrowStats {product_ticks:0,seeds,count:set.len(),max_size:size,ground:max.decimal(),open})
}

pub fn teeth() -> Result<()> {
    let mut s=Store::default(); let w=[Head::Fn(SymId(0),0),Head::F];
    let a=s.write(&w)?; let b=s.copy(a)?; let c=s.copy(b)?;
    let x=s.children(a)[0]; let y=s.children(b)[0];
    assert!(s.id_parts(x,y,&[],s.node(y).tick).is_err());
    assert!(s.id_parts(a,b,&[],s.clock+1).is_err());
    let ab=s.identify(a,b)?;
    let bc=s.identify(b,c)?;
    let bot=s.write(&[Head::Bot])?;
    let neg=s.join(Head::Imp,&[c,bot])?;
    let target=s.children(neg)[0];
    let tc=s.identify(target,c)?;
    assert!(s.contradict(c,neg,tc).is_err());
    let ct=s.sym(tc)?;
    assert!(s.contradict(a,neg,ct).is_err());
    let ac=s.trans(ab,bc)?; let at=s.trans(ac,ct)?; s.contradict(a,neg,at)?;
    let l=s.write(&[Head::Bound(0),Head::F,Head::All,Head::All])?;
    let r=s.write(&[Head::Bound(1),Head::F,Head::All,Head::All])?;
    assert!(s.identify(l,r).is_err());
    let first=Arrow {target:0,term:vec![Op::Var(1),Op::Succ]};
    let next=Arrow {target:1,term:vec![Op::Var(0),Op::Succ]};
    let mut set=Family::from([first.clone()]);
    for l in 2..=6 {extend(&mut set,next.clone());assert_eq!(stats(&set,l)?.max_size,1<<l);}
    let mut port=Ports::default(); for _ in 0..3 {port.new_slot();}
    let mut seq=Compositions::default();
    seq.entries.push((first,None)); seq.entries.push((Arrow {target:2,term:vec![Op::Zero]},None));
    assert!(seq.compose(0,1,&port).is_err()); port.link(1,2);
    let i=seq.compose(0,1,&port)?;
    assert_eq!(seq.entries[i].0.term,vec![Op::Zero,Op::Succ]);
    let ground=Arrow{target:2,term:vec![Op::Zero]};
    let outer=Arrow{target:0,term:vec![Op::Var(1),Op::Succ]};
    let wrap=Arrow{target:3,term:vec![Op::Var(0),Op::Succ]};port.new_slot();
    let sat=close_1981(&[ground.clone(),ground,outer,wrap],&port,20)?;
    assert_eq!(sat.entries.iter().filter(|(_,p)|p.is_none()).count(),4);
    assert!(sat.entries.iter().any(|(a,_)|a.target==3&&a.term==[Op::Zero,Op::Succ,Op::Succ]));
    assert!(close_1981(&[Arrow{target:0,term:vec![Op::Var(0),Op::Succ]}],&port,10).is_err());
    Ok(())
}

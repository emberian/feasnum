//! A two-sorted proof calculus with finite Carnap presentations.
//! The unit of proof length is a formula occurrence in the expanded proof tree.
use std::collections::{BTreeMap, BTreeSet as Set, VecDeque};
use std::fmt::Debug;

pub type Check<T> = Result<T, String>;
pub type Slot = usize;

fn require(ok: bool, reason: &str) -> Check<()> {
    if ok {
        Ok(())
    } else {
        Err(reason.into())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sort {
    K,
    D,
    Prop,
}
use Sort::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Head {
    Var(Slot),
    Num(usize),
    Seed(usize),
    Stock,
    Succ,
    Single,
    Union,
    Hf,
    Filter(Slot),
    Image(Slot, Slot),
    Eq,
    In,
    Co,
    Subset,
    Nonempty,
    Listed,
    False,
    And,
    Or,
    Imp,
    All(Slot),
    Ex(Slot),
}
use Head::*;
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Expr(pub Head, pub Vec<Expr>);

fn node(h: Head, args: &[Expr]) -> Expr {
    Expr(h, args.to_vec())
}
fn v(i: Slot) -> Expr {
    node(Var(i), &[])
}
fn num(i: usize) -> Expr {
    node(Num(i), &[])
}
fn seed(i: usize) -> Expr {
    node(Seed(i), &[])
}
fn un(h: Head, x: &Expr) -> Expr {
    node(h, std::slice::from_ref(x))
}
fn bin(h: Head, x: &Expr, y: &Expr) -> Expr {
    node(h, &[x.clone(), y.clone()])
}
fn single(x: &Expr) -> Expr {
    un(Single, x)
}
fn pair(x: &Expr, y: &Expr) -> Expr {
    bin(Union, &single(x), &single(y))
}
fn ordered(x: &Expr, y: &Expr) -> Expr {
    pair(&single(x), &pair(x, y))
}
fn iff(a: &Expr, b: &Expr) -> Expr {
    bin(And, &bin(Imp, a, b), &bin(Imp, b, a))
}
fn negate(a: &Expr) -> Expr {
    bin(Imp, a, &node(False, &[]))
}
fn sum(terms: impl IntoIterator<Item = Expr>) -> Expr {
    terms
        .into_iter()
        .reduce(|x, y| bin(Union, &x, &y))
        .unwrap_or_else(|| seed(0))
}
fn graph(entries: &[Expr]) -> Expr {
    sum(entries
        .iter()
        .enumerate()
        .map(|(i, t)| single(&ordered(&num(i + 1), t))))
}
fn listed(set: &Expr, entries: &[Expr]) -> Expr {
    let mut args = vec![set.clone(), graph(entries)];
    args.extend_from_slice(entries);
    Expr(Listed, args)
}

#[derive(Clone)]
pub struct Decl {
    pub name: &'static str,
    pub sort: Sort,
    pub floor: usize,
}
pub struct Config {
    pub slots: Vec<Decl>,
    pub m: usize,
    pub arrived: usize,
    pub length: usize,
    pub l0: usize,
    pub k: usize,
    // The designated f0 letters are not metavariables (p. 217).
    pub f0: Option<(Slot, Slot)>,
}
impl Config {
    fn slot(&self, s: Slot) -> Check<&Decl> {
        self.slots
            .get(s)
            .ok_or_else(|| format!("undeclared slot {s}"))
    }
    // The scale is used only in comparisons with machine-sized seed indices.
    fn scale(&self) -> u128 {
        let exp = self.l0.saturating_add(self.k);
        if exp >= 128 {
            u128::MAX
        } else {
            1u128 << exp
        }
    }
    fn middle_seed(&self, i: usize) -> bool {
        let l = self.scale();
        (i as u128).saturating_sub(40) > l && (i as u128) <= 500_000_000_000u128.saturating_mul(l)
    }
}

impl Expr {
    fn visit(&self, f: &mut impl FnMut(&Expr)) {
        for child in &self.1 {
            child.visit(f);
        }
        f(self);
    }
    fn binding(&self, child: usize) -> Option<Slot> {
        match self.0 {
            All(s) | Ex(s) => Some(s),
            Filter(s) | Image(s, _) if child == 1 => Some(s),
            _ => None,
        }
    }
    fn free(&self) -> Set<Slot> {
        let mut vars = Set::new();
        if let Var(s) = self.0 {
            vars.insert(s);
        }
        for (i, e) in self.1.iter().enumerate() {
            let mut sub = e.free();
            if let Some(s) = self.binding(i) {
                sub.remove(&s);
            }
            vars.extend(sub);
        }
        vars
    }
    fn subst(&self, s: Slot, t: &Expr) -> Check<Expr> {
        if self.0 == Var(s) {
            return Ok(t.clone());
        }
        let mut children = vec![];
        for (i, child) in self.1.iter().enumerate() {
            let binder = self.binding(i);
            if binder == Some(s) || !child.free().contains(&s) {
                children.push(child.clone());
            } else {
                require(
                    !binder.is_some_and(|b| t.free().contains(&b)),
                    "variable capture",
                )?;
                children.push(child.subst(s, t)?);
            }
        }
        Ok(Expr(self.0, children))
    }
    fn strokes(&self) -> usize {
        usize::from(self.0 == Succ) + self.1.iter().map(Expr::strokes).sum::<usize>()
    }
    fn sort(&self, c: &Config) -> Check<Sort> {
        let kids = self
            .1
            .iter()
            .map(|a| a.sort(c))
            .collect::<Check<Vec<_>>>()?;
        let terms = kids.iter().all(|x| *x != Prop);
        match (self.0, kids.as_slice()) {
            (Var(s), []) => Ok(c.slot(s)?.sort),
            (Num(i), []) if i > 0 => Ok(K),
            (Seed(i), []) if i <= c.m => Ok(D),
            (Stock, []) => Ok(D),
            (Succ, [K]) => Ok(K),
            (Single, [_]) if terms => Ok(D),
            (Hf, [D]) | (Union, [D, D]) => Ok(D),
            (Filter(s), [D, Prop]) => {
                c.slot(s)?;
                Ok(D)
            }
            (Image(s, z), [D, t]) if terms && c.slot(z)?.sort == *t => {
                c.slot(s)?;
                Ok(D)
            }
            (Eq, [a, b]) if terms && a == b => Ok(Prop),
            (In, [_, D]) if terms => Ok(Prop),
            (Co | Subset, [D, D]) | (Nonempty, [D]) | (False, []) => Ok(Prop),
            (Listed, [D, D, ..]) if terms => Ok(Prop),
            (And | Or | Imp, [Prop, Prop]) => Ok(Prop),
            (All(s) | Ex(s), [Prop]) => {
                c.slot(s)?;
                Ok(Prop)
            }
            _ => Err(format!("ill-typed {:?} on {kids:?}", self.0)),
        }
    }
}

// An object is its word of tags; equality never takes the quotient by membership.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tag {
    Seed(usize),
    Bracket(Word),
}
type Word = Set<Tag>;
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Number(usize),
    Set(Word),
}
use Value::{Number, Set as Object};
impl Value {
    fn sort(&self) -> Sort {
        match self {
            Number(_) => K,
            Object(_) => D,
        }
    }
    fn degree(&self) -> usize {
        match self {
            Number(i) => i - 1,
            Object(w) => word_degree(w),
        }
    }
    fn tag(&self) -> Tag {
        match self {
            Number(i) => Tag::Seed(*i),
            Object(w) => Tag::Bracket(w.clone()),
        }
    }
    fn members(&self, j: usize) -> Set<Value> {
        match self {
            Number(_) => Set::new(),
            Object(w) => w
                .iter()
                .filter_map(|tag| match tag {
                    Tag::Seed(i) if (1..=j).contains(i) => Some(Number(*i)),
                    Tag::Seed(_) => None,
                    Tag::Bracket(q) => Some(Object(q.clone())),
                })
                .collect(),
        }
    }
}
fn word_degree(w: &Word) -> usize {
    w.iter()
        .map(|t| match t {
            Tag::Seed(_) => 0,
            Tag::Bracket(q) => 1 + word_degree(q),
        })
        .max()
        .unwrap_or(0)
}
fn collect_set(vals: impl IntoIterator<Item = Value>) -> Value {
    let mut word: Word = vals.into_iter().map(|v| v.tag()).collect();
    if word.is_empty() {
        word.insert(Tag::Seed(0));
    }
    Object(word)
}

// Only quantified layers need enumeration. Higher ambient words are represented
// exactly by the same grammar and can be constructed and compared on demand.
struct Model<'a> {
    c: &'a Config,
    caps: Vec<usize>,
    j: usize,
    rho: usize,
    // Candidate terms from checked existential introductions, keyed by the
    // exact annotated existential. A candidate must still satisfy its matrix.
    witnesses: BTreeMap<&'a Expr, Vec<&'a Expr>>,
}
impl Model<'_> {
    fn words(&self, r: usize) -> Check<Vec<Value>> {
        // Resource errors are distinct from a mathematical counterexample.
        require(self.c.m < 20, "enumeration limit (seed alphabet)")?;
        let base = self.c.m + 1;
        let mut width = base;
        for _ in 0..r {
            width = base + (1usize << width) - 1;
            require(width <= 20, "enumeration limit (bracket alphabet)")?;
        }
        let mut tags: Vec<_> = (0..=self.c.m).map(Tag::Seed).collect();
        if r > 0 {
            tags.extend(self.words(r - 1)?.iter().map(Value::tag));
        }
        Ok((1..1usize << tags.len())
            .map(|mask| {
                Object(
                    tags.iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, t)| t.clone())
                        .collect(),
                )
            })
            .collect())
    }
    fn range(&self, s: Slot) -> Check<Vec<Value>> {
        let h = self.caps[s];
        match self.c.slot(s)?.sort {
            K => Ok((1..=h + 1).map(Number).collect()),
            D => self.words(h),
            Prop => Err("formula slot".into()),
        }
    }
    fn admits(&self, s: Slot, x: &Value) -> bool {
        x.sort() == self.c.slots[s].sort && x.degree() <= self.caps[s]
    }
    fn ambient(&self, x: &Value) -> bool {
        match x {
            Number(i) => (1..=self.j).contains(i),
            Object(_) => x.degree() <= self.rho,
        }
    }
    fn size(&self) -> String {
        let mut previous = Some(0u128);
        let mut printed = String::from("0");
        for _ in 0..=self.rho {
            let exponent = previous.and_then(|p| p.checked_add(self.c.m as u128 + 1));
            previous = exponent.filter(|e| *e < 128).map(|e| (1u128 << e) - 1);
            printed = if let Some(n) = previous {
                n.to_string()
            } else if let Some(e) = exponent {
                format!("(2^{e}-1)")
            } else {
                format!("(2^({}+{printed})-1)", self.c.m + 1)
            };
        }
        previous
            .and_then(|p| p.checked_add(self.j as u128))
            .map_or_else(|| format!("{}+{printed}", self.j), |n| n.to_string())
    }
}
type Env = Vec<Option<Value>>;
fn bind<T>(env: &mut Env, s: Slot, x: Value, f: impl FnOnce(&mut Env) -> Check<T>) -> Check<T> {
    let old = env[s].replace(x);
    let r = f(env);
    env[s] = old;
    r
}

impl Model<'_> {
    fn term(&self, e: &Expr, env: &mut Env) -> Check<Value> {
        let sub = |i: usize, env: &mut Env| self.term(&e.1[i], env);
        let val = match e.0 {
            Var(s) => env[s].clone().ok_or("unassigned slot")?,
            Num(i) => Number(i),
            Seed(i) => Object([Tag::Seed(i)].into()),
            Stock => Object((0..=self.c.m).map(Tag::Seed).collect()),
            Succ => {
                let Number(i) = sub(0, env)? else {
                    return Err("successor sort".into());
                };
                Number(i + 1)
            }
            Single => Object([sub(0, env)?.tag()].into()),
            Union => {
                let (Object(mut a), Object(b)) = (sub(0, env)?, sub(1, env)?) else {
                    return Err("union sort".into());
                };
                a.extend(b);
                Object(a)
            }
            Hf => {
                let r = sub(0, env)?.degree();
                let mut w: Word = (0..=self.c.m).map(Tag::Seed).collect();
                w.extend(self.words(r)?.iter().map(Value::tag));
                Object(w)
            }
            Filter(s) | Image(s, _) => {
                let mut out = Set::new();
                for x in sub(0, env)?.members(self.j) {
                    if e.0 == Filter(s) && x.sort() != self.c.slots[s].sort {
                        continue;
                    }
                    require(self.admits(s, &x), "member outside comprehension binder")?;
                    bind(env, s, x.clone(), |env| {
                        if let Image(_, z) = e.0 {
                            let output = self.term(&e.1[1], env)?;
                            require(
                                self.admits(z, &output),
                                "replacement output outside declared slot",
                            )?;
                            out.insert(output);
                        } else if self.truth(&e.1[1], env)? {
                            out.insert(x);
                        }
                        Ok(())
                    })?;
                }
                collect_set(out)
            }
            _ => return Err("formula in term position".into()),
        };
        require(self.ambient(&val), "term outside ambient cut")?;
        Ok(val)
    }
    fn truth(&self, e: &Expr, env: &mut Env) -> Check<bool> {
        let t = |i: usize, env: &mut Env| self.term(&e.1[i], env);
        let f = |i: usize, env: &mut Env| self.truth(&e.1[i], env);
        Ok(match e.0 {
            Eq => t(0, env)? == t(1, env)?,
            In => t(1, env)?.members(self.j).contains(&t(0, env)?),
            Co | Subset => {
                let a = t(0, env)?.members(self.j);
                let b = t(1, env)?.members(self.j);
                if e.0 == Co {
                    a == b
                } else {
                    a.is_subset(&b)
                }
            }
            Nonempty => !t(0, env)?.members(self.j).is_empty(),
            Listed => {
                let entries = e.1[2..]
                    .iter()
                    .map(|x| self.term(x, env))
                    .collect::<Check<Vec<_>>>()?;
                let codes = t(1, env)?.members(self.j);
                let mut domain = Set::new();
                let mut range = Set::new();
                for code in &codes {
                    // Decode {{a},{a,b}} from its members, including the a=b case.
                    let parts = code.members(self.j);
                    let mut sets = parts.iter().map(|q| q.members(self.j));
                    let Some(mut common) = sets.next() else {
                        return Ok(false);
                    };
                    let mut both = common.clone();
                    for q in sets {
                        common.retain(|x| q.contains(x));
                        both.extend(q);
                    }
                    if common.len() != 1 || both.len() > 2 {
                        return Ok(false);
                    }
                    let a = common.into_iter().next().unwrap();
                    both.remove(&a);
                    let b = both.into_iter().next().unwrap_or_else(|| a.clone());
                    let singleton = collect_set([a.clone()]);
                    let unordered = collect_set([a.clone(), b.clone()]);
                    if code != &collect_set([singleton, unordered]) {
                        return Ok(false);
                    }
                    let Number(i) = a else {
                        return Ok(false);
                    };
                    if entries.get(i - 1) != Some(&b) || !domain.insert(i) {
                        return Ok(false);
                    }
                    range.insert(b);
                }
                domain.len() == entries.len() && range == t(0, env)?.members(self.j)
            }
            False => false,
            And | Or | Imp => {
                let (a, b) = (f(0, env)?, f(1, env)?);
                match e.0 {
                    And => a && b,
                    Or => a || b,
                    _ => !a || b,
                }
            }
            All(s) | Ex(s) => {
                let universal = e.0 == All(s);
                // ∃y (y=t ∧ B) has exactly one candidate whenever t is defined.
                if !universal && e.1[0].0 == And {
                    let eq = &e.1[0].1[0];
                    if eq.0 == Eq && eq.1[0] == v(s) && !eq.1[1].free().contains(&s) {
                        let value = self.term(&eq.1[1], env)?;
                        return if self.admits(s, &value) {
                            bind(env, s, value, |env| f(0, env))
                        } else {
                            Ok(false)
                        };
                    }
                }
                if !universal {
                    for t in self.witnesses.get(e).into_iter().flatten() {
                        if t.free().iter().all(|&s| env[s].is_some()) {
                            let value = self.term(t, env)?;
                            if self.admits(s, &value) && bind(env, s, value, |env| f(0, env))? {
                                return Ok(true);
                            }
                        }
                    }
                }
                for x in self.range(s)? {
                    if bind(env, s, x, |env| f(0, env))? != universal {
                        return Ok(!universal);
                    }
                }
                universal
            }
            _ => return Err("term in formula position".into()),
        })
    }
    fn assignments(
        &self,
        vars: &[Slot],
        env: &mut Env,
        action: &mut impl FnMut(&mut Env) -> Check<()>,
    ) -> Check<()> {
        if let Some((&s, rest)) = vars.split_first() {
            for x in self.range(s)? {
                bind(env, s, x, |env| self.assignments(rest, env, action))?;
            }
            Ok(())
        } else {
            action(env)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Arrow(Expr, Slot);
fn product(a: &Arrow, b: &Arrow) -> Check<Arrow> {
    Ok(Arrow(b.0.subst(a.1, &a.0)?, b.1))
}
type Family = Set<Arrow>;
fn extend(star: &Family, f: &Arrow) -> Check<Family> {
    let mut g = Family::from([f.clone()]);
    for a in star {
        g.insert(product(a, f)?);
    }
    let mut family = star.clone();
    for a in &g {
        for b in star {
            family.insert(product(a, b)?);
        }
    }
    family.extend(g);
    Ok(family)
}

// Upper bounds are maxima of affine expressions (constant or slot + offset).
#[derive(Clone, Debug)]
struct Bound {
    base: usize,
    inputs: Vec<(Slot, usize)>,
}
impl Bound {
    fn constant(base: usize) -> Self {
        Self {
            base,
            inputs: vec![],
        }
    }
    fn shift(mut self, n: usize) -> Check<Self> {
        self.base = self
            .base
            .checked_add(n)
            .ok_or("constructor degree overflow")?;
        for (_, w) in &mut self.inputs {
            *w = w.checked_add(n).ok_or("constructor cost overflow")?;
        }
        Ok(self)
    }
    fn join(mut self, b: Self) -> Self {
        self.base = self.base.max(b.base);
        self.inputs.extend(b.inputs);
        self
    }
    fn at(&self, caps: &[usize]) -> Check<usize> {
        self.inputs.iter().try_fold(self.base, |largest, &(s, w)| {
            Ok(largest.max(caps[s].checked_add(w).ok_or("slot degree overflow")?))
        })
    }
}
fn bound(e: &Expr, c: &Config) -> Check<Bound> {
    let b = |i: usize| bound(&e.1[i], c);
    Ok(match e.0 {
        Var(s) => Bound {
            base: 0,
            inputs: vec![(s, 0)],
        },
        Num(i) => Bound::constant(i - 1),
        Seed(_) | Stock => Bound::constant(0),
        Succ | Hf => b(0)?.shift(1)?,
        Single if e.1[0].sort(c)? == K => Bound::constant(0),
        Single => b(0)?.shift(1)?,
        Union => b(0)?.join(b(1)?),
        Filter(_) => b(0)?,
        Image(_, _) if e.1[1].sort(c)? == K => Bound::constant(0),
        Image(_, z) => Bound {
            base: 1,
            inputs: vec![(z, 1)],
        },
        _ => return Err("formula has no degree".into()),
    })
}

struct Tarjan<'a> {
    edges: &'a [Vec<(Slot, usize)>],
    time: usize,
    index: Vec<usize>,
    low: Vec<usize>,
    stack: Vec<Slot>,
    on: Vec<bool>,
    component: Vec<usize>,
    count: usize,
}
impl Tarjan<'_> {
    fn visit(&mut self, x: Slot) {
        self.time += 1;
        self.index[x] = self.time;
        self.low[x] = self.time;
        self.stack.push(x);
        self.on[x] = true;
        for &(y, _) in &self.edges[x] {
            if self.index[y] == 0 {
                self.visit(y);
                self.low[x] = self.low[x].min(self.low[y]);
            } else if self.on[y] {
                self.low[x] = self.low[x].min(self.index[y]);
            }
        }
        if self.low[x] == self.index[x] {
            loop {
                let y = self.stack.pop().unwrap();
                self.on[y] = false;
                self.component[y] = self.count;
                if x == y {
                    break;
                }
            }
            self.count += 1;
        }
    }
}
fn solve(c: &Config, arrows: &[Arrow]) -> Check<Vec<usize>> {
    let n = c.slots.len();
    let mut floors: Vec<_> = c.slots.iter().map(|s| s.floor).collect();
    let mut edges = vec![vec![]; n];
    for Arrow(t, s) in arrows {
        require(t.sort(c)? == c.slot(*s)?.sort, "arrow sort")?;
        let b = bound(t, c)?;
        floors[*s] = floors[*s].max(b.base);
        for (u, w) in b.inputs {
            edges[u].push((*s, w));
        }
    }
    let mut tarjan = Tarjan {
        edges: &edges,
        time: 0,
        index: vec![0; n],
        low: vec![0; n],
        stack: vec![],
        on: vec![false; n],
        component: vec![0; n],
        count: 0,
    };
    for x in 0..n {
        if tarjan.index[x] == 0 {
            tarjan.visit(x)
        }
    }
    let group = tarjan.component;
    let mut caps = vec![0; tarjan.count];
    let mut dag = vec![vec![]; tarjan.count];
    let mut incoming = vec![0; tarjan.count];
    for x in 0..n {
        let u = group[x];
        caps[u] = caps[u].max(floors[x]);
        for &(y, w) in &edges[x] {
            let v = group[y];
            if u == v {
                require(w == 0, "wdc: positive C-cycle")?;
            } else {
                dag[u].push((v, w));
                incoming[v] += 1;
            }
        }
    }
    let mut ready: VecDeque<_> = (0..caps.len()).filter(|&i| incoming[i] == 0).collect();
    while let Some(u) = ready.pop_front() {
        for &(v, w) in &dag[u] {
            caps[v] = caps[v].max(caps[u].checked_add(w).ok_or("slot degree overflow")?);
            incoming[v] -= 1;
            if incoming[v] == 0 {
                ready.push_back(v);
            }
        }
    }
    Ok(group.into_iter().map(|g| caps[g]).collect())
}

#[derive(Clone, Debug)]
pub enum Rule {
    Ground,
    Refl,
    PairCases,
    EqualitySubst(Slot, Expr),
    SingleElim,
    SingleMember,
    UnionMember,
    Logic,
    Mp,
    Conjoin,
    Generalize,
    ExistsLeft,
    Instantiate(Expr),
    AllElim(Expr),
    Witness(Expr),
    Ca(Vec<Expr>),
    Induction(Slot, Slot),
    Restrict,
    Extend,
    SingletonList,
    JoinLists,
    Cover,
    UnitMember,
    FilterSort,
    SmallPeano,
    PowerBound,
    Separate(Expr),
    MapInto,
    SeedName(usize),
    NamedElim(usize),
}
#[derive(Clone, Debug)]
pub struct Proof {
    pub f: Expr,
    pub rule: Rule,
    pub premises: Vec<Proof>,
}
fn line(rule: Rule, f: Expr, premises: Vec<Proof>) -> Proof {
    Proof { f, rule, premises }
}
fn leaf(rule: Rule, f: Expr) -> Proof {
    line(rule, f, vec![])
}
fn general(p: Proof, s: Slot) -> Proof {
    line(Rule::Generalize, un(All(s), &p.f), vec![p])
}
fn conjunct(p: Proof, q: Proof) -> Proof {
    line(Rule::Conjoin, bin(And, &p.f, &q.f), vec![p, q])
}
fn mp(p: Proof, q: Proof) -> Proof {
    line(Rule::Mp, q.f.1[1].clone(), vec![p, q])
}
fn witness(s: Slot, t: &Expr, body: &Expr) -> Check<Proof> {
    Ok(leaf(
        Rule::Witness(t.clone()),
        bin(Imp, &body.subst(s, t)?, &un(Ex(s), body)),
    ))
}
fn exists_from(p: Proof, s: Slot, t: &Expr, body: &Expr) -> Check<Proof> {
    Ok(mp(p, witness(s, t, body)?))
}
fn refl(x: &Expr) -> Proof {
    leaf(Rule::Refl, bin(Eq, x, x))
}

// A singleton is the diagonal case of an unordered pair.
fn components(e: &Expr) -> Check<(&Expr, &Expr)> {
    match (e.0, e.1.as_slice()) {
        (Single, [a]) => Ok((a, a)),
        (Union, [a, b]) if a.0 == Single && b.0 == Single => Ok((&a.1[0], &b.1[0])),
        _ => Err("expected displayed unordered pair".into()),
    }
}
fn pair_cases(a: &Expr) -> Check<Expr> {
    require(matches!(a.0, Eq | Co), "pair comparison")?;
    let ((x, y), (u, v)) = (components(&a.1[0])?, components(&a.1[1])?);
    let direct = bin(And, &bin(Eq, x, u), &bin(Eq, y, v));
    let crossed = bin(And, &bin(Eq, x, v), &bin(Eq, y, u));
    Ok(bin(Imp, a, &bin(Or, &direct, &crossed)))
}
fn pair_law(a: Expr) -> Check<Proof> {
    Ok(leaf(Rule::PairCases, pair_cases(&a)?))
}

fn ordered_projection(relation: Head, a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Check<Proof> {
    let antecedent = bin(relation, &ordered(a, b), &ordered(c, d));
    let mut laws = vec![pair_law(antecedent.clone())?];
    for left in [single(a), pair(a, b)] {
        for right in [single(c), pair(c, d)] {
            laws.push(pair_law(bin(Eq, &left, &right))?);
        }
    }
    let coordinates = bin(And, &bin(Eq, a, c), &bin(Eq, b, d));
    Ok(line(Rule::Logic, bin(Imp, &antecedent, &coordinates), laws))
}

// Single-succedent positive sequent rules, with atomic equality closure.
// The left implication is consumed on application. Search is deliberately incomplete.
fn entails(mut ctx: Vec<Expr>, goal: &Expr) -> bool {
    if ctx.contains(goal) || ctx.iter().any(|f| f.0 == False) {
        return true;
    }
    if goal.0 == Imp {
        ctx.push(goal.1[0].clone());
        return entails(ctx, &goal.1[1]);
    }
    if goal.0 == And {
        return goal.1.iter().all(|q| entails(ctx.clone(), q));
    }
    if let Some(i) = ctx.iter().position(|a| a.0 == And || a.0 == Or) {
        let a = ctx.swap_remove(i);
        if a.0 == And {
            ctx.extend(a.1);
            return entails(ctx, goal);
        }
        return a.1.into_iter().all(|e| {
            let mut c = ctx.clone();
            c.push(e);
            entails(c, goal)
        });
    }
    if goal.0 == Eq {
        let mut seen = Set::from([&goal.1[0]]);
        loop {
            let n = seen.len();
            for a in ctx.iter().filter(|a| a.0 == Eq) {
                if seen.contains(&a.1[0]) || seen.contains(&a.1[1]) {
                    seen.extend(a.1.iter());
                }
            }
            if seen.contains(&goal.1[1]) {
                return true;
            }
            if n == seen.len() {
                break;
            }
        }
    }
    for i in 0..ctx.len() {
        if ctx[i].0 != Imp {
            continue;
        }
        let mut rest = ctx.clone();
        let ax = rest.swap_remove(i);
        // Forward chaining on the antecedent known at this branch.
        let facts = rest.iter().filter(|e| e.0 != Imp).cloned().collect();
        if entails(facts, &ax.1[0]) {
            // Firing is monotone: the consequent subsumes the consumed implication,
            // so the choice is committed. Retrying the other orders after a failure
            // made n loops `P -> P` cost n! calls.
            if !rest.contains(&ax.1[1]) {
                rest.push(ax.1[1].clone());
            }
            return entails(rest, goal);
        }
    }
    goal.0 == Or && goal.1.iter().any(|q| entails(ctx.clone(), q))
}

// Identify every child occurrence before its parent. Slot labels are the
// certificate of intended identification; a different label needs a renaming rule.
fn collate(x: &Expr, y: &Expr, ticks: &mut usize) -> Check<()> {
    require(x.1.len() == y.1.len(), "collation arity")?;
    for (a, b) in x.1.iter().zip(&y.1) {
        collate(a, b, ticks)?;
    }
    require(x.0 == y.0, "collation head/slot mismatch")?;
    *ticks += 1;
    Ok(())
}
fn shape(ok: bool) -> Check<()> {
    require(ok, "inference shape")
}
fn split(e: &Expr, h: Head) -> Check<(&Expr, &Expr)> {
    shape(e.0 == h && e.1.len() == 2)?;
    Ok((&e.1[0], &e.1[1]))
}
fn quant(e: &Expr, universal: bool) -> Check<(Slot, &Expr)> {
    match e.0 {
        All(s) if universal => Ok((s, &e.1[0])),
        Ex(s) if !universal => Ok((s, &e.1[0])),
        _ => Err("expected quantified formula".into()),
    }
}
fn sep_law(term: &Expr, z: &Expr) -> Check<Expr> {
    let Filter(s) = term.0 else {
        return Err("expected separation".into());
    };
    let selected = bin(And, &bin(In, z, &term.1[0]), &term.1[1].subst(s, z)?);
    Ok(iff(&bin(In, z, term), &selected))
}
fn image_law(term: &Expr) -> Check<Expr> {
    let Image(s, _) = term.0 else {
        return Err("expected witnessed image".into());
    };
    require(!term.1[0].free().contains(&s), "image parameter capture")?;
    Ok(un(
        All(s),
        &bin(Imp, &bin(In, &v(s), &term.1[0]), &bin(In, &term.1[1], term)),
    ))
}

#[derive(Default)]
struct Stats {
    lines: usize,
    pruned: usize,
    ticks: usize,
    variables: Set<Slot>,
    arrows: Vec<Arrow>,
    numeric_strokes: usize,
}
struct Row<'a> {
    p: &'a Proof,
    arrows: Vec<Arrow>,
    inputs: Vec<usize>,
    in_r: bool,
    induction: Vec<Slot>,
}
fn inspect<'a>(
    p: &'a Proof,
    c: &Config,
    in_r: bool,
    ind: &[Slot],
    st: &mut Stats,
    rows: &mut Vec<Row<'a>>,
) -> Check<usize> {
    st.lines += 1;
    st.pruned += usize::from(in_r);
    let inductive = matches!(p.rule, Rule::Ca(_) | Rule::Induction(..));
    let mut inside = ind.to_vec();
    if let Rule::Induction(x, _) = p.rule {
        inside.push(x);
    }
    let inputs = p
        .premises
        .iter()
        .map(|q| inspect(q, c, in_r && !inductive, &inside, st, rows))
        .collect::<Check<Vec<_>>>()?;
    let args: Vec<_> = p.premises.iter().map(|p| &p.f).collect();
    let f = &p.f;
    shape(f.sort(c)? == Prop)?;
    let mut explicit = vec![];
    f.visit(&mut |e| match e.0 {
        Seed(i) => explicit.push(i),
        Var(s) | All(s) | Ex(s) | Filter(s) | Image(s, _) => {
            st.variables.insert(s);
        }
        _ => (),
    });
    // Schematically supplied logical and defining laws play the role of
    // inductive axioms too. Ground computational literals have no presentation.
    if inductive || (p.premises.is_empty() && !matches!(p.rule, Rule::Ground | Rule::SeedName(_))) {
        for i in explicit {
            require(!c.middle_seed(i), "C: middle seed in inductive axiom")?;
        }
    }
    let mut arrows = vec![];
    let mut id = |a: &Expr, b: &Expr| collate(a, b, &mut st.ticks);

    match (&p.rule, args.as_slice()) {
        (Rule::Ground, []) => {
            let atom = |x: &Expr| matches!(x.0, Eq | Co | In | Subset | Nonempty);
            shape(
                f.free().is_empty()
                    && (atom(f) || (f.0 == Imp && atom(&f.1[0]) && f.1[1].0 == False)),
            )?;
        }
        (Rule::Refl, []) => {
            let (a, b) = split(f, Eq)?;
            id(a, b)?;
        }
        (Rule::EqualitySubst(s, context), []) => {
            let (eq, tail) = split(f, Imp)?;
            let (a, b) = split(eq, Eq)?;
            shape(context.sort(c)? == Prop && c.slot(*s)?.sort == a.sort(c)?)?;
            st.variables.insert(*s);
            id(
                tail,
                &bin(Imp, &context.subst(*s, a)?, &context.subst(*s, b)?),
            )?;
        }
        (Rule::SingleElim, []) => {
            let (hyp, result) = split(f, Imp)?;
            let (x, singleton) = split(hyp, In)?;
            shape(singleton.0 == Single)?;
            id(result, &bin(Eq, x, &singleton.1[0]))?;
        }
        (Rule::UnionMember | Rule::SingleMember, []) => {
            let (forward, _) = split(f, And)?;
            let (member, _) = split(forward, Imp)?;
            let (z, set) = split(member, In)?;
            let rhs = if matches!(p.rule, Rule::UnionMember) {
                let (left, right) = split(set, Union)?;
                bin(Or, &bin(In, z, left), &bin(In, z, right))
            } else {
                shape(set.0 == Single)?;
                bin(Eq, z, &set.1[0])
            };
            id(f, &iff(member, &rhs))?;
        }
        (Rule::PairCases, []) => {
            let (a, _) = split(f, Imp)?;
            id(f, &pair_cases(a)?)?;
        }
        (Rule::Logic, _) => require(
            entails(args.iter().map(|f| (*f).clone()).collect(), f),
            "propositional/equality inference",
        )?,
        (Rule::Mp, [a, ab]) => {
            let (a2, b) = split(ab, Imp)?;
            id(a, a2)?;
            id(b, f)?;
        }
        (Rule::Conjoin, [a, b]) => id(f, &bin(And, a, b))?,
        (Rule::Generalize, [a]) => {
            let (_, body) = quant(f, true)?;
            id(body, a)?;
        }
        // From A(i) -> C with arbitrary i, infer (exists i A(i)) -> C.
        (Rule::ExistsLeft, [a]) => {
            let (ex, conclusion) = split(f, Imp)?;
            let (s, body) = quant(ex, false)?;
            require(
                !conclusion.free().contains(&s),
                "existential eigenvariable in conclusion",
            )?;
            id(a, &bin(Imp, body, conclusion))?;
        }
        (Rule::Instantiate(t) | Rule::Witness(t), []) => {
            let (a, b) = split(f, Imp)?;
            let universal = matches!(p.rule, Rule::Instantiate(_));
            let (s, body) = quant(if universal { a } else { b }, universal)?;
            require(!t.free().contains(&s), "self-containing Bernays term")?;
            id(&body.subst(s, t)?, if universal { b } else { a })?;
            arrows.push(Arrow(t.clone(), s));
        }
        (Rule::AllElim(t), [a]) => {
            let (s, body) = quant(a, true)?;
            require(
                t == &v(s) || !t.free().contains(&s),
                "self-containing instantiation",
            )?;
            id(f, &body.subst(s, t)?)?;
            arrows.push(Arrow(t.clone(), s));
        }
        (Rule::Ca(names), _) => {
            let (s, b) = quant(f, true)?;
            shape(names.len() == args.len())?;
            for (t, premise) in names.iter().zip(args) {
                shape(t.free().is_empty() && t.sort(c)? == c.slot(s)?.sort)?;
                id(&b.subst(s, t)?, premise)?;
            }
        }
        (Rule::Induction(x, k), _) => {
            let (s, b) = quant(f, true)?;
            shape(
                s == *x
                    && x != k
                    && c.slot(*x)?.sort == D
                    && c.slot(*k)?.sort == D
                    && !b.free().contains(k)
                    && Some(args.len()) == c.m.checked_add(3),
            )?;
            for (i, premise) in args[..=c.m].iter().enumerate() {
                id(&b.subst(s, &seed(i))?, premise)?;
            }
            id(args[c.m + 1], &bin(Imp, b, &b.subst(s, &single(&v(s)))?))?;
            id(
                args[c.m + 2],
                &bin(
                    Imp,
                    &bin(And, b, &b.subst(s, &v(*k))?),
                    &b.subst(s, &bin(Union, &v(s), &v(*k)))?,
                ),
            )?;
            arrows.push(Arrow(v(s), *k)); // all needed kernel summands fit k
        }
        (Rule::Restrict | Rule::Extend, []) => {
            let (a, b) = split(f, Imp)?;
            let (x, body) = quant(a, true)?;
            let (y, end) = quant(b, true)?;
            shape(x != y && c.slot(x)?.sort == c.slot(y)?.sort && !body.free().contains(&y))?;
            id(&body.subst(x, &v(y))?, end)?;
            if matches!(p.rule, Rule::Restrict) {
                arrows.push(Arrow(v(y), x));
            }
        }
        (Rule::SingletonList, []) => {
            shape(f.0 == Listed && f.1.len() == 3)?;
            id(f, &listed(&single(&f.1[2]), &f.1[2..]))?;
        }
        (Rule::JoinLists, [a, b]) => {
            shape(a.0 == Listed && b.0 == Listed)?;
            let mut entries = a.1[2..].to_vec();
            entries.extend_from_slice(&b.1[2..]);
            id(f, &listed(&bin(Union, &a.1[0], &b.1[0]), &entries))?;
        }
        (Rule::UnitMember, []) => {
            let (x, t) = split(f, In)?;
            let (a, b) = components(t)?;
            id(x, if x == a { a } else { b })?;
        }
        (Rule::FilterSort, []) => {
            let (a, bot) = split(f, Imp)?;
            let (z, t) = split(a, In)?;
            let Filter(s) = t.0 else {
                return Err("expected separation".into());
            };
            shape(bot.0 == False && z.sort(c)? != c.slot(s)?.sort)?;
        }
        (Rule::Cover, []) => {
            let (n, i) = split(f, In)?;
            shape(n.sort(c)? == K && i.0 == Stock)?;
        }
        (Rule::SmallPeano, []) => {
            let (a, b) = split(f, Imp)?;
            let (u, v) = split(a, Eq)?;
            shape(u.0 == Succ)?;
            if v.0 == Num(1) {
                shape(b.0 == False)?;
            } else {
                shape(v.0 == Succ)?;
                id(b, &bin(Eq, &u.1[0], &v.1[0]))?;
            }
        }
        (Rule::PowerBound, []) => {
            let (a, b) = split(f, Imp)?;
            let (z, x) = split(a, Subset)?;
            id(b, &bin(In, z, &un(Hf, x)))?;
        }
        (Rule::Separate(t), []) => {
            shape(t.sort(c)? == D)?;
            let Filter(s) = t.0 else {
                return Err("filter expected".into());
            };
            let (l, _) = split(f, And)?;
            let (a, _) = split(l, Imp)?;
            let (z, _) = split(a, In)?;
            shape(z.sort(c)? == c.slot(s)?.sort)?;
            id(f, &sep_law(t, z)?)?;
        }
        (Rule::MapInto, []) => {
            let (_, b) = quant(f, true)?;
            let (_, a) = split(b, Imp)?;
            let (_, t) = split(a, In)?;
            id(f, &image_law(t)?)?;
            let Image(_, z) = t.0 else {
                return Err("typed image expected".into());
            };
            arrows.push(Arrow(t.1[1].clone(), z));
        }
        (Rule::NamedElim(i), [a, identity]) => {
            let (s, b) = quant(a, true)?;
            let t = seed(*i);
            let synonym = single(&num(*i));
            require(
                *i > 0 && *i <= c.arrived,
                "unarrived seed-numeral identification",
            )?;
            id(identity, &bin(Eq, &t, &synonym))?;
            id(f, &b.subst(s, &t)?)?;
            arrows.extend([Arrow(t, s), Arrow(synonym, s)]);
        }
        (Rule::SeedName(i), []) => {
            require(
                *i > 0 && *i <= c.arrived,
                "unarrived seed-numeral identification",
            )?;
            id(f, &bin(Eq, &seed(*i), &single(&num(*i))))?;
        }
        _ => return Err(format!("wrong premises for {:?}", p.rule)),
    }
    for a in &arrows {
        st.arrows.push(a.clone());
    }
    let index = rows.len();
    rows.push(Row {
        p,
        arrows,
        inputs,
        in_r,
        induction: ind.to_vec(),
    });
    Ok(index)
}

fn variables(e: &Expr) -> Vec<Slot> {
    e.free().into_iter().collect()
}

// A syntactic proof of the all-superpositions proviso in b4(a).
// A compulsory bracket tag survives every admissible substitution and union.
// Substituting a_0 for every argument then distinguishes the result from
// each projection. The same invariant excludes every middle seed as output.
fn bracket_tag(e: &Expr, c: &Config) -> Check<bool> {
    Ok(match e.0 {
        Single => e.1[0].sort(c)? == D,
        Hf => true,
        Union => bracket_tag(&e.1[0], c)? || bracket_tag(&e.1[1], c)?,
        _ => false,
    })
}
// A second certificate covers operations preserving a finite subalgebra.
// To distinguish a term operation from every D-projection it suffices to
// distinguish its diagonal from identity. Generate the simultaneous tables
// of all diagonals, allowing independent preceding superpositions in each
// argument. Finite closure here concerns b4, not the F_p recurrence.
fn b4(t: &Expr, model: &Model) -> Check<bool> {
    if bracket_tag(t, model.c)? {
        return Ok(true);
    }
    let vars = variables(t);
    if (model.c.m as u128).saturating_sub(40) > model.c.scale() {
        let mut reflects = true;
        model.assignments(&vars, &mut vec![None; model.c.slots.len()], &mut |env| {
            let val = model.term(t, env)?;
            if let Object(w) = &val {
                if let Some(Tag::Seed(i)) = w.first() {
                    if w.len() == 1 && model.c.middle_seed(*i) {
                        reflects &= vars.iter().any(|&s| env[s].as_ref() == Some(&val));
                    }
                }
            }
            Ok(())
        })?;
        if !reflects {
            return Ok(false);
        }
    }
    let set_args: Vec<_> = vars
        .iter()
        .copied()
        .filter(|&s| model.c.slots[s].sort == D)
        .collect();
    if set_args.is_empty() {
        return Ok(true);
    } // outputs and all arguments have disjoint sorts
    let rank = set_args.iter().map(|&s| model.caps[s]).min().unwrap();
    let values = model.words(rank)?;
    let numerals = vars
        .iter()
        .filter(|&&s| model.c.slots[s].sort == K)
        .map(|&s| model.caps[s] + 1)
        .min()
        .unwrap_or(1);
    let identity: Vec<_> = values
        .iter()
        .flat_map(|x| std::iter::repeat_n(x.clone(), numerals))
        .collect();
    let mut tables = vec![identity.clone()];
    loop {
        let size = tables.len();
        let tuples = size
            .checked_pow(set_args.len() as u32)
            .ok_or("b4 table limit")?;
        require(tuples <= 100_000, "b4 table limit")?;
        for mut tuple in 0..tuples {
            let mut ids = vec![];
            for _ in &set_args {
                ids.push(tuple % size);
                tuple /= size;
            }
            let mut result = vec![];
            for pos in 0..identity.len() {
                let mut env = vec![None; model.c.slots.len()];
                for &s in &vars {
                    env[s] = Some(Number(1 + pos % numerals));
                }
                for (&s, &id) in set_args.iter().zip(&ids) {
                    env[s] = Some(tables[id][pos].clone());
                }
                let y = model.term(t, &mut env)?;
                if y.degree() > rank {
                    return Ok(false);
                } // this subalgebra does not certify closure
                result.push(y);
            }
            if result == identity {
                return Ok(false);
            }
            if !tables.contains(&result) {
                tables.push(result);
            }
        }
        if size == tables.len() {
            return Ok(true);
        }
    }
}
fn clauses_b(row: &Row, model: &Model, all: &[(&Arrow, bool)]) -> Check<()> {
    for &x in &row.induction {
        for Arrow(t, y) in &row.arrows {
            if t == &v(x) && *y == x {
                continue;
            } // b1
            if *y == x && t.free().is_empty() {
                // Braces of an arrived numeral denote the corresponding seed.
                let val = model.term(t, &mut vec![None; model.c.slots.len()])?;
                if !(1..=model.j).any(|i| val == Object([Tag::Seed(i)].into())) {
                    continue;
                }
            }
            if t == &v(x)
                && all
                    .iter()
                    .all(|(a, is_b1)| *is_b1 || !a.0.free().contains(y))
            {
                continue;
            }
            if model.c.slot(*y)?.sort == D && !t.free().is_empty() && b4(t, model)? {
                continue;
            }
            return Err("B: arrow outside b1-b3 and certified b4(a)".into());
        }
    }
    Ok(())
}
pub struct Report {
    pub model: String,
    pub m: usize,
    pub j: usize,
    pub rho: usize,
    pub caps: Vec<usize>,
    pub lines: usize,
    pub pruned: usize,
    pub arrows: usize,
    pub products: usize,
    pub strokes: usize,
    pub ticks: usize,
    pub valuations: usize,
}
pub fn check(c: &Config, p: &Proof) -> Check<Report> {
    check_mode(c, p, false)
}

// A sufficient equal-depth presentation. Give a variable in a variable arrow
// a canonical weight only if its quantifier occurrences certify it. At a finite
// Carnap premise, the subordination height increases by one (1981 p. 298).
fn depth_caps(c: &Config, p: &Proof, arrows: &[Arrow], least: &[usize]) -> Check<Vec<usize>> {
    let mut active = Set::new();
    for Arrow(t, s) in arrows {
        let vars = t.free();
        if !vars.is_empty() {
            active.insert(*s);
            active.extend(vars);
        }
    }
    let mut depths = vec![Set::new(); c.slots.len()];
    fn scan(p: &Proof, height: usize, out: &mut [Set<(usize, usize)>]) {
        p.f.visit(&mut |e| {
            if let All(s) | Ex(s) = e.0 {
                out[s].insert((e.free().len(), height));
            }
        });
        for q in &p.premises {
            scan(q, height + usize::from(matches!(p.rule, Rule::Ca(_))), out);
        }
    }
    scan(p, 0, &mut depths);
    let mut caps = least.to_vec();
    for s in active {
        require(
            depths[s].len() == 1,
            &format!("ed: no unique depth and height for {}", c.slots[s].name),
        )?;
        let (d, h) = *depths[s].first().unwrap();
        let base = c
            .slots
            .iter()
            .filter(|q| q.sort == c.slots[s].sort)
            .map(|q| q.floor)
            .max()
            .unwrap_or(0);
        caps[s] = base
            .checked_add(d)
            .and_then(|x| x.checked_add(h))
            .ok_or("depth overflow")?;
    }
    for Arrow(t, s) in arrows {
        require(
            bound(t, c)?.at(&caps)? <= caps[*s],
            "ed: depth weights violate an arrow",
        )?;
    }
    Ok(caps)
}
fn check_mode(c: &Config, p: &Proof, ed: bool) -> Check<Report> {
    require(
        c.arrived >= 1 && c.arrived <= c.m,
        "need an initial numeral and its seed",
    )?;
    require(
        c.slots.iter().all(|s| matches!(s.sort, K | D)),
        "variables must have object sorts",
    )?;
    require(c.k <= 50, "1961 k exceeds 50")?;
    require(
        c.m as u128 <= c.scale().saturating_mul(1_000_000_000_000),
        "stock exceeds 1961 alphabet",
    )?;
    let mut st = Stats::default();
    let mut rows = vec![];
    inspect(p, c, true, &[], &mut st, &mut rows)?;
    require(st.lines <= c.length, "length ceiling")?;
    require(
        (st.pruned as u128) < (c.l0 as u128) + (c.k as u128),
        "G: too many formula occurrences in R",
    )?;
    // Include annotations even for a vacuous instantiation or a Carnap presentation.
    let mut terms = Set::new();
    let mut collect = |a: &Expr| -> Check<()> {
        let mut nodes = vec![];
        a.visit(&mut |e| nodes.push(e.clone()));
        for e in nodes {
            if let Var(s) | All(s) | Ex(s) | Filter(s) = e.0 {
                st.variables.insert(s);
            }
            if let Image(s, z) = e.0 {
                st.variables.extend([s, z]);
            }
            let sort = e.sort(c)?;
            if sort != Prop {
                if sort == K {
                    st.numeric_strokes = st.numeric_strokes.max(e.strokes());
                }
                terms.insert(e);
            }
        }
        Ok(())
    };
    for row in &rows {
        collect(&row.p.f)?;
        for a in &row.arrows {
            collect(&a.0)?;
        }
        if let Rule::Ca(names) = &row.p.rule {
            for t in names {
                collect(t)?;
            }
        }
    }
    st.variables.extend(st.arrows.iter().map(|a| a.1));
    require(
        st.variables.len() <= c.l0,
        "H: distinct variables exceed l0",
    )?;
    require(
        st.numeric_strokes <= c.l0,
        "E: numeric term exceeds stroke budget",
    )?;
    // Every basic arrow survives to the root of R in this finite presentation.
    for Arrow(t, y) in &st.arrows {
        if c.slot(*y)?.sort == K {
            let f0 = matches!(t.0, Succ) && matches!(t.1[0].0,Var(x) if c.f0==Some((x,*y)));
            require(
                f0 || matches!(t.0, Var(_)) || t.free().is_empty(),
                "F: numeric arrow in R",
            )?;
        }
    }
    let mut caps = solve(c, &st.arrows)?;
    if ed {
        caps = depth_caps(c, p, &st.arrows, &caps)?;
    }
    let mut rho = 0;
    let mut j = 1;
    for (i, s) in c.slots.iter().enumerate() {
        if s.sort == D {
            rho = rho.max(caps[i]);
        } else {
            j = j.max(caps[i].checked_add(1).ok_or("numeric cap overflow")?);
        }
    }
    for t in &terms {
        let degree = bound(t, c)?.at(&caps)?;
        if t.sort(c)? == D {
            rho = rho.max(degree);
        } else {
            j = j.max(degree.checked_add(1).ok_or("numeric degree overflow")?);
        }
    }
    require(j <= c.arrived, "numeric cut exceeds arrived segment")?;
    let mut witnesses = BTreeMap::<&Expr, Vec<&Expr>>::new();
    for row in &rows {
        if let Rule::Witness(t) = &row.p.rule {
            let existential = &row.p.f.1[1];
            let (s, _) = quant(existential, false)?;
            // Constructor-only hints cannot invoke truth recursively while
            // computing the proposed value. Numeric ranges are cheap to scan.
            if c.slot(s)?.sort == D {
                let mut constructor = true;
                t.visit(&mut |e| {
                    constructor &= matches!(e.0, Var(_) | Num(_) | Seed(_) | Single | Union | Succ)
                });
                if constructor {
                    witnesses.entry(existential).or_default().push(t);
                }
            }
        }
    }
    let model = Model {
        c,
        caps,
        j,
        rho,
        witnesses,
    };
    let mut env = vec![None; c.slots.len()];
    let inductive_arrows: Vec<_> = rows
        .iter()
        .filter(|r| !r.in_r)
        .flat_map(|r| {
            r.arrows
                .iter()
                .map(move |a| (a, r.induction.contains(&a.1) && a.0 == v(a.1)))
        })
        .collect();
    for row in &rows {
        clauses_b(row, &model, &inductive_arrows)?;
    }
    // Condition I: verify termhood even under a false antecedent, unused
    // disjunct, or a short-circuited quantifier. Identity uses whole tag words.
    for t in &terms {
        if matches!(t.0, Var(_)) {
            continue;
        } // range inclusion was checked when building the cut
        model.assignments(&variables(t), &mut env, &mut |env| {
            model.term(t, env).map(|_| ())
        })?;
    }
    let mut families: Vec<Family> = vec![];
    let mut valuations = 0;
    for (i, row) in rows.iter().enumerate() {
        let mut star = Family::new();
        for &k in &row.inputs {
            star.extend(families[k].iter().cloned());
        }
        // Each current occurrence has the union over its actual ancestors.
        let mut family = star.clone();
        for a in &row.arrows {
            family.extend(extend(&star, a)?);
        }
        families.push(family);
        if let Rule::Ca(names) = &row.p.rule {
            let (s, _) = quant(&row.p.f, true)?;
            let names = names
                .iter()
                .map(|t| model.term(t, &mut env))
                .collect::<Check<Set<_>>>()?;
            require(
                names == model.range(s)?.into_iter().collect(),
                "Ca: incomplete or extraneous instance range",
            )?;
        }
        if matches!(row.p.rule, Rule::Extend) {
            let (a, b) = split(&row.p.f, Imp)?;
            let (s, body) = quant(b, true)?;
            require(
                row.p.f.free().is_empty(),
                "Ext requires a closed presentation",
            )?;
            if model.truth(a, &mut env)? {
                for x in model.range(s)? {
                    if !bind(&mut env, s, x.clone(), |env| model.truth(body, env))? {
                        return match x {
                            Number(i) => Err(format!("Ext: no witness at x={} (alpha_{i})", i - 1)),
                            Object(_) => Err(format!("Ext: no witness at {x:?}")),
                        };
                    }
                }
            }
            return Err("Ext: enlarged range needs a Carnap presentation".into());
        }
        model.assignments(&variables(&row.p.f), &mut env, &mut |env| {
            valuations += 1;
            if model.truth(&row.p.f, env)? {
                Ok(())
            } else {
                Err(format!("line {} false under {env:?}", i + 1))
            }
        })?;
    }
    let closure = families.last().ok_or("empty proof")?;
    let mut strokes = 0;
    for Arrow(t, s) in closure {
        strokes = strokes.max(t.strokes());
        let mut numeric = 0;
        t.visit(&mut |e| {
            if matches!(e.0, Succ) {
                numeric = numeric.max(e.strokes());
            }
        });
        require(numeric <= c.l0, "E: composed numeric term")?;
        model.assignments(&variables(t), &mut env, &mut |env| {
            let value = model.term(t, env)?;
            require(
                model.admits(*s, &value),
                "II: product outside destination range",
            )
        })?;
    }
    Ok(Report {
        model: model.size(),
        m: c.m,
        j: model.j,
        rho: model.rho,
        caps: model.caps,
        lines: st.lines,
        pruned: st.pruned,
        arrows: st.arrows.len(),
        products: closure.len(),
        strokes,
        ticks: st.ticks,
        valuations,
    })
}

pub fn config(m: usize, j: usize, slots: &[(&'static str, Sort, usize)]) -> Config {
    Config {
        m,
        arrived: j,
        slots: slots
            .iter()
            .map(|&(name, sort, floor)| Decl { name, sort, floor })
            .collect(),
        length: 48,
        l0: 48,
        k: 1,
        f0: None,
    }
}
fn projections() -> Check<(Config, Proof)> {
    let c = config(
        3,
        1,
        &[
            ("a", D, 0),
            ("b", D, 0),
            ("c", D, 0),
            ("d", D, 0),
            ("q", D, 0),
        ],
    );
    let (a, b, c1, d) = (v(0), v(1), v(2), v(3));
    let same = bin(Eq, &single(&a), &single(&b));
    let own = bin(In, &a, &single(&a));
    let other = bin(In, &a, &single(&b));
    let rewrite = leaf(
        Rule::EqualitySubst(4, bin(In, &a, &v(4))),
        bin(Imp, &same, &bin(Imp, &own, &other)),
    );
    let cancel = line(
        Rule::Logic,
        bin(Imp, &same, &bin(Eq, &a, &b)),
        vec![
            leaf(Rule::UnitMember, own),
            rewrite,
            leaf(Rule::SingleElim, bin(Imp, &other, &bin(Eq, &a, &b))),
        ],
    );
    let proj = ordered_projection(Co, &a, &b, &c1, &d)?;
    let mut proof = conjunct(
        general(general(cancel, 1), 0),
        general(general(general(general(proj, 3), 2), 1), 0),
    );
    let term = ordered(&a, &b);
    let sa = single(&a);
    let body = bin(And, &bin(Eq, &v(4), &term), &bin(In, &sa, &v(4)));
    let mem = leaf(Rule::UnitMember, bin(In, &sa, &term));
    let exists = exists_from(conjunct(refl(&term), mem), 4, &term, &body)?;
    proof = conjunct(proof, general(general(exists, 1), 0));
    let x = seed(2);
    let y = seed(3);
    proof = conjunct(
        proof,
        conjunct(
            leaf(Rule::Ground, bin(Co, &x, &y)),
            leaf(Rule::Ground, negate(&bin(Eq, &x, &y))),
        ),
    );
    Ok((c, proof))
}

fn list_block(xs: &[Expr]) -> Proof {
    if let [x] = xs {
        return leaf(Rule::SingletonList, listed(&single(x), xs));
    }
    let k = xs.len() / 2;
    let a = list_block(&xs[..k]);
    let b = list_block(&xs[k..]);
    line(
        Rule::JoinLists,
        listed(&bin(Union, &a.f.1[0], &b.f.1[0]), xs),
        vec![a, b],
    )
}
fn lists(n: usize) -> Check<(Config, Proof)> {
    let mut c = config(n, n, &[]);
    let names = ["a", "b", "c", "d"];
    for (i, &name) in names[..n].iter().enumerate() {
        c.slots.push(Decl {
            name,
            sort: K,
            floor: if i + 1 == n { 0 } else { n - 1 },
        });
    }
    c.slots.push(Decl {
        name: "q",
        sort: K,
        floor: 0,
    });
    c.slots.push(Decl {
        name: "i",
        sort: K,
        floor: n - 2,
    });
    c.f0 = Some((n + 1, n));
    // First prove the listing for arbitrary (possibly coincident) entries.
    // Specialize the final parameter by one numeric step and close the theorem.
    let block = list_block(&(0..n).map(v).collect::<Vec<_>>());
    let s = n - 1;
    let q = v(n);
    let t = un(Succ, &v(n + 1));
    let alias = block.f.subst(s, &q)?;
    let renamed = line(Rule::AllElim(q), alias.clone(), vec![general(block, s)]);
    let instance = line(
        Rule::AllElim(t.clone()),
        alias.subst(n, &t)?,
        vec![general(renamed, n)],
    );
    let mut result = general(instance, n + 1);
    for i in (0..s).rev() {
        result = general(result, i);
    }
    Ok((c, result))
}

// Membership in a displayed binary union or singleton, with both directions.
fn membership_law(z: &Expr, set: &Expr) -> Check<Proof> {
    let (rule, rhs) = match (set.0, set.1.as_slice()) {
        (Union, [a, b]) => (Rule::UnionMember, bin(Or, &bin(In, z, a), &bin(In, z, b))),
        (Single, [a]) => (Rule::SingleMember, bin(Eq, z, a)),
        _ => return Err("expected a displayed singleton or union".into()),
    };
    Ok(leaf(rule, iff(&bin(In, z, set), &rhs)))
}

// Follow union introductions from a displayed singleton leaf to the root.
fn member_at(x: &Expr, set: &Expr) -> Check<Proof> {
    fn path(x: &Expr, set: &Expr) -> Check<Option<Proof>> {
        match (set.0, set.1.as_slice()) {
            (Single, [a]) if a == x => Ok(Some(leaf(Rule::UnitMember, bin(In, x, set)))),
            (Union, children) => {
                for child in children {
                    if let Some(p) = path(x, child)? {
                        return Ok(Some(line(
                            Rule::Logic,
                            bin(In, x, set),
                            vec![p, membership_law(x, set)?],
                        )));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }
    path(x, set)?.ok_or("element has no displayed singleton".into())
}

// Lift the supplied implications z=t -> C, one per singleton in leaf order,
// to z in set -> C. Every disjunction elimination is a propositional line.
fn member_cases(
    z: &Expr,
    set: &Expr,
    claim: &Expr,
    cases: &mut impl Iterator<Item = Proof>,
) -> Check<Proof> {
    let law = membership_law(z, set)?;
    let mut premises = vec![law];
    if set.0 == Single {
        let case = cases.next().ok_or("missing singleton case")?;
        shape(case.f == bin(Imp, &bin(Eq, z, &set.1[0]), claim))?;
        premises.push(case);
    } else {
        for child in &set.1 {
            premises.push(member_cases(z, child, claim, cases)?);
        }
    }
    Ok(line(
        Rule::Logic,
        bin(Imp, &bin(In, z, set), claim),
        premises,
    ))
}

// From B(t) obtain z=t -> B(z), by the existing equality schema.
fn transfer(z: Slot, t: &Expr, body: &Expr, instance: Proof) -> Check<Proof> {
    let at_t = body.subst(z, t)?;
    shape(instance.f == at_t)?;
    let rewrite = leaf(
        Rule::EqualitySubst(z, body.clone()),
        bin(Imp, &bin(Eq, t, &v(z)), &bin(Imp, &at_t, body)),
    );
    Ok(line(
        Rule::Logic,
        bin(Imp, &bin(Eq, &v(z), t), body),
        vec![instance, rewrite],
    ))
}

// Ground equalities unfold numeral names. Cancellation and exclusion of
// zero are the small Peano axioms. No numeral disequality is a ground leaf.
fn distinct_numerals(r: usize, s: usize) -> Check<Proof> {
    let (high, low) = (r.max(s), r.min(s));
    require(
        high > low && low >= 1,
        "distinct positive numeral indices required",
    )?;
    let high_step = un(Succ, &num(high - 1));
    let mut premises = vec![leaf(Rule::Ground, bin(Eq, &num(high), &high_step))];
    let peano = if low == 1 {
        negate(&bin(Eq, &high_step, &num(1)))
    } else {
        let low_step = un(Succ, &num(low - 1));
        premises.push(leaf(Rule::Ground, bin(Eq, &num(low), &low_step)));
        premises.push(distinct_numerals(high - 1, low - 1)?);
        bin(
            Imp,
            &bin(Eq, &high_step, &low_step),
            &bin(Eq, &num(high - 1), &num(low - 1)),
        )
    };
    premises.push(leaf(Rule::SmallPeano, peano));
    Ok(line(
        Rule::Logic,
        negate(&bin(Eq, &num(high), &num(low))),
        premises,
    ))
}

const Z: Slot = 4;
const I: Slot = 5;
const V: Slot = 6;
const W: Slot = 7;
const G: Slot = 8;

fn index_matrix(index: &Expr, z: &Expr, segment: &Expr, g: &Expr) -> Expr {
    bin(
        And,
        &bin(In, index, segment),
        &bin(In, &ordered(index, z), g),
    )
}
fn value_matrix(index: &Expr, g: &Expr) -> Expr {
    let unique = bin(
        Imp,
        &bin(In, &ordered(index, &v(W)), g),
        &bin(Eq, &v(W), &v(V)),
    );
    bin(
        And,
        &bin(In, &ordered(index, &v(V)), g),
        &un(All(W), &unique),
    )
}
fn listing_matrix(union: &Expr, segment: &Expr, g: &Expr) -> Expr {
    let indices = un(Ex(I), &index_matrix(&v(I), &v(Z), segment, g));
    let total = bin(
        Imp,
        &bin(In, &v(I), segment),
        &un(Ex(V), &value_matrix(&v(I), g)),
    );
    bin(
        And,
        &un(All(Z), &iff(&bin(In, &v(Z), union), &indices)),
        &un(All(I), &total),
    )
}

fn graph_range(entries: &[Expr], union: &Expr, segment: &Expr, g: &Expr) -> Check<Proof> {
    let z = v(Z);
    let member = bin(In, &z, union);
    let matrix = index_matrix(&v(I), &z, segment, g);
    let existential = un(Ex(I), &matrix);
    let mut forward_cases = vec![];
    let mut reverse_cases = vec![];
    for (position, t) in entries.iter().enumerate() {
        let index = num(position + 1);
        let code = ordered(&index, t);
        let at_t = exists_from(
            conjunct(member_at(&index, segment)?, member_at(&code, g)?),
            I,
            &index,
            &matrix.subst(Z, t)?,
        )?;
        forward_cases.push(transfer(Z, t, &existential, at_t)?);

        let projection = ordered_projection(Eq, &v(I), &z, &index, t)?;
        let equal_codes = projection.f.1[0].clone();
        let substitution = transfer(Z, t, &member, member_at(t, union)?)?;
        reverse_cases.push(line(
            Rule::Logic,
            bin(Imp, &equal_codes, &member),
            vec![projection, substitution],
        ));
    }
    let forward = member_cases(&z, union, &existential, &mut forward_cases.into_iter())?;
    let in_graph = member_cases(
        &ordered(&v(I), &z),
        g,
        &member,
        &mut reverse_cases.into_iter(),
    )?;
    let conditional = line(Rule::Logic, bin(Imp, &matrix, &member), vec![in_graph]);
    let reverse = line(
        Rule::ExistsLeft,
        bin(Imp, &existential, &member),
        vec![conditional],
    );
    Ok(general(conjunct(forward, reverse), Z))
}

fn graph_function(entries: &[Expr], segment: &Expr, g: &Expr) -> Check<Proof> {
    let names: Vec<_> = (1..=entries.len()).map(num).collect();
    let mut rows = vec![];
    for (r, (index, t)) in names.iter().zip(entries).enumerate() {
        let mut cases = vec![];
        let value_eq = bin(Eq, &v(W), t);
        for (s, (other, u)) in names.iter().zip(entries).enumerate() {
            let projection = ordered_projection(Eq, index, &v(W), other, u)?;
            let equal_codes = projection.f.1[0].clone();
            let mut premises = vec![projection];
            if r != s {
                premises.push(distinct_numerals(r + 1, s + 1)?);
            }
            cases.push(line(
                Rule::Logic,
                bin(Imp, &equal_codes, &value_eq),
                premises,
            ));
        }
        let unique = general(
            member_cases(&ordered(index, &v(W)), g, &value_eq, &mut cases.into_iter())?,
            W,
        );
        let at_t = conjunct(member_at(&ordered(index, t), g)?, unique);
        let exists = exists_from(at_t, V, t, &value_matrix(index, g))?;
        rows.push(line(
            Rule::Logic,
            bin(Imp, &bin(In, index, segment), &exists.f),
            vec![exists],
        ));
    }
    let total = bin(
        Imp,
        &bin(In, &v(I), segment),
        &un(Ex(V), &value_matrix(&v(I), g)),
    );
    Ok(line(Rule::Ca(names), un(All(I), &total), rows))
}

fn pure_union_listing() -> Check<(Config, Proof)> {
    let mut c = config(
        4,
        4,
        &[
            ("a1", K, 3),
            ("a2", K, 3),
            ("b1", K, 3),
            ("b2", K, 3),
            ("z", K, 3),
            ("i", K, 0),
            ("v", K, 0),
            ("w", K, 3),
            ("g", D, 0),
        ],
    );
    c.length = 1024;
    c.l0 = 1024;
    let entries: Vec<_> = (0..4).map(v).collect();
    let union = bin(
        Union,
        &pair(&entries[0], &entries[1]),
        &pair(&entries[2], &entries[3]),
    );
    let segment = sum((1..=4).map(|i| single(&num(i))));
    let graph = graph(&entries);
    let range = graph_range(&entries, &union, &segment, &graph)?;
    let function = graph_function(&entries, &segment, &graph)?;
    let mut proof = exists_from(
        conjunct(range, function),
        G,
        &graph,
        &listing_matrix(&union, &segment, &v(G)),
    )?;
    for s in (0..4).rev() {
        proof = general(proof, s);
    }
    Ok((c, proof))
}

fn power() -> Check<(Config, Proof)> {
    let c = config(2, 2, &[("u", D, 0), ("z", D, 1), ("y", D, 0), ("n", K, 1)]);
    let x = bin(Union, &seed(1), &seed(2));
    let (u, z, y) = (v(0), v(1), v(2));
    let hf = un(Hf, &x);
    let matrix = bin(And, &bin(Subset, &u, &x), &un(Nonempty, &u));
    let filter = bin(Filter(0), &hf, &matrix);
    let law = leaf(
        Rule::PowerBound,
        bin(Imp, &bin(Subset, &z, &x), &bin(In, &z, &hf)),
    );
    let separation = leaf(Rule::Separate(filter.clone()), sep_law(&filter, &z)?);
    let target = iff(&bin(In, &z, &filter), &matrix.subst(0, &z)?);
    let sets = general(line(Rule::Logic, target, vec![law, separation]), 1);
    let numbers = general(leaf(Rule::FilterSort, negate(&bin(In, &v(3), &filter))), 3);
    let spec = conjunct(sets, numbers);
    let body = bin(
        And,
        &bin(Eq, &y, &filter),
        &bin(
            And,
            &un(All(1), &iff(&bin(In, &z, &y), &matrix.subst(0, &z)?)),
            &un(All(3), &negate(&bin(In, &v(3), &y))),
        ),
    );
    let proof = exists_from(conjunct(refl(&filter), spec), 2, &filter, &body)?;
    Ok((c, proof))
}

fn replacement() -> Check<(Config, Proof)> {
    let c = config(2, 2, &[("i", K, 1), ("y", D, 0), ("z", D, 0)]);
    let x = bin(Union, &seed(1), &seed(2));
    let image = bin(Image(0, 2), &x, &single(&v(0)));
    let law = leaf(Rule::MapInto, image_law(&image)?);
    let body = bin(
        And,
        &bin(Eq, &v(1), &image),
        &un(
            All(0),
            &bin(Imp, &bin(In, &v(0), &x), &bin(In, &single(&v(0)), &v(1))),
        ),
    );
    Ok((
        c,
        exists_from(conjunct(refl(&image), law), 1, &image, &body)?,
    ))
}
fn graded() -> Check<(Config, Proof)> {
    let mut c = config(
        3,
        3,
        &[
            ("alpha", K, 1),
            ("beta", K, 0),
            ("a", D, 0),
            ("b", D, 0),
            ("delta", K, 1),
        ],
    );
    c.f0 = Some((0, 1));
    let x = v(0);
    let y = v(1);
    let t = un(Succ, &x);
    let stock = node(Stock, &[]);
    let successor = general(
        exists_from(
            conjunct(refl(&t), leaf(Rule::Cover, bin(In, &t, &stock))),
            1,
            &t,
            &bin(And, &bin(Eq, &y, &t), &bin(In, &y, &stock)),
        )?,
        0,
    );
    let names = vec![num(1), num(2), num(3)];
    let premises = names
        .iter()
        .map(|n| leaf(Rule::Ground, bin(In, n, &stock)))
        .collect();
    let cover = line(Rule::Ca(names), un(All(1), &bin(In, &y, &stock)), premises);
    let i_set = v(5);
    c.slots.push(Decl {
        name: "I_witness",
        sort: D,
        floor: 0,
    });
    let coverage_body = bin(
        And,
        &bin(Eq, &i_set, &stock),
        &un(All(1), &bin(In, &y, &i_set)),
    );
    let cover = exists_from(conjunct(refl(&stock), cover), 5, &stock, &coverage_body)?;
    let nozero = general(leaf(Rule::SmallPeano, negate(&bin(Eq, &t, &num(1)))), 0);
    let injective = general(
        general(
            leaf(
                Rule::SmallPeano,
                bin(Imp, &bin(Eq, &t, &un(Succ, &v(4))), &bin(Eq, &x, &v(4))),
            ),
            4,
        ),
        0,
    );
    let a = v(2);
    let b = v(3);
    let bracket = single(&a);
    let units = general(
        exists_from(
            conjunct(
                refl(&bracket),
                leaf(Rule::UnitMember, bin(In, &a, &bracket)),
            ),
            3,
            &bracket,
            &bin(And, &bin(Eq, &b, &bracket), &bin(In, &a, &b)),
        )?,
        2,
    );
    Ok((
        c,
        conjunct(
            conjunct(cover, successor),
            conjunct(conjunct(nozero, injective), units),
        ),
    ))
}

fn output(name: &str, c: &Config, p: &Proof, trace: bool) -> Check<()> {
    let r = check(c, p)?;
    let caps = c
        .slots
        .iter()
        .zip(&r.caps)
        .map(|(s, h)| format!("{}={h}", s.name))
        .collect::<Vec<_>>()
        .join(" ");
    println!("{name}: lines={} R={} arrows={} |F~|={} max-p={} collation={} assignments={} (m,j,rho)=({},{},{}) |K+D|={} h=[{caps}]",
        r.lines,r.pruned,r.arrows,r.products,r.strokes,r.ticks,r.valuations,r.m,r.j,r.rho,r.model);
    if trace {
        fn print_tree(p: &Proof, n: &mut usize) -> usize {
            let deps = p
                .premises
                .iter()
                .map(|q| print_tree(q, n))
                .collect::<Vec<_>>();
            *n += 1;
            println!("  {} {:?} {:?} |- {}", n, p.rule, deps, display(&p.f));
            *n
        }
        print_tree(p, &mut 0);
    }
    Ok(())
}
fn display(e: &Expr) -> String {
    if e.1.is_empty() {
        format!("{:?}", e.0)
    } else {
        format!(
            "{:?}({})",
            e.0,
            e.1.iter().map(display).collect::<Vec<_>>().join(",")
        )
    }
}
pub fn examples(trace: bool) -> Check<()> {
    for (name, (c, p)) in [
        ("singleton and pair projections", projections()?),
        ("listed union 2", lists(2)?),
        ("listed union 3", lists(3)?),
        ("listed union 4", lists(4)?),
        ("pure union listing 4", pure_union_listing()?),
        ("bounded power and separation", power()?),
        ("witnessed replacement", replacement()?),
        ("graded infinity", graded()?),
    ] {
        output(name, &c, &p, trace)?;
    }
    Ok(())
}

fn reject(name: &str, c: &Config, p: &Proof, why: &str) -> Check<()> {
    match check(c, p) {
        Err(msg) if msg.contains(why) => {
            println!("{name}: {msg}");
            Ok(())
        }
        Err(msg) => Err(format!("{name}: expected {why}, got {msg}")),
        Ok(_) => Err(format!("{name}: invalid proof accepted")),
    }
}
fn specialize(p: Proof, t: &Expr) -> Check<Proof> {
    let (x, b) = quant(&p.f, true)?;
    let ax = leaf(
        Rule::Instantiate(t.clone()),
        bin(Imp, &p.f, &b.subst(x, t)?),
    );
    Ok(mp(p, ax))
}
fn splice() -> Check<()> {
    let mut c = config(4, 4, &[("x", K, 0), ("y", K, 0)]);
    c.f0 = Some((1, 0));
    let stock = node(Stock, &[]);
    let a = general(leaf(Rule::Cover, bin(In, &v(0), &stock)), 0);
    let t = un(Succ, &v(1));
    let b = general(specialize(a, &t)?, 1);
    check(&c, &b)?;
    let independent = general(leaf(Rule::Cover, bin(In, &t, &stock)), 1);
    check(&c, &general(specialize(independent, &v(0))?, 0))?;
    reject(
        "identified successor splice",
        &c,
        &general(specialize(b, &v(0))?, 0),
        "positive C-cycle",
    )
}
fn induction_example(bad: bool) -> Check<(Config, Proof)> {
    let mut c = config(1, 1, &[("x", D, 0), ("k", D, 0), ("y", D, 0), ("i", K, 0)]);
    let b = bin(Eq, &v(0), &v(0));
    let mut premises: Vec<_> = (0..=c.m).map(|i| refl(&seed(i))).collect();
    let bracket = single(&v(0));
    let step = bin(Imp, &b, &bin(Eq, &bracket, &bracket));
    let (s, t) = if bad {
        (3, num(1))
    } else {
        (2, bracket.clone())
    };
    let ax = general(refl(&v(s)), s);
    let inst = specialize(ax, &t)?;
    premises.push(line(Rule::Logic, step, vec![inst]));
    let join = bin(Union, &v(0), &v(1));
    premises.push(leaf(
        Rule::Logic,
        bin(
            Imp,
            &bin(And, &b, &bin(Eq, &v(1), &v(1))),
            &bin(Eq, &join, &join),
        ),
    ));
    c.length = 16;
    Ok((c, line(Rule::Induction(0, 1), un(All(0), &b), premises)))
}
pub fn equal_depth() -> Check<()> {
    for (name, (c, p)) in [
        ("projections", projections()?),
        ("list 2", lists(2)?),
        ("power", power()?),
        ("replacement", replacement()?),
        ("infinity", graded()?),
    ] {
        match check_mode(&c, &p, true) {
            Ok(r) => println!(
                "{name}: depth assignment accepted {:?}, |K+D|={}",
                r.caps, r.model
            ),
            Err(msg) if msg.starts_with("ed:") => println!("{name}: {msg}"),
            Err(msg) => return Err(msg),
        }
    }
    // Here the canonical free-variable depths themselves certify the strict edge.
    let mut c = config(2, 2, &[("x", K, 0), ("y", K, 0)]);
    c.f0 = Some((0, 1));
    let t = un(Succ, &v(0));
    let body = bin(Eq, &v(1), &t);
    let p = general(exists_from(refl(&t), 1, &t, &body)?, 0);
    let r = check_mode(&c, &p, true)?;
    println!(
        "graded successor: depth assignment accepted {:?}, |K+D|={}",
        r.caps, r.model
    );
    Ok(())
}
fn ground_escape() -> Check<()> {
    let c = config(2, 2, &[("alpha", K, 0)]);
    let narrow = line(
        Rule::Ca(vec![num(1)]),
        un(All(0), &bin(Eq, &v(0), &num(1))),
        vec![refl(&num(1))],
    );
    // The second numeral can even occur elsewhere in this very model.
    let baseline = check(&c, &conjunct(narrow.clone(), refl(&num(2))))?;
    require(
        baseline.j == 2 && baseline.caps == [0],
        "groundEscape baseline",
    )?;
    require(
        solve(&c, &[Arrow(num(2), 0)])? == [1],
        "groundEscape closed-term floor",
    )?;
    reject(
        "groundEscape",
        &c,
        &specialize(narrow, &num(2))?,
        "Ca: incomplete or extraneous instance range",
    )
}
// `Logic` with a premise `P` and a loop `P -> P` (also nested as the antecedent
// and as the consequent of a further implication) must return a verdict. `entails`
// removes an implication from the context when it fires, so every recursive call
// has a smaller goal or fewer connectives on the left, and a fired implication is
// never retried in another order.
fn logic_termination(c: &Config) -> Check<()> {
    let p = bin(Eq, &seed(1), &seed(1));
    let q = bin(Eq, &seed(0), &seed(1));
    let fact = || leaf(Rule::Ground, p.clone());
    let pp = bin(Imp, &p, &p);
    let looped = || leaf(Rule::Logic, pp.clone());
    check(c, &line(Rule::Logic, p.clone(), vec![fact(), looped()]))?;
    reject(
        "Logic P, P->P |- Q",
        c,
        &line(Rule::Logic, q.clone(), vec![fact(), looped()]),
        "propositional/equality inference",
    )?;
    let nested = bin(Imp, &pp, &pp);
    let both = || leaf(Rule::Logic, nested.clone());
    reject(
        "Logic P, P->P, (P->P)->(P->P) |- Q",
        c,
        &line(Rule::Logic, q.clone(), vec![fact(), looped(), both()]),
        "propositional/equality inference",
    )?;
    // Forty copies of the loop: order-backtracking would need 40! calls.
    let many = (0..40).map(|_| pp.clone()).chain([p.clone()]).collect::<Vec<_>>();
    require(!entails(many.clone(), &q), "Logic loop accepted")?;
    require(entails(many, &p), "Logic loop lost its premise")
}
pub fn teeth() -> Check<()> {
    ground_escape()?;
    splice()?;
    let c = config(3, 1, &[]);
    let a = bin(Union, &seed(2), &seed(3));
    let lossy = |b: &Expr| bin(Union, &single(&a), &single(&bin(Union, &a, b)));
    check(
        &c,
        &leaf(Rule::Ground, bin(Eq, &lossy(&seed(2)), &lossy(&seed(3)))),
    )?;
    reject(
        "unarrived seed",
        &c,
        &leaf(Rule::SeedName(2), bin(Eq, &seed(2), &single(&num(2)))),
        "unarrived",
    )?;
    let name = leaf(Rule::SeedName(1), bin(Eq, &seed(1), &single(&num(1))));
    let named = line(
        Rule::NamedElim(1),
        bin(Eq, &seed(1), &seed(1)),
        vec![general(refl(&v(0)), 0), name],
    );
    let report = check(&config(3, 1, &[("x", D, 0)]), &named)?;
    require(
        report.arrows == 2 && report.products == 2,
        "seed synonym arrow missing",
    )?;

    let c = config(4, 4, &[("b", K, 1), ("c", K, 2), ("y", K, 2)]);
    let small = un(All(0), &un(Ex(2), &bin(Eq, &v(2), &un(Succ, &v(0)))));
    let large = un(All(1), &un(Ex(2), &bin(Eq, &v(2), &un(Succ, &v(1)))));
    check(&c, &leaf(Rule::Restrict, bin(Imp, &large, &small)))?;
    reject(
        "unrestricted Ext",
        &c,
        &leaf(Rule::Extend, bin(Imp, &small, &large)),
        "no witness at x=2 (alpha_3)",
    )?;

    let mut c = config(49, 1, &[("i", K, 0)]);
    c.l0 = 2;
    c.k = 1;
    let f = |i| bin(Eq, &seed(i), &seed(i));
    let ca = |i| {
        line(
            Rule::Ca(vec![num(1)]),
            un(All(0), &f(i)),
            vec![leaf(Rule::Ground, f(i))],
        )
    };
    check(&c, &ca(48))?;
    reject("middle seed in finite inductive axiom", &c, &ca(49), "C:")?;
    require(
        !c.middle_seed(4_000_000_000_001) && c.middle_seed(4_000_000_000_000),
        "C endpoint",
    )?;
    let (c, p) = induction_example(false)?;
    check(&c, &p)?;
    let (c, p) = induction_example(true)?;
    reject("induction premise arrow", &c, &p, "B:")?;

    let c = config(2, 2, &[("i", K, 1)]);
    reject(
        "missing Carnap premise",
        &c,
        &line(
            Rule::Ca(vec![num(1)]),
            un(All(0), &bin(Eq, &v(0), &v(0))),
            vec![refl(&num(1))],
        ),
        "Ca:",
    )?;
    let mut c = config(3, 3, &[("x", K, 0), ("y", K, 0)]);
    c.l0 = 1;
    c.k = 1;
    let t = un(Succ, &un(Succ, &num(1)));
    reject("stroke ceiling", &c, &refl(&t), "E:")?;
    let generic = general(refl(&v(1)), 1);
    c.l0 = 12;
    reject(
        "undesignated successor",
        &c,
        &specialize(generic.clone(), &un(Succ, &v(0)))?,
        "F:",
    )?;
    c.l0 = 1;
    reject("pruned proof length", &c, &generic, "G:")?;
    c.k = 5;
    reject("distinct variable ceiling", &c, &general(generic, 0), "H:")?;
    c.l0 = 12;
    let left = general(refl(&v(0)), 0);
    let wrong = general(refl(&v(1)), 1);
    let imp = leaf(Rule::Logic, bin(Imp, &wrong.f, &wrong.f));
    reject("MP slots", &c, &mp(left, imp), "collation head/slot")?;
    let mut c = config(2, 2, &[("z", D, 0)]);
    c.length = 1;
    reject(
        "sense (a) length",
        &c,
        &general(refl(&v(0)), 0),
        "length ceiling",
    )?;
    let p = leaf(Rule::Ground, bin(Eq, &seed(0), &seed(1)));
    reject("false ground axiom", &c, &p, "false under")?;
    logic_termination(&config(2, 2, &[]))?;

    let mut closure = Family::new();
    for i in 1..=5 {
        let (x, y) = if i == 1 { (1, 0) } else { (0, 1) };
        closure = extend(&closure, &Arrow(un(Succ, &v(x)), y))?;
        let n = closure.iter().map(|a| a.0.strokes()).max().unwrap();
        require(n == (1 << i) - 1, "Condition II unary maximum")?;
        println!("Q6d chain {i}: |F~|={} max-p={n}", closure.len());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn positive_and_boundary_certificates() -> Check<()> {
        examples(false)?;
        let (c, p) = lists(4)?;
        let r = check(&c, &p)?;
        assert_eq!((r.lines, r.arrows, r.products, r.strokes), (15, 2, 3, 1));
        assert_eq!(r.caps, vec![3, 3, 3, 3, 3, 2]);
        let (c, p) = power()?;
        let r = check(&c, &p)?;
        let cut = Model {
            c: &c,
            caps: r.caps,
            j: r.j,
            rho: r.rho,
            witnesses: BTreeMap::new(),
        };
        let (_, body) = quant(&p.f, false)?;
        let witness = &body.1[0].1[1];
        let selected = cut
            .term(witness, &mut vec![None; c.slots.len()])?
            .members(cut.j);
        assert_eq!(selected.len(), 6);
        // A malformed graph is a false listing relation, even in a matrix
        // whose other branch already establishes the proposition.
        let malformed = node(Listed, &[seed(1), seed(1), num(1)]);
        assert!(!cut.truth(&malformed, &mut vec![None; c.slots.len()])?);
        assert_eq!(
            selected
                .iter()
                .map(|x| x.members(cut.j))
                .collect::<Set<_>>()
                .len(),
            3
        );
        teeth()?;
        equal_depth()
    }
}

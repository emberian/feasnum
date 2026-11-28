//! Many-series partial terms with distinct slots for quantified occurrences.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub type Sort = usize;
pub const K: Sort = 0;
pub const N: Sort = 1;

#[derive(Clone, Debug)]
pub struct Poset {
    less: Vec<Vec<bool>>,
}

impl Poset {
    /// Take the strict transitive closure of a list of cover relations.
    pub fn new(size: usize, edges: &[(Sort, Sort)]) -> Result<Self, String> {
        if size <= N {
            return Err("the signature requires K and N".into());
        }
        let mut less = vec![vec![false; size]; size];
        for &(a, b) in edges {
            if a >= size || b >= size {
                return Err("undeclared series in order".into());
            }
            less[a][b] = true;
        }
        for mid in 0..size {
            for a in 0..size {
                if less[a][mid] {
                    for b in 0..size {
                        less[a][b] |= less[mid][b];
                    }
                }
            }
        }
        if (0..size).any(|i| less[i][i]) || !less[K][N] {
            return Err("series order must be acyclic with K < N".into());
        }
        Ok(Self { less })
    }

    pub fn chain(size: usize) -> Self {
        Self::new(size, &(1..size).map(|s| (s - 1, s)).collect::<Vec<_>>())
            .expect("a series chain requires at least K < N")
    }

    pub fn lt(&self, a: Sort, b: Sort) -> bool {
        self.less
            .get(a)
            .and_then(|row| row.get(b))
            .copied()
            .unwrap_or(false)
    }

    fn declared(&self, sort: Sort) -> Result<(), String> {
        if sort < self.less.len() {
            Ok(())
        } else {
            Err(format!("unknown series {sort}"))
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Slot(pub usize, pub Sort);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
/// `Model::truth` decides `forall x E(t)` and `exists x E(t)` at one endpoint of the range. Every
/// constructor added here must be monotone with a downward-closed domain, and must be added to
/// `Term::constructor_probes`, which `mspt_check --teeth` compares against enumeration.
pub enum Term {
    Var(Slot),
    Zero(Sort),
    Succ(Sort, Box<Term>),
    Add(Sort, Box<Term>, Box<Term>),
    Mul(Sort, Box<Term>, Box<Term>),
    Exp(Sort, Sort, Box<Term>),
    Iota(Sort, Sort, Box<Term>),
}

impl Term {
    /// One probe term per constructor (and two nestings), in the variables `x`, `y` of sort `s`
    /// with `dst` a longer series. The match is exhaustive, so a new constructor does not compile
    /// until it is given a probe here.
    pub fn constructor_probes(x: Slot, y: Slot, dst: Sort) -> Vec<Term> {
        let s = x.1;
        let v = |z: Slot| Box::new(Term::Var(z));
        let mut probes = Vec::new();
        for shape in [
            Term::Var(x),
            Term::Zero(s),
            Term::Succ(s, v(x)),
            Term::Add(s, v(x), v(y)),
            Term::Mul(s, v(x), v(y)),
            Term::Exp(s, dst, v(x)),
            Term::Iota(s, dst, v(x)),
        ] {
            probes.push(match shape {
                Term::Var(_) => Term::Var(x),
                Term::Zero(_) => Term::Add(s, Box::new(Term::Zero(s)), v(x)),
                Term::Succ(..) => Term::Succ(s, v(x)),
                Term::Add(..) => Term::Add(s, v(x), v(y)),
                Term::Mul(..) => Term::Mul(s, v(x), v(y)),
                Term::Exp(..) => Term::Exp(s, dst, v(x)),
                Term::Iota(..) => Term::Iota(s, dst, v(x)),
            });
        }
        probes.push(Term::Succ(s, Box::new(Term::Mul(s, v(x), Box::new(Term::Succ(s, v(y)))))));
        probes.push(Term::Exp(dst, dst, Box::new(Term::Iota(s, dst, Box::new(Term::Add(s, v(x), v(y)))))));
        probes
    }

    pub fn num(s: Sort, n: usize) -> Term {
        (0..n).fold(Term::Zero(s), |t, _| Term::Succ(s, Box::new(t)))
    }

    fn expect_sort(&self, s: Sort, p: &Poset) -> Result<(), String> {
        let actual = self.sort(p)?;
        if actual == s {
            Ok(())
        } else {
            Err(format!(
                "sort mismatch: expected series {s}, found {actual}"
            ))
        }
    }

    pub fn sort(&self, p: &Poset) -> Result<Sort, String> {
        use Term::*;
        let s = match self {
            Var(x) => x.1,
            Zero(s) => *s,
            Succ(s, t) => {
                t.expect_sort(*s, p)?;
                *s
            }
            Add(s, a, b) | Mul(s, a, b) => {
                a.expect_sort(*s, p)?;
                b.expect_sort(*s, p)?;
                *s
            }
            Exp(src, dst, t) => {
                t.expect_sort(*src, p)?;
                if *dst == K || (src != dst && (*src != K || !p.lt(*src, *dst))) {
                    return Err(format!("no exponentiation from series {src} to {dst}"));
                }
                *dst
            }
            Iota(src, dst, t) => {
                t.expect_sort(*src, p)?;
                if !p.lt(*src, *dst) {
                    return Err(format!(
                        "iota requires strictly increasing series ({src}, {dst})"
                    ));
                }
                *dst
            }
        };
        p.declared(s)?;
        Ok(s)
    }

    pub fn children(&self) -> Vec<&Term> {
        match self {
            Self::Var(_) | Self::Zero(_) => vec![],
            Self::Succ(_, t) | Self::Exp(_, _, t) | Self::Iota(_, _, t) => vec![t],
            Self::Add(_, a, b) | Self::Mul(_, a, b) => vec![a, b],
        }
    }

    pub fn slots(&self) -> BTreeSet<Slot> {
        if let Self::Var(x) = self {
            return BTreeSet::from([*x]);
        }
        self.children().into_iter().flat_map(Term::slots).collect()
    }

    pub fn subst(&self, x: Slot, t: &Term) -> Term {
        use Term::*;
        let sub = |u: &Term| Box::new(u.subst(x, t));
        match self {
            Var(y) if x == *y => t.clone(),
            Var(_) | Zero(_) => self.clone(),
            Succ(s, u) => Succ(*s, sub(u)),
            Add(s, a, b) => Add(*s, sub(a), sub(b)),
            Mul(s, a, b) => Mul(*s, sub(a), sub(b)),
            Exp(a, b, u) => Exp(*a, *b, sub(u)),
            Iota(a, b, u) => Iota(*a, *b, sub(u)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Formula {
    Bot,
    E(Sort, Term),
    Eq(Sort, Term, Term),
    Le(Sort, Term, Term),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Imp(Box<Formula>, Box<Formula>),
    All(Slot, Box<Formula>),
    Ex(Slot, Box<Formula>),
}

impl Formula {
    pub fn check(&self, p: &Poset) -> Result<(), String> {
        use Formula::*;
        match self {
            Bot => Ok(()),
            E(s, t) => t.expect_sort(*s, p),
            Eq(s, a, b) | Le(s, a, b) => {
                a.expect_sort(*s, p)?;
                b.expect_sort(*s, p)
            }
            And(a, b) | Or(a, b) | Imp(a, b) => {
                a.check(p)?;
                b.check(p)
            }
            All(x, a) | Ex(x, a) => {
                p.declared(x.1)?;
                a.check(p)
            }
        }
    }

    pub fn free(&self) -> BTreeSet<Slot> {
        use Formula::*;
        match self {
            Bot => BTreeSet::new(),
            E(_, t) => t.slots(),
            Eq(_, a, b) | Le(_, a, b) => a.slots().into_iter().chain(b.slots()).collect(),
            And(a, b) | Or(a, b) | Imp(a, b) => a.free().into_iter().chain(b.free()).collect(),
            All(x, a) | Ex(x, a) => {
                let mut slots = a.free();
                slots.remove(x);
                slots
            }
        }
    }

    /// Slots name concrete binders. Alpha-renaming a binder to avoid capture
    /// would change the arrow identifications. Require a free-for substitution.
    pub fn subst(&self, x: Slot, t: &Term) -> Result<Self, String> {
        use Formula::*;
        let sub = |f: &Formula| f.subst(x, t).map(Box::new);
        Ok(match self {
            Bot => Bot,
            E(s, u) => E(*s, u.subst(x, t)),
            Eq(s, a, b) => Eq(*s, a.subst(x, t), b.subst(x, t)),
            Le(s, a, b) => Le(*s, a.subst(x, t), b.subst(x, t)),
            And(a, b) => And(sub(a)?, sub(b)?),
            Or(a, b) => Or(sub(a)?, sub(b)?),
            Imp(a, b) => Imp(sub(a)?, sub(b)?),
            All(y, _) | Ex(y, _) if x == *y => self.clone(),
            All(y, a) | Ex(y, a) if t.slots().contains(y) && a.free().contains(&x) => {
                return Err(format!("substitution captures slot {y:?}"));
            }
            All(y, a) => All(*y, sub(a)?),
            Ex(y, a) => Ex(*y, sub(a)?),
        })
    }
}

/// Exact natural in base 2^32, least significant limb first. The empty vector
/// denotes zero. Arithmetic at a stage never needs to construct 2^t when t
/// exceeds the bit length of the destination horizon.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub struct Nat(Vec<u32>);

impl From<usize> for Nat {
    fn from(n: usize) -> Self {
        let hi = ((n as u64) >> 32) as u32;
        if hi != 0 {
            Self(vec![n as u32, hi])
        } else if n != 0 {
            Self(vec![n as u32])
        } else {
            Self::default()
        }
    }
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(n) = self.as_usize() {
            return write!(f, "{n}");
        }
        if self.0.last().is_some_and(|n| n.is_power_of_two())
            && self.0[..self.0.len() - 1].iter().all(|&n| n == 0)
        {
            return write!(f, "2^{}", self.bits() - 1);
        }
        let mut value = self.0.clone();
        let mut decimal = Vec::new();
        while !value.is_empty() {
            let mut rem = 0u64;
            for limb in value.iter_mut().rev() {
                let acc = (rem << 32) + u64::from(*limb);
                *limb = (acc / 1_000_000_000) as u32;
                rem = acc % 1_000_000_000;
            }
            decimal.push(rem);
            while value.last() == Some(&0) {
                value.pop();
            }
        }
        write!(f, "{}", decimal.pop().unwrap())?;
        for digits in decimal.iter().rev() {
            write!(f, "{digits:09}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Nat {
    pub fn as_usize(&self) -> Option<usize> {
        match self.0.as_slice() {
            [] => Some(0),
            [lo] => Some(*lo as usize),
            [lo, hi] => usize::try_from(u64::from(*lo) | (u64::from(*hi) << 32)).ok(),
            _ => None,
        }
    }

    fn bits(&self) -> usize {
        self.0.last().map_or(0, |hi| {
            32 * (self.0.len() - 1) + (32 - hi.leading_zeros()) as usize
        })
    }

    pub fn pow2(exponent: usize) -> Self {
        let mut limbs = vec![0; exponent / 32 + 1];
        limbs[exponent / 32] = 1 << (exponent % 32);
        Self(limbs)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.0.len().max(rhs.0.len());
        let mut sum = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = self.0.get(i).copied().unwrap_or(0) as u64;
            let b = rhs.0.get(i).copied().unwrap_or(0) as u64;
            let s = a + b + carry;
            sum.push(s as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            sum.push(carry as u32);
        }
        Self(sum)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.0.is_empty() || rhs.0.is_empty() {
            return Self::default();
        }
        let mut product = vec![0; self.0.len() + rhs.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in rhs.0.iter().enumerate() {
                let p = u64::from(a) * u64::from(b) + u64::from(product[i + j]) + carry;
                product[i + j] = p as u32;
                carry = p >> 32;
            }
            product[i + rhs.0.len()] = carry as u32;
        }
        if product.last() == Some(&0) {
            product.pop();
        }
        Self(product)
    }
}

pub type Env = BTreeMap<Slot, Nat>;
pub type Weights = BTreeMap<Slot, usize>;

#[derive(Clone, Debug)]
pub struct Model {
    poset: Poset,
    caps: Vec<Nat>,
    theta: Nat,
    k_base: Option<usize>,
    long_ranges: BTreeMap<Slot, Nat>,
    iota_limits: BTreeMap<(Sort, Sort), Nat>,
}

impl Model {
    pub fn new(
        poset: Poset,
        caps: Vec<Nat>,
        theta: Nat,
        k_base: Option<usize>,
    ) -> Result<Self, String> {
        if caps.len() != poset.less.len() || !(caps[K] < theta && theta <= caps[N]) {
            return Err("finite horizons must satisfy M_K < theta <= M_N".into());
        }
        if k_base.is_some_and(|m| Nat::from(m) > caps[K]) {
            return Err("K base exceeds K horizon".into());
        }
        for a in 0..caps.len() {
            for b in 0..caps.len() {
                if poset.lt(a, b) && caps[a] > caps[b] {
                    return Err("series horizons decrease along an inclusion".into());
                }
            }
        }
        Ok(Self {
            poset,
            caps,
            theta,
            k_base,
            long_ranges: BTreeMap::new(),
            iota_limits: BTreeMap::new(),
        })
    }

    pub fn poset(&self) -> &Poset {
        &self.poset
    }

    pub fn cap(&self, s: Sort) -> &Nat {
        &self.caps[s]
    }

    /// A long-series variable can have an explicitly declared stage inside the ambient long series.
    pub fn set_long_range(&mut self, x: Slot, limit: Nat) -> Result<(), String> {
        self.poset.declared(x.1)?;
        if x.1 == K || &limit > self.cap(x.1) {
            return Err("invalid long-series range".into());
        }
        self.long_ranges.insert(x, limit);
        Ok(())
    }

    /// Identify precisely the arrived source prefix 0,..,limit with its copy in the destination.
    pub fn set_iota_limit(&mut self, src: Sort, dst: Sort, limit: Nat) -> Result<(), String> {
        if !self.poset.lt(src, dst) || &limit > self.cap(src) {
            return Err("invalid identification frontier".into());
        }
        self.iota_limits.insert((src, dst), limit);
        Ok(())
    }

    pub fn range(&self, x: Slot, w: &Weights) -> Result<Nat, String> {
        self.poset.declared(x.1)?;
        let cap = self.cap(x.1);
        if x.1 == K {
            if let Some(base) = self.k_base {
                let bound = Nat::from(base).add(&Nat::from(w.get(&x).copied().unwrap_or(0)));
                if &bound > cap {
                    return Err(format!("slot {x:?} needs K horizon {bound}"));
                }
                return Ok(bound);
            }
        }
        Ok(self.long_ranges.get(&x).unwrap_or(cap).clone())
    }

    pub fn eval(&self, term: &Term, env: &Env) -> Result<Option<Nat>, String> {
        term.sort(&self.poset)?;
        self.term_value(term, env)
    }

    fn term_value(&self, t: &Term, env: &Env) -> Result<Option<Nat>, String> {
        use Term::*;
        let (sort, value) = match t {
            Var(x) => {
                let value = env.get(x).ok_or_else(|| format!("unassigned slot {x:?}"))?;
                if value > self.cap(x.1) {
                    return Err(format!("valuation of {x:?} exceeds its horizon"));
                }
                return Ok(Some(value.clone()));
            }
            Zero(_) => return Ok(Some(Nat::default())),
            Succ(s, u) => (*s, self.term_value(u, env)?.map(|v| v.add(&Nat::from(1)))),
            Add(s, a, b) | Mul(s, a, b) => {
                let a = self.term_value(a, env)?;
                let b = self.term_value(b, env)?;
                (
                    *s,
                    a.zip(b).map(|(a, b)| {
                        if matches!(t, Mul(..)) {
                            a.mul(&b)
                        } else {
                            a.add(&b)
                        }
                    }),
                )
            }
            Iota(src, dst, u) => {
                let value = self.term_value(u, env)?;
                (
                    *dst,
                    value.filter(|v| {
                        self.iota_limits
                            .get(&(*src, *dst))
                            .map_or(true, |limit| v <= limit)
                    }),
                )
            }
            Exp(_, dst, u) => {
                let exponent = self.term_value(u, env)?.and_then(|v| v.as_usize());
                (
                    *dst,
                    exponent
                        .filter(|&n| n < self.cap(*dst).bits())
                        .map(Nat::pow2),
                )
            }
        };
        Ok(value.filter(|v| v <= self.cap(sort)))
    }

    pub fn holds(&self, f: &Formula, w: &Weights, env: &Env) -> Result<bool, String> {
        f.check(&self.poset)?;
        self.check_ranges(f, w)?;
        for x in f.free() {
            let v = env
                .get(&x)
                .ok_or_else(|| format!("unassigned slot {x:?}"))?;
            if v > &self.range(x, w)? {
                return Err(format!("valuation of {x:?} outside its range"));
            }
        }
        self.truth(f, w, env, true)
    }

    /// `holds` with every bounded quantifier decided by enumerating its range. The endpoint and
    /// equality shortcuts of `truth` are switched off. Exponential in quantifier depth; meant for
    /// small ranges, where it is the reference the shortcuts are compared against.
    pub fn holds_enumerated(&self, f: &Formula, w: &Weights, env: &Env) -> Result<bool, String> {
        self.holds(f, w, env)?;
        self.truth(f, w, env, false)
    }

    fn check_ranges(&self, f: &Formula, w: &Weights) -> Result<(), String> {
        match f {
            Formula::All(x, a) | Formula::Ex(x, a) => {
                self.range(*x, w)?;
                self.check_ranges(a, w)
            }
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Imp(a, b) => {
                self.check_ranges(a, w)?;
                self.check_ranges(b, w)
            }
            _ => Ok(()),
        }
    }

    fn truth(&self, f: &Formula, w: &Weights, env: &Env, shortcuts: bool) -> Result<bool, String> {
        use Formula::*;
        Ok(match f {
            Bot => false,
            E(_, t) => self.term_value(t, env)?.is_some(),
            Eq(_, a, b) | Le(_, a, b) => {
                let pair = self.term_value(a, env)?.zip(self.term_value(b, env)?);
                pair.is_some_and(|(a, b)| if matches!(f, Eq(..)) { a == b } else { a <= b })
            }
            And(a, b) => self.truth(a, w, env, shortcuts)? && self.truth(b, w, env, shortcuts)?,
            Or(a, b) => self.truth(a, w, env, shortcuts)? || self.truth(b, w, env, shortcuts)?,
            Imp(a, b) => !self.truth(a, w, env, shortcuts)? || self.truth(b, w, env, shortcuts)?,
            All(x, body) | Ex(x, body) => {
                let universal = matches!(f, All(..));
                let cap = self.range(*x, w)?;
                if !body.free().contains(x) {
                    return self.truth(body, w, env, shortcuts);
                }
                if let (true, E(_, t)) = (shortcuts, &**body) {
                    // Endpoint shortcut. It is exact only because every term
                    // constructor of this signature (S, +, *, 2^, iota) is
                    // monotone with a downward-closed domain: holding the other
                    // variables fixed, the inputs at which a composite denotes
                    // form an initial segment. That is an obligation on the term
                    // language, not something this function checks. Adding a
                    // constructor without the property (predecessor, cut-off
                    // subtraction, a partial inverse) makes this branch wrong;
                    // `mspt_check --teeth` compares it with enumeration for every
                    // constructor, and the comparison below does so in debug builds.
                    let mut endpoint = env.clone();
                    endpoint.insert(*x, if universal { cap.clone() } else { Nat::default() });
                    let fast = self.term_value(t, &endpoint)?.is_some();
                    debug_assert!(
                        cap > Nat::from(64) || self.truth(f, w, env, false)? == fast,
                        "endpoint shortcut disagrees with enumeration: a term constructor is not monotone"
                    );
                    return Ok(fast);
                }
                if let (true, Eq(_, a, b)) = (shortcuts, &**body) {
                    if *a == Term::Var(*x) && *b == Term::Var(*x) {
                        return Ok(true);
                    }
                    // Exact membership test for an equality witness, even in a huge ambient series.
                    for (lhs, rhs) in [(a, b), (b, a)] {
                        if *lhs == Term::Var(*x) && !rhs.slots().contains(x) {
                            let value = self.term_value(rhs, env)?;
                            let singleton = cap == Nat::default();
                            return Ok((!universal || singleton) && value.is_some_and(|v| v <= cap));
                        }
                    }
                }
                let mut nested = env.clone();
                let mut i = Nat::default();
                loop {
                    nested.insert(*x, i.clone());
                    if self.truth(body, w, &nested, shortcuts)? != universal {
                        return Ok(!universal);
                    }
                    if i == cap {
                        break;
                    }
                    i = i.add(&Nat::from(1));
                }
                universal
            }
        })
    }

    /// Universal closure of the sequent in exactly the assigned slot ranges.
    pub fn valid(
        &self,
        assumptions: &[Formula],
        conclusion: &Formula,
        w: &Weights,
    ) -> Result<bool, String> {
        let mut closure = conclusion.clone();
        for hyp in assumptions.iter().rev() {
            closure = Formula::Imp(Box::new(hyp.clone()), Box::new(closure));
        }
        for x in closure.free() {
            closure = Formula::All(x, Box::new(closure));
        }
        self.holds(&closure, w, &Env::new())
    }
}

// Each generator with multiplicity m represents m separate arrow occurrences.
// The closure is the substitution grammar they generate. Looking up its
// support never changes the multiplicities carried through a later proof join.
#[derive(Clone, Debug, Default)]
pub struct ArrowText {
    generators: std::collections::BTreeMap<(Slot, Term), Nat>,
}

#[derive(Debug)]
pub struct ArrowReport {
    pub weights: Weights,
    pub occurrences: Nat,
}

impl ArrowText {
    pub fn single(slot: Slot, rhs: Term) -> Self {
        Self {
            generators: [((slot, rhs), Nat::from(1usize))].into(),
        }
    }

    pub fn union(&self, other: &Self) -> Self {
        let mut result = self.clone();
        for (arrow, count) in &other.generators {
            result
                .generators
                .entry(arrow.clone())
                .and_modify(|n| *n = n.add(count))
                .or_insert_with(|| count.clone());
        }
        result
    }

    pub fn generator_multiplicity(&self, slot: Slot, rhs: &Term) -> Nat {
        self.generators
            .get(&(slot, rhs.clone()))
            .cloned()
            .unwrap_or_else(|| Nat::from(0usize))
    }

    /// Decide existence in the composition grammar. Substituting for a present
    /// slot cannot decrease node count, so the finite saturation up to the
    /// queried size is exact even in the presence of weak alias loops.
    pub fn contains_composite(&self, slot: Slot, rhs: &Term) -> bool {
        use std::collections::{BTreeMap, BTreeSet};
        let limit = arrow_term_size(rhs);
        let target = (slot, rhs.clone());
        let mut support: BTreeSet<_> = self
            .generators
            .keys()
            .filter(|(_, term)| arrow_term_size(term) <= limit)
            .cloned()
            .collect();
        loop {
            if support.contains(&target) {
                return true;
            }
            let mut next = BTreeSet::new();
            let mut choices = BTreeMap::<Slot, Vec<&Term>>::new();
            for (source, t) in &support {
                choices.entry(*source).or_default().push(t);
            }
            for (out, outer) in &support {
                for v in outer.slots() {
                    for inner in choices.get(&v).into_iter().flatten() {
                        let composed = outer.subst(v, inner);
                        if arrow_term_size(&composed) <= limit {
                            next.insert((*out, composed));
                        }
                    }
                }
            }
            let previous = support.len();
            support.extend(next);
            if support.len() == previous {
                return false;
            }
        }
    }

    /// Decide wdc and solve the weight inequalities once, at the proof root.
    /// For graded ranges, also verify semantic semi-closure for every
    /// generator. It follows for compositions by substitution.
    pub fn discharge(&self, model: &Model, floors: &Weights) -> Result<ArrowReport, String> {
        use std::collections::{BTreeMap, BTreeSet};
        let mut slots: BTreeSet<_> = floors.keys().copied().collect();
        let mut occurrences = Nat::from(0usize);
        for ((out, rhs), count) in &self.generators {
            check_arrow_degree(rhs, model)?;
            if rhs.sort(&model.poset)? != out.1 {
                return Err(format!("sort mismatch for arrow {out:?} -> {rhs:?}"));
            }
            slots.insert(*out);
            slots.extend(rhs.slots());
            occurrences = occurrences.add(count);
        }
        let slots: Vec<_> = slots.into_iter().collect();
        let index: BTreeMap<_, _> = slots.iter().enumerate().map(|(i, s)| (*s, i)).collect();
        // Edges point from a supplier to the slot whose range must contain it.
        let mut edges = vec![Vec::new(); slots.len()];
        let mut incoming = vec![Vec::new(); slots.len()];
        let mut witnesses = vec![Vec::new(); slots.len()];
        for (out, rhs) in self.generators.keys() {
            let dest = index[out];
            witnesses[dest].push(rhs);
            let mut inputs = Vec::new();
            arrow_inputs(rhs, 0, &mut inputs)?;
            for (arg, cost) in inputs {
                let src = index[&arg];
                edges[src].push(dest);
                incoming[dest].push((src, cost));
            }
        }

        let (components, component_of) = arrow_components(&edges);
        let mut weights = floors.clone();
        // Tarjan emits a sink before every one of its strict predecessors.
        for (cid, members) in components.iter().enumerate().rev() {
            let mut floor = 0;
            for &dest in members {
                let out = slots[dest];
                floor = floor.max(*floors.get(&out).unwrap_or(&0));
                for &(src, cost) in &incoming[dest] {
                    let arg = slots[src];
                    if component_of[src] == cid {
                        if cost > 0 {
                            return Err(format!(
                                "wdc: dangerous C-cycle through {arg:?} -> {out:?} (cost {cost})"
                            ));
                        }
                    } else {
                        floor = floor.max(
                            weights[&arg]
                                .checked_add(cost)
                                .ok_or("slot weight overflow")?,
                        );
                    }
                }
            }
            for &dest in members {
                weights.insert(slots[dest], floor);
            }
            for &dest in members {
                let out = slots[dest];
                let range = model.range(out, &weights)?;
                for &rhs in &witnesses[dest] {
                    // In fixed-range LPT, E guards each substitution. A full
                    // destination range already contains every defined value.
                    if model.k_base.is_none() && &range == model.cap(out.1) {
                        continue;
                    }
                    let mut top = Env::new();
                    for input in rhs.slots() {
                        top.insert(input, model.range(input, &weights)?);
                    }
                    // Defined arithmetic is monotone. Each partial operation
                    // has a downward-closed domain, including the iota frontier.
                    let Some(value) = model.eval(rhs, &top)? else {
                        if model.k_base.is_none() {
                            check_guarded_range(model, rhs, &range, &top)?;
                            continue;
                        }
                        return Err(format!(
                            "semi-closure: {out:?} -> {rhs:?} undefined at {top:?}"
                        ));
                    };
                    if let (K, Some(base)) = (out.1, model.k_base) {
                        floor = floor.max(witness_grade(&value, base)?);
                    } else if value > range {
                        return Err(format!(
                            "semi-closure: {out:?} range 0..{range} excludes witness {value}"
                        ));
                    }
                }
            }
            for &dest in members {
                weights.insert(slots[dest], floor);
            }
            for &dest in members {
                model.range(slots[dest], &weights)?;
            }
        }
        Ok(ArrowReport {
            weights,
            occurrences,
        })
    }
}

fn witness_grade(value: &Nat, base: usize) -> Result<usize, String> {
    if let Some(n) = value.as_usize() {
        return Ok(n.saturating_sub(base));
    }
    // The witness can exceed usize::MAX while its grade relative to the base fits.
    let base = Nat::from(base);
    let (mut lo, mut hi) = (0usize, usize::MAX);
    if value > &base.add(&Nat::from(hi)) {
        return Err("slot weight overflow".into());
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if value <= &base.add(&Nat::from(mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(lo)
}

// The fixed-stage gate only promises membership when the witness exists.
// If its value at the top is undefined and the destination is a proper
// subrange, test this implication on the remaining finite valuations.
fn check_guarded_range(model: &Model, rhs: &Term, range: &Nat, top: &Env) -> Result<(), String> {
    fn visit(
        model: &Model,
        rhs: &Term,
        range: &Nat,
        env: &mut Env,
        bounds: &[(Slot, Nat)],
    ) -> Result<(), String> {
        if let Some(((slot, max), rest)) = bounds.split_first() {
            let mut n = Nat::from(0usize);
            while &n <= max {
                env.insert(*slot, n.clone());
                visit(model, rhs, range, env, rest)?;
                n = n.add(&Nat::from(1usize));
            }
        } else if let Some(value) = model.eval(rhs, env)? {
            if &value > range {
                return Err(format!(
                    "guarded arrow: witness {value} at {env:?} exceeds range 0..{range}"
                ));
            }
        }
        Ok(())
    }
    let bounds: Vec<_> = top.iter().map(|(&slot, n)| (slot, n.clone())).collect();
    visit(model, rhs, range, &mut Env::new(), &bounds)
}

fn arrow_term_size(t: &Term) -> usize {
    match t {
        Term::Zero(_) | Term::Var(_) => 1,
        Term::Succ(_, a) | Term::Exp(_, _, a) | Term::Iota(_, _, a) => 1 + arrow_term_size(a),
        Term::Add(_, a, b) | Term::Mul(_, a, b) => 1 + arrow_term_size(a) + arrow_term_size(b),
    }
}

fn arrow_inputs(t: &Term, depth: usize, inputs: &mut Vec<(Slot, usize)>) -> Result<(), String> {
    let child = depth.checked_add(1).ok_or("constructor depth overflow")?;
    match t {
        Term::Var(v) => inputs.push((*v, depth)),
        Term::Zero(_) => (),
        Term::Succ(_, a) | Term::Exp(_, _, a) | Term::Iota(_, _, a) => {
            arrow_inputs(a, child, inputs)?
        }
        Term::Add(_, a, b) | Term::Mul(_, a, b) => {
            arrow_inputs(a, child, inputs)?;
            arrow_inputs(b, child, inputs)?;
        }
    }
    Ok(())
}

fn check_arrow_degree(t: &Term, model: &Model) -> Result<(), String> {
    // f on naturals is the event index. For binary symbols use the larger
    // argument degree. Up through event 3 every defined sum/product grows
    // by at most one; at event 4 the tuple (2,2) refutes both bounds.
    if model.cap(K) >= &Nat::from(4usize) {
        let violation = match t {
            Term::Add(K, _, _) => Some("2 + 2 = 4"),
            Term::Mul(K, _, _) => Some("2 * 2 = 4"),
            Term::Exp(K, K, _) => Some("2^2 = 4"),
            _ => None,
        };
        if let Some(calculation) = violation {
            return Err(format!(
                "K constructor degree exceeds one: {calculation} > 2 + 1"
            ));
        }
    }
    match t {
        Term::Var(_) | Term::Zero(_) => Ok(()),
        Term::Succ(_, a) | Term::Exp(_, _, a) | Term::Iota(_, _, a) => check_arrow_degree(a, model),
        Term::Add(_, a, b) | Term::Mul(_, a, b) => {
            check_arrow_degree(a, model)?;
            check_arrow_degree(b, model)
        }
    }
}

/// Iterative Tarjan. Finished vertices still on the active stack can lower
/// a low-link until the root of their component is popped.
fn arrow_components(edges: &[Vec<usize>]) -> (Vec<Vec<usize>>, Vec<usize>) {
    let n = edges.len();
    let mut discovered = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut component_of = vec![usize::MAX; n];
    let mut active = Vec::new();
    let mut components = Vec::new();
    let mut index = 0;
    for start in 0..n {
        if discovered[start] != usize::MAX {
            continue;
        }
        let mut frames = vec![(start, 0usize)];
        discovered[start] = index;
        low[start] = index;
        index += 1;
        active.push(start);
        while let Some((v, next)) = frames.last_mut() {
            let v = *v;
            if let Some(&w) = edges[v].get(*next) {
                *next += 1;
                if discovered[w] == usize::MAX {
                    discovered[w] = index;
                    low[w] = index;
                    index += 1;
                    active.push(w);
                    frames.push((w, 0));
                } else if component_of[w] == usize::MAX {
                    low[v] = low[v].min(discovered[w]);
                }
            } else {
                if low[v] == discovered[v] {
                    let cid = components.len();
                    let mut component = Vec::new();
                    loop {
                        let w = active.pop().unwrap();
                        component_of[w] = cid;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    components.push(component);
                }
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    (components, component_of)
}

// A step number is local to one append-only proof. Conclusions, contexts and
// arrow texts are inferred; a producer can only submit rules and predecessors.
#[derive(Clone, Debug)]
pub enum Rule {
    Assume(Formula),
    VarE(Slot),
    Ground(Formula),
    GradedSucc(Slot),
    NumeralApart(Sort, usize, usize),
    Short(Slot, Term),
    BotE(usize, Formula),
    Refl(usize),
    EqStrict(usize),
    /// Leibniz elimination in a capture-free formula context. The hole is a
    /// syntactic parameter, not a quantifier ranging over another stage.
    EqSubst {
        equality: usize,
        premise: usize,
        hole: Slot,
        context: Formula,
    },
    Subterms(usize),
    /// E(a) entails a+0 = a.
    AddZero(usize),
    /// E(a+S(b)) entails a+S(b) = S(a+b).
    AddSucc(usize),
    /// E(S(a+b)) entails the same strict recursion equation, guarded on the right.
    SuccAddR(usize),
    LeRefl(usize),
    /// a <= b and E(S(b)) entail a <= S(b).
    LeStep(usize, usize),
    /// Invert the zero or successor endpoint of a strict order atom. On a
    /// finite natural segment, an event at most S(b) is either at most b or
    /// equal to S(b). This supplies the cases for reasoning from an order
    /// hypothesis; LeRefl and LeStep only introduce order facts.
    LeCases(usize),
    AndI(usize, usize),
    AndE(usize, bool),
    OrI(usize, Formula, bool),
    /// Disjunction and two implications with the same consequent.
    OrE(usize, usize, usize),
    ImpI(usize, Formula),
    MP(usize, usize),
    AllI(Slot, usize),
    AllE(usize, Term, usize),
    ExI(Slot, Formula, Term, usize, usize),
    ExE(usize, Slot, usize),
    Carnap(Slot, Formula, Vec<usize>),
}

impl Rule {
    fn parents(&self) -> Vec<usize> {
        use Rule::*;
        match self {
            Assume(_) | VarE(_) | Ground(_) | GradedSucc(_) | NumeralApart(..) | Short(..) => {
                vec![]
            }
            BotE(p, _)
            | Refl(p)
            | EqStrict(p)
            | Subterms(p)
            | AndE(p, _)
            | AddZero(p)
            | AddSucc(p)
            | SuccAddR(p)
            | LeRefl(p)
            | LeCases(p)
            | OrI(p, _, _)
            | ImpI(p, _)
            | AllI(_, p) => vec![*p],
            MP(p, q)
            | AndI(p, q)
            | AllE(p, _, q)
            | ExE(p, _, q)
            | ExI(_, _, _, p, q)
            | LeStep(p, q) => {
                vec![*p, *q]
            }
            OrE(d, l, r) => vec![*d, *l, *r],
            EqSubst {
                equality, premise, ..
            } => vec![*equality, *premise],
            Carnap(_, _, ps) => ps.clone(),
        }
    }
}

struct ProofLine {
    formula: Formula,
    hypotheses: Vec<Formula>,
    arrows: ArrowText,
    rule: Rule,
}

#[derive(Default)]
pub struct Proof {
    lines: Vec<ProofLine>,
}

pub struct Checked {
    pub lines: usize,
    pub ground_lines: usize,
    pub weights: Weights,
    pub max_w: usize,
    pub arrows: Nat,
    pub hypotheses: Vec<Formula>,
}

fn conjunction(a: Formula, b: Formula) -> Formula {
    Formula::And(Box::new(a), Box::new(b))
}

impl Proof {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn conclusion(&self, line: usize) -> Result<&Formula, String> {
        self.lines
            .get(line)
            .map(|l| &l.formula)
            .ok_or_else(|| format!("no preceding line {line}"))
    }

    pub fn arrow_text(&self, line: usize) -> Result<&ArrowText, String> {
        self.lines
            .get(line)
            .map(|l| &l.arrows)
            .ok_or_else(|| format!("no preceding line {line}"))
    }

    pub fn push(&mut self, rule: Rule) -> Result<usize, String> {
        use Formula as F;
        use Term as T;
        let parents = rule.parents();
        let mut hypotheses = Vec::new();
        let mut arrows = ArrowText::default();
        // ExE discharges only from its minor branch, even when the very same
        // formula remains open in the major premise.
        let mut case_discharge = None;
        if let Rule::ExE(major, eigen, _) = &rule {
            let F::Ex(slot, body) = self.conclusion(*major)? else {
                return Err("ExE needs an existential".into());
            };
            if slot.1 != eigen.1 || body.free().contains(eigen) && slot != eigen {
                return Err("ExE eigen-slot has wrong sort or occurs in the major".into());
            }
            case_discharge = Some(body.subst(*slot, &T::Var(*eigen))?);
        }
        for (index, p) in parents.into_iter().enumerate() {
            let prev = self
                .lines
                .get(p)
                .ok_or_else(|| format!("no preceding line {p}"))?;
            arrows = arrows.union(&prev.arrows);
            for h in &prev.hypotheses {
                if index == 1 && case_discharge.as_ref() == Some(h) {
                    continue;
                }
                if !hypotheses.contains(h) {
                    hypotheses.push(h.clone());
                }
            }
        }
        let f = |i| self.conclusion(i);
        let formula = match &rule {
            Rule::Assume(h) => {
                hypotheses.push(h.clone());
                h.clone()
            }
            Rule::Ground(g) => {
                if !g.free().is_empty() || !matches!(g, F::E(..) | F::Eq(..) | F::Le(..)) {
                    return Err(
                        "finite arithmetic computation requires a closed positive arithmetic atom"
                            .into(),
                    );
                }
                g.clone()
            }
            Rule::VarE(x) => F::E(x.1, T::Var(*x)),
            Rule::GradedSucc(x) => {
                if x.1 != K {
                    return Err("graded successor needs a K slot".into());
                }
                F::E(K, T::Succ(K, Box::new(T::Var(*x))))
            }
            Rule::NumeralApart(s, i, j) => {
                if i == j {
                    return Err("distinct numeral indices required".into());
                }
                F::Imp(
                    Box::new(F::Eq(*s, T::num(*s, *i), T::num(*s, *j))),
                    Box::new(F::Bot),
                )
            }
            Rule::Short(x, t) => {
                if x.1 != K || !t.slots().is_empty() {
                    return Err("shortness requires a K slot and a closed N term".into());
                }
                let image = T::Iota(K, N, Box::new(T::Var(*x)));
                let feasible = F::Ex(*x, Box::new(F::Eq(N, image, t.clone())));
                F::Imp(Box::new(feasible), Box::new(F::Bot))
            }
            Rule::BotE(p, g) => {
                if f(*p)? != &F::Bot {
                    return Err("BotE needs absurdity".into());
                }
                g.clone()
            }
            Rule::Refl(p) => {
                let F::E(s, t) = f(*p)? else {
                    return Err("strict reflexivity needs E(t)".into());
                };
                F::Eq(*s, t.clone(), t.clone())
            }
            Rule::EqStrict(p) => {
                let F::Eq(s, l, r) = f(*p)? else {
                    return Err("EqStrict needs strict equality".into());
                };
                conjunction(F::E(*s, l.clone()), F::E(*s, r.clone()))
            }
            Rule::EqSubst {
                equality,
                premise,
                hole,
                context,
            } => {
                let F::Eq(s, l, r) = f(*equality)? else {
                    return Err("EqSubst requires strict equality".into());
                };
                if hole.1 != *s || &context.subst(*hole, l)? != f(*premise)? {
                    return Err("EqSubst formula context mismatch".into());
                }
                context.subst(*hole, r)?
            }
            Rule::Subterms(p) => {
                let F::E(_, t) = f(*p)? else {
                    return Err("subterm strictness needs E(t)".into());
                };
                match t {
                    T::Succ(s, v) | T::Iota(s, _, v) | T::Exp(s, _, v) => F::E(*s, (**v).clone()),
                    T::Add(s, l, r) | T::Mul(s, l, r) => {
                        conjunction(F::E(*s, (**l).clone()), F::E(*s, (**r).clone()))
                    }
                    _ => return Err("term has no immediate operands".into()),
                }
            }
            Rule::AddZero(p) => {
                let F::E(s, a) = f(*p)? else {
                    return Err("AddZero needs E(a)".into());
                };
                let sum = T::Add(*s, Box::new(a.clone()), Box::new(T::Zero(*s)));
                F::Eq(*s, sum, a.clone())
            }
            Rule::AddSucc(p) => {
                let F::E(s, lhs @ T::Add(add_sort, a, succ_b)) = f(*p)? else {
                    return Err("AddSucc needs E(a+S(b))".into());
                };
                let T::Succ(succ_sort, b) = succ_b.as_ref() else {
                    return Err("AddSucc needs a successor as the right summand".into());
                };
                if s != add_sort || s != succ_sort {
                    return Err("AddSucc sort mismatch".into());
                }
                let sum = T::Add(*s, a.clone(), b.clone());
                F::Eq(*s, lhs.clone(), T::Succ(*s, Box::new(sum)))
            }
            Rule::SuccAddR(p) => {
                let F::E(s, rhs @ T::Succ(succ_sort, sum)) = f(*p)? else {
                    return Err("SuccAddR needs E(S(a+b))".into());
                };
                let T::Add(add_sort, a, b) = sum.as_ref() else {
                    return Err("SuccAddR needs a sum under successor".into());
                };
                if s != add_sort || s != succ_sort {
                    return Err("SuccAddR sort mismatch".into());
                }
                let succ_b = T::Succ(*s, b.clone());
                F::Eq(*s, T::Add(*s, a.clone(), Box::new(succ_b)), rhs.clone())
            }
            Rule::LeRefl(p) => {
                let F::E(s, a) = f(*p)? else {
                    return Err("LeRefl needs E(a)".into());
                };
                F::Le(*s, a.clone(), a.clone())
            }
            Rule::LeStep(p, q) => {
                let (F::Le(s, a, b), F::E(t, rhs @ T::Succ(u, old))) = (f(*p)?, f(*q)?) else {
                    return Err("LeStep needs a <= b and E(S(b))".into());
                };
                if s != t || s != u || old.as_ref() != b {
                    return Err("LeStep successor guard mismatch".into());
                }
                F::Le(*s, a.clone(), rhs.clone())
            }
            Rule::LeCases(p) => {
                let F::Le(s, a, upper) = f(*p)? else {
                    return Err("LeCases needs an order premise".into());
                };
                let at_endpoint = F::Eq(*s, a.clone(), upper.clone());
                match upper {
                    T::Zero(t) if s == t => at_endpoint,
                    T::Succ(t, b) if s == t => F::Or(
                        Box::new(F::Le(*s, a.clone(), (**b).clone())),
                        Box::new(at_endpoint),
                    ),
                    _ => return Err("LeCases needs zero or a successor at the same sort".into()),
                }
            }
            Rule::AndI(p, q) => conjunction(f(*p)?.clone(), f(*q)?.clone()),
            Rule::AndE(p, right) => {
                let F::And(l, r) = f(*p)? else {
                    return Err("AndE needs a conjunction".into());
                };
                (if *right { r } else { l }).as_ref().clone()
            }
            Rule::OrI(p, other, right) => {
                let known = f(*p)?.clone();
                let (l, r) = if *right {
                    (other.clone(), known)
                } else {
                    (known, other.clone())
                };
                F::Or(Box::new(l), Box::new(r))
            }
            Rule::OrE(disj, left, right) => {
                let (F::Or(a, b), F::Imp(l, c), F::Imp(r, d)) = (f(*disj)?, f(*left)?, f(*right)?)
                else {
                    return Err("OrE needs a disjunction and two case implications".into());
                };
                if a != l || b != r || c != d {
                    return Err("OrE cases do not match".into());
                }
                (**c).clone()
            }
            Rule::ImpI(p, h) => {
                hypotheses.retain(|o| o != h);
                F::Imp(Box::new(h.clone()), Box::new(f(*p)?.clone()))
            }
            Rule::MP(p, q) => {
                let F::Imp(l, r) = f(*p)? else {
                    return Err("MP needs an implication".into());
                };
                if l.as_ref() != f(*q)? {
                    return Err("MP antecedent mismatch".into());
                }
                (**r).clone()
            }
            Rule::AllI(x, p) => {
                if hypotheses.iter().any(|h| h.free().contains(x)) {
                    return Err("AllI slot free in context".into());
                }
                F::All(*x, Box::new(f(*p)?.clone()))
            }
            Rule::AllE(p, t, g) => {
                let F::All(x, body) = f(*p)? else {
                    return Err("AllE needs a universal".into());
                };
                if f(*g)? != &F::E(x.1, t.clone()) {
                    return Err("AllE needs a proof of E at the actual substitution term".into());
                }
                arrows = arrows.union(&ArrowText::single(*x, t.clone()));
                body.subst(*x, t)?
            }
            Rule::ExI(x, body, t, p, g) => {
                if f(*g)? != &F::E(x.1, t.clone()) {
                    return Err("ExI needs a proof of E at the actual witness".into());
                }
                if f(*p)? != &body.subst(*x, t)? {
                    return Err("ExI witness instance mismatch".into());
                }
                arrows = arrows.union(&ArrowText::single(*x, t.clone()));
                F::Ex(*x, Box::new(body.clone()))
            }
            Rule::ExE(major, eigen, branch) => {
                let F::Ex(x, _) = f(*major)? else {
                    unreachable!()
                };
                if f(*branch)?.free().contains(eigen)
                    || hypotheses.iter().any(|h| h.free().contains(eigen))
                {
                    return Err("ExE eigen-slot escapes the case".into());
                }
                // The case must cover every possible witness, including when
                // the root assigns a higher grade to the existential slot.
                if x != eigen {
                    arrows = arrows.union(&ArrowText::single(*eigen, T::Var(*x)));
                }
                f(*branch)?.clone()
            }
            Rule::Carnap(x, body, cases) => {
                if cases.is_empty() || hypotheses.iter().any(|h| h.free().contains(x)) {
                    return Err("Carnap needs a nonempty case list and a fresh slot".into());
                }
                for (n, p) in cases.iter().enumerate() {
                    if f(*p)? != &body.subst(*x, &T::num(x.1, n))? {
                        return Err(format!("Carnap case {n} differs from its numeral instance"));
                    }
                }
                F::All(*x, Box::new(body.clone()))
            }
        };
        let id = self.lines.len();
        self.lines.push(ProofLine {
            formula,
            hypotheses,
            arrows,
            rule,
        });
        Ok(id)
    }

    /// All shared lines see one assignment of ranges. An enlarged grade can
    /// invalidate an earlier finite case list or remove a successor's headroom.
    pub fn check(&self, root: usize, model: &Model, lower: &Weights) -> Result<Checked, String> {
        let root_line = self
            .lines
            .get(root)
            .ok_or_else(|| format!("unknown proof root {root}"))?;
        let report = root_line.arrows.discharge(model, lower)?;
        let weights = report.weights;
        let mut used = vec![false; root + 1];
        let mut pending = vec![root];
        while let Some(p) = pending.pop() {
            if !used[p] {
                used[p] = true;
                pending.extend(self.lines[p].rule.parents());
            }
        }
        let mut ground_lines = 0;
        for (idx, line) in self.lines[..=root]
            .iter()
            .enumerate()
            .filter(|(i, _)| used[*i])
        {
            if matches!(line.rule, Rule::Ground(_)) {
                ground_lines += 1;
            }
            let validate = || -> Result<(), String> {
                line.formula.check(&model.poset)?;
                match &line.rule {
                    Rule::EqSubst { context, .. } => context.check(&model.poset)?,
                    Rule::Carnap(x, _, cases)
                        if model.range(*x, &weights)? != Nat::from(cases.len() - 1) =>
                    {
                        return Err("Carnap list does not cover the final range exactly".into())
                    }
                    Rule::Short(_, theta)
                        if model.eval(theta, &Env::new())?.as_ref() != Some(&model.theta) =>
                    {
                        return Err("wrong designation for theta".into())
                    }
                    Rule::GradedSucc(_) if model.k_base.is_none() => {
                        return Err("graded successor needs an indexed K range".into())
                    }
                    _ => {}
                }
                if !model.valid(&line.hypotheses, &line.formula, &weights)? {
                    return Err("sequent is false in the specified finite ranges".into());
                }
                Ok(())
            };
            validate().map_err(|message| format!("line {}: {message}", idx + 1))?;
        }
        Ok(Checked {
            lines: used.into_iter().filter(|b| *b).count(),
            ground_lines,
            max_w: weights.values().copied().max().unwrap_or(0),
            weights,
            arrows: report.occurrences,
            hypotheses: root_line.hypotheses.clone(),
        })
    }
}

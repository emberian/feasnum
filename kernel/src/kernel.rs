//! Proof kernel, multi-dimensional size measures, Design 1 binary stream,
//! and Design 3 substitution-arrow / Esenin-Volpin 1981 `wdc` C-cycle analyzer.

use crate::arena::{Arena, ExprId, SymId, Tag};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reject(pub String);

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StepId(u32);

impl StepId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Debug)]
pub struct Theory {
    axioms: Vec<(String, ExprId)>,
    by_name: HashMap<String, u16>,
}

impl Theory {
    pub fn new(arena: &Arena, list: Vec<(&str, ExprId)>) -> Result<Self, Reject> {
        let mut axioms = Vec::with_capacity(list.len());
        let mut by_name = HashMap::new();
        for (name, fml) in list {
            if !arena.is_formula(fml) {
                return Err(Reject(format!("axiom {name} is not a formula")));
            }
            if !arena.node(fml).fv.is_empty() {
                return Err(Reject(format!("axiom {name} is not closed")));
            }
            if by_name.contains_key(name) {
                return Err(Reject(format!("duplicate axiom {name}")));
            }
            let idx = u16::try_from(axioms.len()).expect("too many axioms");
            by_name.insert(name.to_string(), idx);
            axioms.push((name.to_string(), fml));
        }
        Ok(Theory { axioms, by_name })
    }

    pub fn lookup(&self, name: &str) -> Result<(u16, ExprId), Reject> {
        let &idx = self
            .by_name
            .get(name)
            .ok_or_else(|| Reject(format!("no axiom {name}")))?;
        Ok((idx, self.axioms[idx as usize].1))
    }

    pub fn get_by_index(&self, idx: u16) -> Result<(&str, ExprId), Reject> {
        self.axioms
            .get(idx as usize)
            .map(|(n, f)| (n.as_str(), *f))
            .ok_or_else(|| Reject(format!("axiom index {idx} out of range")))
    }

    pub fn axioms(&self) -> &[(String, ExprId)] {
        &self.axioms
    }
}

#[derive(Clone, Debug)]
pub enum Rule {
    Assume(ExprId),
    Axiom(u16),
    ImpI {
        body: StepId,
        discharged: ExprId,
    },
    ImpE {
        major: StepId,
        minor: StepId,
    },
    AndI {
        left: StepId,
        right: StepId,
    },
    AndEL {
        prem: StepId,
    },
    AndER {
        prem: StepId,
    },
    OrIL {
        left: StepId,
        right_fml: ExprId,
    },
    OrIR {
        left_fml: ExprId,
        right: StepId,
    },
    OrE {
        major: StepId,
        left_case: StepId,
        left_hyp: ExprId,
        right_case: StepId,
        right_hyp: ExprId,
    },
    IffI {
        fwd: StepId,
        fwd_hyp: ExprId,
        bwd: StepId,
        bwd_hyp: ExprId,
    },
    IffEL {
        iff: StepId,
        left: StepId,
    },
    IffER {
        iff: StepId,
        right: StepId,
    },
    AllI {
        body: StepId,
        var: SymId,
    },
    AllE {
        prem: StepId,
        term: ExprId,
    },
    ExI {
        prem: StepId,
        var: SymId,
        body_fml: ExprId,
        witness: ExprId,
    },
    ExE {
        major: StepId,
        case_step: StepId,
        witness_var: SymId,
        case_hyp: ExprId,
    },
    BotE {
        prem: StepId,
        target: ExprId,
    },
    BotC {
        body: StepId,
        target: ExprId,
    },
}

impl Rule {
    pub fn premises(&self) -> Vec<StepId> {
        match *self {
            Rule::Assume(_) | Rule::Axiom(_) => vec![],
            Rule::ImpI { body, .. }
            | Rule::AndEL { prem: body }
            | Rule::AndER { prem: body }
            | Rule::OrIL { left: body, .. }
            | Rule::OrIR { right: body, .. }
            | Rule::AllI { body, .. }
            | Rule::AllE { prem: body, .. }
            | Rule::ExI { prem: body, .. }
            | Rule::BotE { prem: body, .. }
            | Rule::BotC { body, .. } => vec![body],
            Rule::ImpE { major, minor }
            | Rule::AndI {
                left: major,
                right: minor,
            }
            | Rule::IffI {
                fwd: major,
                bwd: minor,
                ..
            }
            | Rule::IffEL {
                iff: major,
                left: minor,
            }
            | Rule::IffER {
                iff: major,
                right: minor,
            }
            | Rule::ExE {
                major,
                case_step: minor,
                ..
            } => vec![major, minor],
            Rule::OrE {
                major,
                left_case,
                right_case,
                ..
            } => vec![major, left_case, right_case],
        }
    }
}

#[derive(Clone, Debug)]
pub struct StepNode {
    pub hyps: Vec<ExprId>,
    pub concl: ExprId,
    pub rule: Rule,
}

#[derive(Default, Clone)]
pub struct Proof {
    steps: Vec<StepNode>,
    ax_nodes: HashMap<u16, StepId>,
    assume_nodes: HashMap<ExprId, StepId>,
}

fn union_hyps(a: &[ExprId], b: &[ExprId]) -> Vec<ExprId> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn minus_hyp(a: &[ExprId], rem: ExprId) -> Vec<ExprId> {
    a.iter().copied().filter(|&h| h != rem).collect()
}

impl Proof {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn step(&self, id: StepId) -> &StepNode {
        &self.steps[id.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.steps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    fn push(&mut self, hyps: Vec<ExprId>, concl: ExprId, rule: Rule) -> StepId {
        let id = StepId(u32::try_from(self.steps.len()).expect("proof step overflow"));
        self.steps.push(StepNode { hyps, concl, rule });
        id
    }

    /// Deduplicated assumption node (reuses existing `Assume(a)` in DAG mode).
    pub fn assume(&mut self, arena: &Arena, a: ExprId) -> Result<StepId, Reject> {
        if !arena.is_formula(a) {
            return Err(Reject("assume: not a formula".into()));
        }
        if let Some(&id) = self.assume_nodes.get(&a) {
            return Ok(id);
        }
        let id = self.push(vec![a], a, Rule::Assume(a));
        self.assume_nodes.insert(a, id);
        Ok(id)
    }

    /// Fresh assumption node (mirrors `feas.py`'s `assume(a)`, which creates a new `Thm` node per call).
    pub fn assume_fresh(&mut self, arena: &Arena, a: ExprId) -> Result<StepId, Reject> {
        if !arena.is_formula(a) {
            return Err(Reject("assume: not a formula".into()));
        }
        Ok(self.push(vec![a], a, Rule::Assume(a)))
    }

    pub fn axiom(&mut self, theory: &Theory, name: &str) -> Result<StepId, Reject> {
        let (idx, fml) = theory.lookup(name)?;
        if let Some(&id) = self.ax_nodes.get(&idx) {
            return Ok(id);
        }
        let id = self.push(vec![], fml, Rule::Axiom(idx));
        self.ax_nodes.insert(idx, id);
        Ok(id)
    }

    pub fn axiom_idx(&mut self, theory: &Theory, idx: u16) -> Result<StepId, Reject> {
        let (_, fml) = theory.get_by_index(idx)?;
        Ok(self.push(vec![], fml, Rule::Axiom(idx)))
    }

    pub fn imp_i(
        &mut self,
        arena: &mut Arena,
        body: StepId,
        discharged: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(discharged) {
            return Err(Reject("impI: discharged expression is not a formula".into()));
        }
        let b = self.step(body);
        let hyps = minus_hyp(&b.hyps, discharged);
        let concl = arena.imp(discharged, b.concl);
        Ok(self.push(hyps, concl, Rule::ImpI { body, discharged }))
    }

    pub fn imp_e(&mut self, arena: &Arena, major: StepId, minor: StepId) -> Result<StepId, Reject> {
        let maj = self.step(major);
        let min = self.step(minor);
        let n = arena.node(maj.concl);
        if n.tag != Tag::Imp {
            return Err(Reject("impE: major premise is not an implication".into()));
        }
        if n.args[0] != min.concl {
            return Err(Reject(format!(
                "impE: antecedent {} and minor premise {} differ",
                arena.fmt_expr(n.args[0]),
                arena.fmt_expr(min.concl)
            )));
        }
        let concl = n.args[1];
        let hyps = union_hyps(&maj.hyps, &min.hyps);
        Ok(self.push(hyps, concl, Rule::ImpE { major, minor }))
    }

    pub fn and_i(&mut self, arena: &mut Arena, left: StepId, right: StepId) -> Result<StepId, Reject> {
        let l = self.step(left);
        let r = self.step(right);
        let hyps = union_hyps(&l.hyps, &r.hyps);
        let concl = arena.and(l.concl, r.concl);
        Ok(self.push(hyps, concl, Rule::AndI { left, right }))
    }

    pub fn and_el(&mut self, arena: &Arena, prem: StepId) -> Result<StepId, Reject> {
        let p = self.step(prem);
        let n = arena.node(p.concl);
        if n.tag != Tag::And {
            return Err(Reject("andEL: premise is not a conjunction".into()));
        }
        let concl = n.args[0];
        let hyps = p.hyps.clone();
        Ok(self.push(hyps, concl, Rule::AndEL { prem }))
    }

    pub fn and_er(&mut self, arena: &Arena, prem: StepId) -> Result<StepId, Reject> {
        let p = self.step(prem);
        let n = arena.node(p.concl);
        if n.tag != Tag::And {
            return Err(Reject("andER: premise is not a conjunction".into()));
        }
        let concl = n.args[1];
        let hyps = p.hyps.clone();
        Ok(self.push(hyps, concl, Rule::AndER { prem }))
    }

    pub fn or_il(
        &mut self,
        arena: &mut Arena,
        left: StepId,
        right_fml: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(right_fml) {
            return Err(Reject("orIL: right_fml is not a formula".into()));
        }
        let l = self.step(left);
        let hyps = l.hyps.clone();
        let concl = arena.or(l.concl, right_fml);
        Ok(self.push(hyps, concl, Rule::OrIL { left, right_fml }))
    }

    pub fn or_ir(
        &mut self,
        arena: &mut Arena,
        left_fml: ExprId,
        right: StepId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(left_fml) {
            return Err(Reject("orIR: left_fml is not a formula".into()));
        }
        let r = self.step(right);
        let hyps = r.hyps.clone();
        let concl = arena.or(left_fml, r.concl);
        Ok(self.push(hyps, concl, Rule::OrIR { left_fml, right }))
    }

    pub fn or_e(
        &mut self,
        arena: &Arena,
        major: StepId,
        left_case: StepId,
        left_hyp: ExprId,
        right_case: StepId,
        right_hyp: ExprId,
    ) -> Result<StepId, Reject> {
        let maj = self.step(major);
        let n = arena.node(maj.concl);
        if n.tag != Tag::Or {
            return Err(Reject("orE: major premise is not a disjunction".into()));
        }
        if n.args[0] != left_hyp || n.args[1] != right_hyp {
            return Err(Reject("orE: case hypotheses do not match disjuncts".into()));
        }
        let lc = self.step(left_case);
        let rc = self.step(right_case);
        if lc.concl != rc.concl {
            return Err(Reject("orE: left and right case conclusions differ".into()));
        }
        let concl = lc.concl;
        let h1 = minus_hyp(&lc.hyps, left_hyp);
        let h2 = minus_hyp(&rc.hyps, right_hyp);
        let hyps = union_hyps(&maj.hyps, &union_hyps(&h1, &h2));
        Ok(self.push(
            hyps,
            concl,
            Rule::OrE {
                major,
                left_case,
                left_hyp,
                right_case,
                right_hyp,
            },
        ))
    }

    pub fn iff_i(
        &mut self,
        arena: &mut Arena,
        fwd: StepId,
        fwd_hyp: ExprId,
        bwd: StepId,
        bwd_hyp: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(fwd_hyp) || !arena.is_formula(bwd_hyp) {
            return Err(Reject("iffI: non-formula hypothesis".into()));
        }
        let f = self.step(fwd);
        let b = self.step(bwd);
        if f.concl != bwd_hyp || b.concl != fwd_hyp {
            return Err(Reject("iffI: premise conclusions do not match opposite hypotheses".into()));
        }
        let h1 = minus_hyp(&f.hyps, fwd_hyp);
        let h2 = minus_hyp(&b.hyps, bwd_hyp);
        let hyps = union_hyps(&h1, &h2);
        let concl = arena.iff(fwd_hyp, bwd_hyp);
        Ok(self.push(
            hyps,
            concl,
            Rule::IffI {
                fwd,
                fwd_hyp,
                bwd,
                bwd_hyp,
            },
        ))
    }

    pub fn iff_el(&mut self, arena: &Arena, iff: StepId, left: StepId) -> Result<StepId, Reject> {
        let i = self.step(iff);
        let l = self.step(left);
        let n = arena.node(i.concl);
        if n.tag != Tag::Iff {
            return Err(Reject("iffEL: major premise is not a biconditional".into()));
        }
        if n.args[0] != l.concl {
            return Err(Reject("iffEL: minor premise does not match LHS".into()));
        }
        let concl = n.args[1];
        let hyps = union_hyps(&i.hyps, &l.hyps);
        Ok(self.push(hyps, concl, Rule::IffEL { iff, left }))
    }

    pub fn iff_er(&mut self, arena: &Arena, iff: StepId, right: StepId) -> Result<StepId, Reject> {
        let i = self.step(iff);
        let r = self.step(right);
        let n = arena.node(i.concl);
        if n.tag != Tag::Iff {
            return Err(Reject("iffER: major premise is not a biconditional".into()));
        }
        if n.args[1] != r.concl {
            return Err(Reject("iffER: minor premise does not match RHS".into()));
        }
        let concl = n.args[0];
        let hyps = union_hyps(&i.hyps, &r.hyps);
        Ok(self.push(hyps, concl, Rule::IffER { iff, right }))
    }

    pub fn all_i(
        &mut self,
        arena: &mut Arena,
        body: StepId,
        var: SymId,
    ) -> Result<StepId, Reject> {
        let b = self.step(body);
        for &h in &b.hyps {
            if arena.has_fv(h, var) {
                return Err(Reject(format!(
                    "allI: {} is free in hypothesis {}",
                    arena.sym_name(var),
                    arena.fmt_expr(h)
                )));
            }
        }
        let hyps = b.hyps.clone();
        let concl = arena.all(var, b.concl);
        Ok(self.push(hyps, concl, Rule::AllI { body, var }))
    }

    pub fn all_e(
        &mut self,
        arena: &mut Arena,
        prem: StepId,
        term: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_term(term) {
            return Err(Reject("allE: instantiation argument is not a term".into()));
        }
        let p = self.step(prem);
        let (var, body_fml) = match arena.node(p.concl).tag {
            Tag::All(v) => (v, arena.node(p.concl).args[0]),
            _ => return Err(Reject("allE: premise is not universal".into())),
        };
        let hyps = p.hyps.clone();
        let concl = arena.subst(body_fml, var, term).map_err(Reject)?;
        Ok(self.push(hyps, concl, Rule::AllE { prem, term }))
    }

    pub fn ex_i(
        &mut self,
        arena: &mut Arena,
        prem: StepId,
        var: SymId,
        body_fml: ExprId,
        witness: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_term(witness) || !arena.is_formula(body_fml) {
            return Err(Reject("exI: invalid body or witness sort".into()));
        }
        let expected = arena.subst(body_fml, var, witness).map_err(Reject)?;
        let p = self.step(prem);
        if p.concl != expected {
            return Err(Reject("exI: premise does not match body[witness/var]".into()));
        }
        let hyps = p.hyps.clone();
        let concl = arena.ex(var, body_fml);
        Ok(self.push(
            hyps,
            concl,
            Rule::ExI {
                prem,
                var,
                body_fml,
                witness,
            },
        ))
    }

    pub fn ex_e(
        &mut self,
        arena: &mut Arena,
        major: StepId,
        case_step: StepId,
        witness_var: SymId,
        case_hyp: ExprId,
    ) -> Result<StepId, Reject> {
        let maj_concl = self.step(major).concl;
        let (bound_var, body_fml) = match arena.node(maj_concl).tag {
            Tag::Ex(v) => (v, arena.node(maj_concl).args[0]),
            _ => return Err(Reject("exE: major premise is not existential".into())),
        };
        let w_expr = arena.var_sym(witness_var);
        let expected_hyp = arena.subst(body_fml, bound_var, w_expr).map_err(Reject)?;
        if case_hyp != expected_hyp {
            return Err(Reject("exE: case_hyp does not match body[witness_var/var]".into()));
        }
        let maj = self.step(major);
        let cs = self.step(case_step);
        if arena.has_fv(cs.concl, witness_var) {
            return Err(Reject("exE: witness_var free in conclusion".into()));
        }
        for &h in &maj.hyps {
            if arena.has_fv(h, witness_var) {
                return Err(Reject("exE: witness_var free in major hypothesis".into()));
            }
        }
        let rem_hyps = minus_hyp(&cs.hyps, case_hyp);
        for &h in &rem_hyps {
            if arena.has_fv(h, witness_var) {
                return Err(Reject("exE: witness_var free in case hypothesis".into()));
            }
        }
        let concl = cs.concl;
        let hyps = union_hyps(&maj.hyps, &rem_hyps);
        Ok(self.push(
            hyps,
            concl,
            Rule::ExE {
                major,
                case_step,
                witness_var,
                case_hyp,
            },
        ))
    }

    pub fn bot_e(
        &mut self,
        arena: &Arena,
        prem: StepId,
        target: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(target) {
            return Err(Reject("botE: target is not a formula".into()));
        }
        let p = self.step(prem);
        if p.concl != arena.bot() {
            return Err(Reject("botE: premise is not bot".into()));
        }
        let hyps = p.hyps.clone();
        Ok(self.push(hyps, target, Rule::BotE { prem, target }))
    }

    /// Classical absurdity rule (`bot_c`): from `Gamma, (target -> bot) |- bot` infer `Gamma |- target`.
    pub fn bot_c(
        &mut self,
        arena: &mut Arena,
        body: StepId,
        target: ExprId,
    ) -> Result<StepId, Reject> {
        if !arena.is_formula(target) {
            return Err(Reject("botC: target is not a formula".into()));
        }
        let neg = arena.not(target);
        let b = self.step(body);
        if b.concl != arena.bot() {
            return Err(Reject("botC: body conclusion is not bot".into()));
        }
        let hyps = minus_hyp(&b.hyps, neg);
        Ok(self.push(hyps, target, Rule::BotC { body, target }))
    }
}

#[derive(Clone, Debug)]
pub struct Measures {
    pub bytes: usize,
    pub dag_lines: usize,
    pub tree_lines: u128,
    pub lf: usize,
    pub n_tree: u128,
    pub n_dag: usize,
    pub k_tree: u128,
    pub k_dag: usize,
    pub r_raw: u32,
    pub r: u32,
    pub term_max: u64,
    pub sym_lines_tree: u128,
    pub sym_full_tree: u128,
    pub sym_arena_dag: u64,
    pub fmax: u64,
    /// Maximal segments (Prawitz): an elimination whose major premise is, directly or through a
    /// chain of `ExE` / `OrE` minor premises, the conclusion of an introduction.
    pub detours: usize,
    /// The subset of `detours` whose segment has length > 1 (it passes through `ExE` / `OrE`).
    pub segment_detours: usize,
    /// Eliminations whose major premise is, directly or through such a chain, a `BotE` / `BotC`
    /// conclusion (a pending permutation conversion).
    pub absurd_majors: usize,
    pub non_atomic_botc: usize,
    /// Some size counter reached the maximum of its integer type. Every count in this record is
    /// then only a lower bound and `fits` refuses every budget. If the saturated counter is a
    /// formula size, the wdc passes are skipped: `wdc_dag` is false and the two optional fields
    /// are `None`.
    pub overflow: bool,
    pub collate: u128,
    pub wdc_dag: bool,
    pub wdc_tree_depth_weight: Option<u64>,
    /// Ground `Step0` instances reached under call-by-name detour normalisation (capped).
    pub norm_step0: Option<usize>,
}

impl Measures {
    /// No maximal segment, no absurdity conclusion used as a major premise, and `BotC` only on
    /// atoms. Segments are followed through `ExE` and `OrE`; equality is axiomatic in this kernel,
    /// so there are no further neutral rules to walk.
    pub fn is_normal(&self) -> bool {
        self.detours == 0 && self.absurd_majors == 0 && self.non_atomic_botc == 0
    }
}

/// Budget comparison for a saturating counter. A counter equal to `u64::MAX` may have saturated,
/// so it fits no budget, including `u64::MAX` itself.
pub fn fits(count: u64, budget: u64) -> bool {
    count != u64::MAX && count <= budget
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Intro,
    Absurd,
    Other,
}

/// Classify the origins of the segment ending at `major`: walk upward through the minor premises
/// of `ExE` and `OrE` (whose conclusion is a copy of the minor premise) to the first rule of any
/// other kind. Returns (some origin is an introduction, some origin is BotE/BotC, the segment has
/// length > 1).
fn segment_origins(proof: &Proof, major: StepId) -> (bool, bool, bool) {
    let mut seen = HashSet::new();
    let mut stack = vec![major];
    let (mut intro, mut absurd) = (false, false);
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        let kind = match proof.step(cur).rule {
            Rule::ExE { case_step, .. } => {
                stack.push(case_step);
                continue;
            }
            Rule::OrE {
                left_case,
                right_case,
                ..
            } => {
                stack.push(left_case);
                stack.push(right_case);
                continue;
            }
            Rule::ImpI { .. }
            | Rule::AndI { .. }
            | Rule::OrIL { .. }
            | Rule::OrIR { .. }
            | Rule::IffI { .. }
            | Rule::AllI { .. }
            | Rule::ExI { .. } => Origin::Intro,
            Rule::BotE { .. } | Rule::BotC { .. } => Origin::Absurd,
            _ => Origin::Other,
        };
        intro |= kind == Origin::Intro;
        absurd |= kind == Origin::Absurd;
    }
    let long = matches!(
        proof.step(major).rule,
        Rule::ExE { .. } | Rule::OrE { .. }
    );
    (intro, absurd, long)
}

/// Reachable post-order of `StepId`s below `root`.
pub fn reachable_postorder(proof: &Proof, root: StepId) -> Vec<StepId> {
    let mut order = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = vec![(root, false)];
    while let Some((cur, done)) = stack.pop() {
        if done {
            order.push(cur);
            continue;
        }
        if !seen.insert(cur) {
            continue;
        }
        stack.push((cur, true));
        for p in proof.step(cur).rule.premises().into_iter().rev() {
            stack.push((p, false));
        }
    }
    order
}

/// Compute all size measures on the derivation rooted at `root`.
pub fn measure(
    arena: &mut Arena,
    theory: &Theory,
    proof: &Proof,
    root: StepId,
    step_axiom: &str,
    closure_cap: usize,
) -> Measures {
    let order = reachable_postorder(proof, root);
    let step_ax_idx = theory.lookup(step_axiom).ok().map(|(i, _)| i);

    let mut tree: HashMap<StepId, u128> = HashMap::new();
    let mut n_map: HashMap<StepId, u128> = HashMap::new();
    let mut k_map: HashMap<StepId, u128> = HashMap::new();
    let mut sym_tree_map: HashMap<StepId, u128> = HashMap::new();
    let mut axinst: HashSet<StepId> = HashSet::new();
    let mut lf_seen: HashSet<ExprId> = HashSet::new();
    let mut expr_roots: Vec<ExprId> = Vec::new();

    let mut r_raw = 0u32;
    let mut r = 0u32;
    let mut term_max = 0u64;
    let mut sym_lines_tree = 0u128;
    let mut fmax = 0u64;
    let mut detours = 0usize;
    let mut segment_detours = 0usize;
    let mut absurd_majors = 0usize;
    let mut non_atomic_botc = 0usize;
    let mut collate = 0u128;
    let mut n_dag = 0usize;
    let mut k_dag = 0usize;

    for &sid in &order {
        let st = proof.step(sid);
        let prems = st.rule.premises();
        let mut t = 1u128;
        let mut nn = 0u128;
        let mut kk = 0u128;
        let mut stree = u128::from(arena.node(st.concl).tree_size);
        for &p in &prems {
            t = t.saturating_add(tree[&p]);
            nn = nn.saturating_add(n_map[&p]);
            kk = kk.saturating_add(k_map[&p]);
            stree = stree.saturating_add(sym_tree_map[&p]);
        }

        let cn = arena.node(st.concl);
        if cn.has_f {
            lf_seen.insert(st.concl);
        }
        expr_roots.push(st.concl);
        for &h in &st.hyps {
            expr_roots.push(h);
        }

        let mut major_of: Option<StepId> = None;
        match st.rule {
            Rule::Axiom(idx) => {
                axinst.insert(sid);
                if Some(idx) == step_ax_idx {
                    nn = nn.saturating_add(1);
                }
            }
            Rule::AllE { prem, term } => {
                expr_roots.push(term);
                let prem_concl = proof.step(prem).concl;
                let body = arena.node(prem_concl).args[0];
                if axinst.contains(&prem) {
                    axinst.insert(sid);
                } else if arena.node(body).has_f {
                    kk = kk.saturating_add(1);
                    k_dag += 1;
                    r_raw = r_raw.max(arena.node(body).nq);
                    r = r.max(arena.node(prem_concl).nq);
                }
                term_max = term_max.max(arena.node(term).tree_size);
                major_of = Some(prem);
                if let Rule::Axiom(idx) = proof.step(prem).rule {
                    if Some(idx) == step_ax_idx {
                        n_dag += 1;
                    }
                }
            }
            Rule::ExI {
                prem,
                body_fml,
                witness,
                ..
            } => {
                expr_roots.push(witness);
                if arena.node(body_fml).has_f {
                    kk = kk.saturating_add(1);
                    k_dag += 1;
                    r_raw = r_raw.max(arena.node(body_fml).nq);
                    r = r.max(arena.node(st.concl).nq);
                }
                term_max = term_max.max(arena.node(witness).tree_size);
                let _ = prem;
            }
            Rule::ExE {
                major,
                case_hyp,
                ..
            } => {
                let maj_concl = proof.step(major).concl;
                let body = arena.node(maj_concl).args[0];
                if arena.node(body).has_f {
                    kk = kk.saturating_add(1);
                    k_dag += 1;
                    r_raw = r_raw.max(arena.node(body).nq);
                    r = r.max(arena.node(maj_concl).nq);
                }
                collate = collate.saturating_add(u128::from(arena.node(case_hyp).tree_size));
                major_of = Some(major);
            }
            Rule::ImpE { major, minor } => {
                collate =
                    collate.saturating_add(u128::from(arena.node(proof.step(minor).concl).tree_size));
                major_of = Some(major);
            }
            Rule::AndEL { prem } | Rule::AndER { prem } => {
                major_of = Some(prem);
            }
            Rule::OrE {
                major,
                left_hyp,
                right_hyp,
                ..
            } => {
                collate = collate
                    .saturating_add(u128::from(arena.node(left_hyp).tree_size))
                    .saturating_add(u128::from(arena.node(right_hyp).tree_size));
                major_of = Some(major);
            }
            Rule::IffEL { iff, left } => {
                collate =
                    collate.saturating_add(u128::from(arena.node(proof.step(left).concl).tree_size));
                major_of = Some(iff);
            }
            Rule::IffER { iff, right } => {
                collate = collate
                    .saturating_add(u128::from(arena.node(proof.step(right).concl).tree_size));
                major_of = Some(iff);
            }
            Rule::BotC { target, .. } => {
                if !arena.is_atomic(target) {
                    non_atomic_botc += 1;
                }
                collate = collate.saturating_add(u128::from(arena.node(target).tree_size));
            }
            _ => {}
        }
        if let Some(major) = major_of {
            let (intro, absurd, long) = segment_origins(proof, major);
            if intro {
                detours += 1;
                segment_detours += usize::from(long);
            }
            if absurd {
                absurd_majors += 1;
            }
        }

        let c_size = arena.node(st.concl).tree_size;
        let c_tmax = arena.node(st.concl).term_max;
        sym_lines_tree = sym_lines_tree.saturating_add(u128::from(c_size));
        fmax = fmax.max(c_size);
        term_max = term_max.max(c_tmax);

        tree.insert(sid, t);
        n_map.insert(sid, nn);
        k_map.insert(sid, kk);
        sym_tree_map.insert(sid, stree);
    }

    let sym_arena_dag = arena.dag_symbol_count(&expr_roots);
    let bytes = crate::stream::encode_stream(arena, theory, proof, root).len();
    let formula_overflow = expr_roots.iter().any(|&e| arena.node(e).tree_size == u64::MAX);
    let overflow = formula_overflow
        || [tree[&root], n_map[&root], k_map[&root], sym_tree_map[&root], sym_lines_tree, collate]
            .contains(&u128::MAX);
    // The binder passes visit every quantifier occurrence of every formula written as a tree. On
    // a formula whose tree size has saturated they cannot finish, so wdc is reported as not
    // established rather than computed.
    let (wdc_dag, wdc_tree_depth_weight, norm_step0) = if formula_overflow {
        (false, None, None)
    } else {
        (
            check_wdc_dag(arena, proof, &order),
            compute_tree_depth_weight(arena, proof, &order),
            compute_detour_norm_step0(arena, proof, root, step_ax_idx, closure_cap),
        )
    };

    Measures {
        bytes,
        dag_lines: order.len(),
        tree_lines: tree[&root],
        lf: lf_seen.len(),
        n_tree: n_map[&root],
        n_dag,
        k_tree: k_map[&root],
        k_dag,
        r_raw,
        r,
        term_max,
        sym_lines_tree,
        sym_full_tree: sym_tree_map[&root],
        sym_arena_dag,
        fmax,
        detours,
        segment_detours,
        absurd_majors,
        non_atomic_botc,
        overflow,
        collate,
        wdc_dag,
        wdc_tree_depth_weight,
        norm_step0,
    }
}

// ---------------------------------------------------------------------------
// Design 3 (a): Esenin-Volpin 1981 `wdc` C-cycle check on DAG & tree weights
// ---------------------------------------------------------------------------

struct UnionFind {
    parent: Vec<u32>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        UnionFind {
            parent: (0..n as u32).collect(),
        }
    }
    fn add(&mut self) -> u32 {
        let id = self.parent.len() as u32;
        self.parent.push(id);
        id
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let p = self.parent[x as usize];
            self.parent[x as usize] = self.parent[p as usize];
            x = p;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[ra as usize] = rb;
        }
    }
}

/// Collect quantifier binder paths inside formula `fml` in deterministic pre-order.
fn binder_slots(arena: &Arena, fml: ExprId, uf: &mut UnionFind) -> Vec<u32> {
    let mut slots = Vec::new();
    let mut stack = vec![fml];
    while let Some(cur) = stack.pop() {
        let n = arena.node(cur);
        if matches!(n.tag, Tag::All(_) | Tag::Ex(_)) {
            slots.push(uf.add());
        }
        for &c in n.args.iter().rev() {
            if arena.is_formula(c) {
                stack.push(c);
            }
        }
    }
    slots
}

fn unify_slots(a: &[u32], b: &[u32], uf: &mut UnionFind) {
    debug_assert_eq!(a.len(), b.len());
    for (&x, &y) in a.iter().zip(b.iter()) {
        uf.union(x, y);
    }
}

fn expr_free_vars_of_step(arena: &Arena, st: &StepNode) -> HashSet<SymId> {
    let mut out: HashSet<SymId> = arena.node(st.concl).fv.iter().copied().collect();
    for &h in &st.hyps {
        out.extend(arena.node(h).fv.iter().copied());
    }
    out
}

/// Check Esenin-Volpin 1981's `wdc` condition directly on the DAG (where reusing a
/// quantified lemma across multiple sequential instantiations identifies its binder
/// slots and induces a logical-flow / arrow C-cycle, while alpha-distinct closed scopes stay separate).
fn check_wdc_dag(arena: &Arena, proof: &Proof, order: &[StepId]) -> bool {
    let mut uf = UnionFind::new(0);
    let mut fv_slots: HashMap<(StepId, SymId), u32> = HashMap::new();
    let mut concl_slots: HashMap<StepId, Vec<u32>> = HashMap::new();
    let mut hyp_slots: HashMap<(StepId, ExprId), Vec<u32>> = HashMap::new();
    let mut edges: Vec<(u32, u32, bool)> = Vec::new();

    for &sid in order {
        let st = proof.step(sid);
        for v in expr_free_vars_of_step(arena, st) {
            fv_slots.entry((sid, v)).or_insert_with(|| uf.add());
        }
        let c_slots = binder_slots(arena, st.concl, &mut uf);
        for &h in &st.hyps {
            let hs = binder_slots(arena, h, &mut uf);
            hyp_slots.insert((sid, h), hs);
        }
        for &p in &st.rule.premises() {
            for &ph in &proof.step(p).hyps {
                if let Some(cur_h) = hyp_slots.get(&(sid, ph)) {
                    unify_slots(cur_h, &hyp_slots[&(p, ph)], &mut uf);
                }
            }
            // Propagate open term variables shared between premise `p` and parent `sid`
            // (excluding the bound variable closed by `AllI` or `ExE` at `sid`).
            let closed_var = match st.rule {
                Rule::AllI { var, .. } => Some(var),
                Rule::ExE { witness_var, .. } if p != match st.rule { Rule::ExE { major, .. } => major, _ => unreachable!() } => Some(witness_var),
                _ => None,
            };
            for v in expr_free_vars_of_step(arena, proof.step(p)) {
                if Some(v) == closed_var {
                    continue;
                }
                if let (Some(&pv), Some(&sv)) = (fv_slots.get(&(p, v)), fv_slots.get(&(sid, v))) {
                    uf.union(pv, sv);
                }
            }
        }
        match st.rule {
            Rule::Assume(a) => {
                unify_slots(&c_slots, &hyp_slots[&(sid, a)], &mut uf);
            }
            Rule::ImpI { body, discharged } => {
                let b_slots = &concl_slots[&body];
                let d_len = c_slots.len() - b_slots.len();
                if let Some(dh) = hyp_slots.get(&(body, discharged)) {
                    unify_slots(&c_slots[..d_len], dh, &mut uf);
                }
                unify_slots(&c_slots[d_len..], b_slots, &mut uf);
            }
            Rule::ImpE { major, minor } => {
                let maj_s = &concl_slots[&major];
                let min_s = &concl_slots[&minor];
                unify_slots(&maj_s[..min_s.len()], min_s, &mut uf);
                unify_slots(&maj_s[min_s.len()..], &c_slots, &mut uf);
            }
            Rule::AndI { left, right } => {
                let l_s = &concl_slots[&left];
                let r_s = &concl_slots[&right];
                unify_slots(&c_slots[..l_s.len()], l_s, &mut uf);
                unify_slots(&c_slots[l_s.len()..], r_s, &mut uf);
            }
            Rule::AndEL { prem } => {
                let p_s = &concl_slots[&prem];
                unify_slots(&c_slots, &p_s[..c_slots.len()], &mut uf);
            }
            Rule::AndER { prem } => {
                let p_s = &concl_slots[&prem];
                unify_slots(&c_slots, &p_s[p_s.len() - c_slots.len()..], &mut uf);
            }
            Rule::OrIL { left, .. } => {
                let l_s = &concl_slots[&left];
                unify_slots(&c_slots[..l_s.len()], l_s, &mut uf);
            }
            Rule::OrIR { right, .. } => {
                let r_s = &concl_slots[&right];
                unify_slots(&c_slots[c_slots.len() - r_s.len()..], r_s, &mut uf);
            }
            Rule::OrE {
                major,
                left_case,
                left_hyp,
                right_case,
                right_hyp,
            } => {
                let m_s = &concl_slots[&major];
                let l_len = arena.node(left_hyp).nq as usize;
                if let Some(lh) = hyp_slots.get(&(left_case, left_hyp)) {
                    unify_slots(&m_s[..l_len], lh, &mut uf);
                }
                if let Some(rh) = hyp_slots.get(&(right_case, right_hyp)) {
                    unify_slots(&m_s[l_len..], rh, &mut uf);
                }
                unify_slots(&c_slots, &concl_slots[&left_case], &mut uf);
                unify_slots(&c_slots, &concl_slots[&right_case], &mut uf);
            }
            Rule::IffI {
                fwd,
                fwd_hyp,
                bwd,
                bwd_hyp,
            } => {
                let a_len = arena.node(fwd_hyp).nq as usize;
                if let Some(fh) = hyp_slots.get(&(fwd, fwd_hyp)) {
                    unify_slots(&c_slots[..a_len], fh, &mut uf);
                }
                unify_slots(&c_slots[a_len..], &concl_slots[&fwd], &mut uf);
                if let Some(bh) = hyp_slots.get(&(bwd, bwd_hyp)) {
                    unify_slots(&c_slots[a_len..], bh, &mut uf);
                }
                unify_slots(&c_slots[..a_len], &concl_slots[&bwd], &mut uf);
            }
            Rule::IffEL { iff, left } => {
                let i_s = &concl_slots[&iff];
                let l_s = &concl_slots[&left];
                unify_slots(&i_s[..l_s.len()], l_s, &mut uf);
                unify_slots(&i_s[l_s.len()..], &c_slots, &mut uf);
            }
            Rule::IffER { iff, right } => {
                let i_s = &concl_slots[&iff];
                let r_s = &concl_slots[&right];
                unify_slots(&i_s[..c_slots.len()], &c_slots, &mut uf);
                unify_slots(&i_s[c_slots.len()..], r_s, &mut uf);
            }
            Rule::AllI { body, var } => {
                if let Some(&v_node) = fv_slots.get(&(body, var)) {
                    uf.union(c_slots[0], v_node);
                }
                unify_slots(&c_slots[1..], &concl_slots[&body], &mut uf);
            }
            Rule::AllE { prem, term } => {
                let p_slots = &concl_slots[&prem];
                let binder_v = p_slots[0];
                unify_slots(&p_slots[1..], &c_slots, &mut uf);
                for &fv in &arena.node(term).fv {
                    let target_v = *fv_slots.entry((sid, fv)).or_insert_with(|| uf.add());
                    let strict = !matches!(arena.node(term).tag, Tag::Var(_));
                    edges.push((binder_v, target_v, strict));
                }
            }
            Rule::ExI { prem, witness, .. } => {
                let binder_v = c_slots[0];
                unify_slots(&c_slots[1..], &concl_slots[&prem], &mut uf);
                for &fv in &arena.node(witness).fv {
                    let src_v = *fv_slots.entry((sid, fv)).or_insert_with(|| uf.add());
                    let strict = !matches!(arena.node(witness).tag, Tag::Var(_));
                    edges.push((src_v, binder_v, strict));
                }
            }
            Rule::ExE {
                major,
                case_step,
                witness_var,
                case_hyp,
            } => {
                let m_s = &concl_slots[&major];
                if let Some(&w_node) = fv_slots.get(&(case_step, witness_var)) {
                    uf.union(m_s[0], w_node);
                }
                if let Some(ch) = hyp_slots.get(&(case_step, case_hyp)) {
                    unify_slots(&m_s[1..], ch, &mut uf);
                }
                unify_slots(&c_slots, &concl_slots[&case_step], &mut uf);
            }
            Rule::Axiom(_) | Rule::BotE { .. } | Rule::BotC { .. } => {}
        }
        concl_slots.insert(sid, c_slots);
    }

    let n = uf.parent.len();
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n];
    for (u, v, strict) in edges {
        let ru = uf.find(u) as usize;
        let rv = uf.find(v) as usize;
        if ru == rv && strict {
            return false;
        }
        adj[ru].push((rv, strict));
    }
    has_no_strict_cycle(&adj)
}

fn has_no_strict_cycle(adj: &[Vec<(usize, bool)>]) -> bool {
    // Iterative Tarjan SCC; a dangerous C-cycle exists iff an SCC has a strict internal edge.
    let n = adj.len();
    let mut index = 0u32;
    let mut idx = vec![u32::MAX; n];
    let mut low = vec![u32::MAX; n];
    let mut on_stack = vec![false; n];
    let mut scc_id = vec![u32::MAX; n];
    let mut tarjan_stack = Vec::new();
    let mut scc_count = 0u32;

    for start in 0..n {
        if idx[start] != u32::MAX {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        idx[start] = index;
        low[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;

        while let Some((u, ei)) = call_stack.pop() {
            if ei < adj[u].len() {
                call_stack.push((u, ei + 1));
                let (v, _) = adj[u][ei];
                if idx[v] == u32::MAX {
                    idx[v] = index;
                    low[v] = index;
                    index += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v] {
                    low[u] = low[u].min(idx[v]);
                }
            } else {
                if low[u] == idx[u] {
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc_id[w] = scc_count;
                        if w == u {
                            break;
                        }
                    }
                    scc_count += 1;
                }
                if let Some(&(parent, _)) = call_stack.last() {
                    low[parent] = low[parent].min(low[u]);
                }
            }
        }
    }

    for (u, nbrs) in adj.iter().enumerate() {
        for &(v, strict) in nbrs {
            if strict && scc_id[u] == scc_id[v] {
                return false;
            }
        }
    }
    true
}

/// Compute maximal Esenin-Volpin 1981 depth-weighted arrow chain on the unfolded
/// tree (multiset union of arrow texts without contraction), where each `AllE`
/// edge `x -> t(y)` adds `depth_y(t)` to the binder weight of `x`.
/// Returns `Some(max_weight)` when acyclic (`wdc` on tree), `None` on a strict cycle.
fn compute_tree_depth_weight(arena: &Arena, proof: &Proof, order: &[StepId]) -> Option<u64> {
    // Summary per StepId: for each binder slot in `concl` (and each free term variable),
    // track max strict depth to each free term variable and to hypothesis binder slots.
    // On first-order derivations without mutual recursion, tree unfolding is acyclic;
    // we compute exact binder weight propagation bottom-up per step!
    let mut step_var_w: HashMap<StepId, HashMap<SymId, u64>> = HashMap::new();
    let mut step_slot_w: HashMap<StepId, Vec<u64>> = HashMap::new();
    let mut hyp_slot_req: HashMap<(StepId, ExprId), Vec<u64>> = HashMap::new();
    let mut max_w = 0u64;

    for &sid in order {
        let st = proof.step(sid);
        let mut vw: HashMap<SymId, u64> = HashMap::new();
        for &p in &st.rule.premises() {
            for (&k, &v) in &step_var_w[&p] {
                let e = vw.entry(k).or_insert(0);
                *e = (*e).max(v);
            }
            for &ph in &proof.step(p).hyps {
                if st.hyps.binary_search(&ph).is_ok() {
                    if let Some(req) = hyp_slot_req.get(&(p, ph)).cloned() {
                        let entry = hyp_slot_req
                            .entry((sid, ph))
                            .or_insert_with(|| vec![0; req.len()]);
                        for (a, &b) in entry.iter_mut().zip(req.iter()) {
                            *a = (*a).max(b);
                        }
                    }
                }
            }
        }
        let n_concl_q = arena.node(st.concl).nq as usize;
        let mut sw = vec![0u64; n_concl_q];

        match st.rule {
            Rule::Assume(a) => {
                hyp_slot_req.insert((sid, a), vec![0; n_concl_q]);
            }
            Rule::ImpI { body, discharged } => {
                let b_sw = &step_slot_w[&body];
                let d_q = n_concl_q - b_sw.len();
                if let Some(req) = hyp_slot_req.get(&(body, discharged)) {
                    sw[..d_q].copy_from_slice(req);
                }
                sw[d_q..].copy_from_slice(b_sw);
            }
            Rule::ImpE { major, minor } => {
                let maj_sw = &step_slot_w[&major];
                let min_sw = &step_slot_w[&minor];
                let d_q = min_sw.len();
                // Identifying major's antecedent with minor's conclusion propagates
                // any strict weight demanded on the antecedent's binders onto minor's binders!
                let mut boost = 0u64;
                for (&demanded, &supplied) in maj_sw[..d_q].iter().zip(min_sw.iter()) {
                    boost = boost.max(demanded.saturating_add(supplied));
                }
                max_w = max_w.max(boost);
                for (dst, &src) in sw.iter_mut().zip(maj_sw[d_q..].iter()) {
                    *dst = src.saturating_add(boost);
                }
                if boost > 0 {
                    for val in vw.values_mut() {
                        *val = val.saturating_add(boost);
                    }
                    for &h in &st.hyps {
                        if let Some(req) = hyp_slot_req.get_mut(&(sid, h)) {
                            for r in req.iter_mut() {
                                *r = r.saturating_add(boost);
                            }
                        }
                    }
                }
            }
            Rule::AndI { left, right } => {
                let l_sw = &step_slot_w[&left];
                let r_sw = &step_slot_w[&right];
                sw[..l_sw.len()].copy_from_slice(l_sw);
                sw[l_sw.len()..].copy_from_slice(r_sw);
            }
            Rule::AndEL { prem } => {
                let p_sw = &step_slot_w[&prem];
                sw.copy_from_slice(&p_sw[..n_concl_q]);
            }
            Rule::AndER { prem } => {
                let p_sw = &step_slot_w[&prem];
                sw.copy_from_slice(&p_sw[p_sw.len() - n_concl_q..]);
            }
            Rule::OrIL { left, .. } => {
                let l_sw = &step_slot_w[&left];
                sw[..l_sw.len()].copy_from_slice(l_sw);
            }
            Rule::OrIR { right, .. } => {
                let r_sw = &step_slot_w[&right];
                sw[n_concl_q - r_sw.len()..].copy_from_slice(r_sw);
            }
            Rule::AllI { body, var } => {
                let var_w = vw.remove(&var).unwrap_or(0);
                sw[0] = var_w;
                sw[1..].copy_from_slice(&step_slot_w[&body]);
                max_w = max_w.max(var_w);
            }
            Rule::AllE { prem, term } => {
                let p_sw = &step_slot_w[&prem];
                let binder_w = p_sw[0];
                sw.copy_from_slice(&p_sw[1..]);
                let mut local_req = binder_w;
                for &fv in &arena.node(term).fv {
                    let d = u64::from(arena.var_depth_in_term(term, fv));
                    let cur_fv_w = vw.get(&fv).copied().unwrap_or(0);
                    let total = binder_w.saturating_add(d).max(cur_fv_w.saturating_add(d));
                    let e = vw.entry(fv).or_insert(0);
                    *e = (*e).max(total);
                    local_req = local_req.max(total);
                }
                if let Rule::Assume(h) = proof.step(prem).rule {
                    if let Some(req) = hyp_slot_req.get_mut(&(sid, h)) {
                        if !req.is_empty() {
                            req[0] = req[0].max(local_req);
                        }
                    }
                }
                max_w = max_w.max(local_req);
            }
            Rule::ExI { prem, witness, .. } => {
                let p_sw = &step_slot_w[&prem];
                sw[1..].copy_from_slice(p_sw);
                let mut wit_w = 0u64;
                for &fv in &arena.node(witness).fv {
                    let d = u64::from(arena.var_depth_in_term(witness, fv));
                    let cur_fv_w = vw.get(&fv).copied().unwrap_or(0);
                    wit_w = wit_w.max(cur_fv_w.saturating_add(d));
                }
                sw[0] = wit_w;
                max_w = max_w.max(wit_w);
            }
            Rule::ExE {
                major,
                case_step,
                witness_var,
                ..
            } => {
                let m_sw = &step_slot_w[&major];
                let c_sw = &step_slot_w[&case_step];
                let ex_w = m_sw[0];
                let w_req = vw.remove(&witness_var).unwrap_or(0);
                let boost = ex_w.saturating_add(w_req);
                max_w = max_w.max(boost);
                for (dst, &src) in sw.iter_mut().zip(c_sw.iter()) {
                    *dst = src.saturating_add(ex_w);
                }
            }
            _ => {}
        }
        for &w in &sw {
            max_w = max_w.max(w);
        }
        step_var_w.insert(sid, vw);
        step_slot_w.insert(sid, sw);
    }
    Some(max_w)
}

// ---------------------------------------------------------------------------
// Design 3 (b): Esenin-Volpin 1961 Condition II arrow-composition closure
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum EnvList<K, V> {
    Nil,
    Cons(K, V, Rc<EnvList<K, V>>),
}

impl<K: Copy + PartialEq, V: Clone> EnvList<K, V> {
    fn push(rc: &Rc<Self>, k: K, v: V) -> Rc<Self> {
        Rc::new(EnvList::Cons(k, v, Rc::clone(rc)))
    }
    fn lookup(&self, key: K) -> Option<V> {
        let mut cur = self;
        while let EnvList::Cons(k, v, rest) = cur {
            if *k == key {
                return Some(v.clone());
            }
            cur = rest;
        }
        None
    }
}

type VEnv = Rc<EnvList<SymId, ExprId>>;
type HEnv = Rc<EnvList<ExprId, ClosureVal>>;

#[derive(Clone)]
enum ClosureVal {
    Neutral,
    StepAxiom,
    Lam {
        hyp: ExprId,
        body: StepId,
        v_env: VEnv,
        h_env: HEnv,
    },
    Gen {
        var: SymId,
        body: StepId,
        v_env: VEnv,
        h_env: HEnv,
    },
    Pair(Rc<ClosureVal>, Rc<ClosureVal>),
    IffPair {
        fwd_hyp: ExprId,
        fwd: StepId,
        bwd_hyp: ExprId,
        bwd: StepId,
        v_env: VEnv,
        h_env: HEnv,
    },
}

fn apply_v_env(arena: &mut Arena, mut term: ExprId, v_env: &VEnv) -> ExprId {
    let mut cur = v_env.as_ref();
    while let EnvList::Cons(v, repl, rest) = cur {
        if let Ok(t2) = arena.subst(term, *v, *repl) {
            term = t2;
        }
        cur = rest;
    }
    term
}

/// Count distinct ground instantiation terms fed to `Step0` under call-by-name
/// detour normalisation (`ImpI`/`AllI`/`AndI`/`IffI` beta-reduction on an explicit
/// heap work-stack). Note: this measures normalisation, not Esenin-Volpin's 1961
/// p. 211 `F_p, G_p, H_p` arrow-product recurrence (implemented separately in `apparent.rs`).
fn compute_detour_norm_step0(
    arena: &mut Arena,
    proof: &Proof,
    root: StepId,
    step_ax_idx: Option<u16>,
    cap: usize,
) -> Option<usize> {
    enum Frame {
        Eval {
            sid: StepId,
            v_env: VEnv,
            h_env: HEnv,
        },
        ImpEAfterMajor {
            minor: StepId,
            v_env: VEnv,
            h_env: HEnv,
        },
        ImpEAfterMinor {
            maj_val: ClosureVal,
        },
        AllEAfterPrem {
            inst_term: ExprId,
            is_step0: bool,
        },
        AndIAfterLeft {
            right: StepId,
            v_env: VEnv,
            h_env: HEnv,
        },
        AndIAfterRight {
            left_val: ClosureVal,
        },
        AndELAfter,
        AndERAfter,
        IffELAfterIff {
            left: StepId,
            v_env: VEnv,
            h_env: HEnv,
        },
        IffELAfterLeft {
            iff_val: ClosureVal,
        },
        IffERAfterIff {
            right: StepId,
            v_env: VEnv,
            h_env: HEnv,
        },
        IffERAfterRight {
            iff_val: ClosureVal,
        },
        DiscardAndNeutral {
            remaining: Vec<StepId>,
            v_env: VEnv,
            h_env: HEnv,
        },
    }

    let mut step0_terms: HashSet<ExprId> = HashSet::new();
    let mut work: Vec<Frame> = vec![Frame::Eval {
        sid: root,
        v_env: Rc::new(EnvList::Nil),
        h_env: Rc::new(EnvList::Nil),
    }];
    let mut vals: Vec<ClosureVal> = Vec::new();
    let mut ticks = 0usize;

    while let Some(frame) = work.pop() {
        ticks += 1;
        if ticks > cap {
            return None;
        }
        match frame {
            Frame::Eval { sid, v_env, h_env } => {
                let st = proof.step(sid);
                match st.rule {
                    Rule::Assume(a) => {
                        let v = h_env.lookup(a).unwrap_or(ClosureVal::Neutral);
                        vals.push(v);
                    }
                    Rule::Axiom(idx) => {
                        if Some(idx) == step_ax_idx {
                            vals.push(ClosureVal::StepAxiom);
                        } else {
                            vals.push(ClosureVal::Neutral);
                        }
                    }
                    Rule::ImpI { body, discharged } => vals.push(ClosureVal::Lam {
                        hyp: discharged,
                        body,
                        v_env,
                        h_env,
                    }),
                    Rule::AllI { body, var } => vals.push(ClosureVal::Gen {
                        var,
                        body,
                        v_env,
                        h_env,
                    }),
                    Rule::AndI { left, right } => {
                        work.push(Frame::AndIAfterLeft {
                            right,
                            v_env: Rc::clone(&v_env),
                            h_env: Rc::clone(&h_env),
                        });
                        work.push(Frame::Eval {
                            sid: left,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::AndEL { prem } => {
                        work.push(Frame::AndELAfter);
                        work.push(Frame::Eval {
                            sid: prem,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::AndER { prem } => {
                        work.push(Frame::AndERAfter);
                        work.push(Frame::Eval {
                            sid: prem,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::IffI {
                        fwd,
                        fwd_hyp,
                        bwd,
                        bwd_hyp,
                    } => vals.push(ClosureVal::IffPair {
                        fwd_hyp,
                        fwd,
                        bwd_hyp,
                        bwd,
                        v_env,
                        h_env,
                    }),
                    Rule::IffEL { iff, left } => {
                        work.push(Frame::IffELAfterIff {
                            left,
                            v_env: Rc::clone(&v_env),
                            h_env: Rc::clone(&h_env),
                        });
                        work.push(Frame::Eval {
                            sid: iff,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::IffER { iff, right } => {
                        work.push(Frame::IffERAfterIff {
                            right,
                            v_env: Rc::clone(&v_env),
                            h_env: Rc::clone(&h_env),
                        });
                        work.push(Frame::Eval {
                            sid: iff,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::ImpE { major, minor } => {
                        work.push(Frame::ImpEAfterMajor {
                            minor,
                            v_env: Rc::clone(&v_env),
                            h_env: Rc::clone(&h_env),
                        });
                        work.push(Frame::Eval {
                            sid: major,
                            v_env,
                            h_env,
                        });
                    }
                    Rule::AllE { prem, term } => {
                        let inst_term = apply_v_env(arena, term, &v_env);
                        let is_step0 = matches!(
                            proof.step(prem).rule,
                            Rule::Axiom(idx) if Some(idx) == step_ax_idx
                        );
                        work.push(Frame::AllEAfterPrem {
                            inst_term,
                            is_step0,
                        });
                        work.push(Frame::Eval {
                            sid: prem,
                            v_env,
                            h_env,
                        });
                    }
                    _ => {
                        let mut prems = st.rule.premises();
                        if let Some(first) = prems.pop() {
                            work.push(Frame::DiscardAndNeutral {
                                remaining: prems,
                                v_env: Rc::clone(&v_env),
                                h_env: Rc::clone(&h_env),
                            });
                            work.push(Frame::Eval {
                                sid: first,
                                v_env,
                                h_env,
                            });
                        } else {
                            vals.push(ClosureVal::Neutral);
                        }
                    }
                }
            }
            Frame::ImpEAfterMajor {
                minor,
                v_env,
                h_env,
            } => {
                let maj_val = vals.pop().unwrap();
                work.push(Frame::ImpEAfterMinor { maj_val });
                work.push(Frame::Eval {
                    sid: minor,
                    v_env,
                    h_env,
                });
            }
            Frame::ImpEAfterMinor { maj_val } => {
                let min_val = vals.pop().unwrap();
                if let ClosureVal::Lam {
                    hyp,
                    body,
                    v_env,
                    h_env,
                } = maj_val
                {
                    let h_env2 = EnvList::push(&h_env, hyp, min_val);
                    work.push(Frame::Eval {
                        sid: body,
                        v_env,
                        h_env: h_env2,
                    });
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::AllEAfterPrem {
                inst_term,
                is_step0,
            } => {
                let pval = vals.pop().unwrap();
                if is_step0 || matches!(pval, ClosureVal::StepAxiom) {
                    step0_terms.insert(inst_term);
                    if step0_terms.len() > cap {
                        return None;
                    }
                }
                if let ClosureVal::Gen {
                    var,
                    body,
                    v_env,
                    h_env,
                } = pval
                {
                    let v_env2 = EnvList::push(&v_env, var, inst_term);
                    work.push(Frame::Eval {
                        sid: body,
                        v_env: v_env2,
                        h_env,
                    });
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::AndIAfterLeft {
                right,
                v_env,
                h_env,
            } => {
                let left_val = vals.pop().unwrap();
                work.push(Frame::AndIAfterRight { left_val });
                work.push(Frame::Eval {
                    sid: right,
                    v_env,
                    h_env,
                });
            }
            Frame::AndIAfterRight { left_val } => {
                let right_val = vals.pop().unwrap();
                vals.push(ClosureVal::Pair(Rc::new(left_val), Rc::new(right_val)));
            }
            Frame::AndELAfter => {
                let p = vals.pop().unwrap();
                if let ClosureVal::Pair(l, _) = p {
                    vals.push((*l).clone());
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::AndERAfter => {
                let p = vals.pop().unwrap();
                if let ClosureVal::Pair(_, r) = p {
                    vals.push((*r).clone());
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::IffELAfterIff { left, v_env, h_env } => {
                let iff_val = vals.pop().unwrap();
                work.push(Frame::IffELAfterLeft { iff_val });
                work.push(Frame::Eval {
                    sid: left,
                    v_env,
                    h_env,
                });
            }
            Frame::IffELAfterLeft { iff_val } => {
                let lval = vals.pop().unwrap();
                if let ClosureVal::IffPair {
                    fwd_hyp,
                    fwd,
                    v_env,
                    h_env,
                    ..
                } = iff_val
                {
                    let h_env2 = EnvList::push(&h_env, fwd_hyp, lval);
                    work.push(Frame::Eval {
                        sid: fwd,
                        v_env,
                        h_env: h_env2,
                    });
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::IffERAfterIff {
                right,
                v_env,
                h_env,
            } => {
                let iff_val = vals.pop().unwrap();
                work.push(Frame::IffERAfterRight { iff_val });
                work.push(Frame::Eval {
                    sid: right,
                    v_env,
                    h_env,
                });
            }
            Frame::IffERAfterRight { iff_val } => {
                let rval = vals.pop().unwrap();
                if let ClosureVal::IffPair {
                    bwd_hyp,
                    bwd,
                    v_env,
                    h_env,
                    ..
                } = iff_val
                {
                    let h_env2 = EnvList::push(&h_env, bwd_hyp, rval);
                    work.push(Frame::Eval {
                        sid: bwd,
                        v_env,
                        h_env: h_env2,
                    });
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
            Frame::DiscardAndNeutral {
                mut remaining,
                v_env,
                h_env,
            } => {
                let _ = vals.pop();
                if let Some(next) = remaining.pop() {
                    work.push(Frame::DiscardAndNeutral {
                        remaining,
                        v_env: Rc::clone(&v_env),
                        h_env: Rc::clone(&h_env),
                    });
                    work.push(Frame::Eval {
                        sid: next,
                        v_env,
                        h_env,
                    });
                } else {
                    vals.push(ClosureVal::Neutral);
                }
            }
        }
    }
    Some(step0_terms.len())
}

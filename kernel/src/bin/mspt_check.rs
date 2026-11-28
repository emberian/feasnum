//! Experiments on pure K, the traditional N route, and finite graded arithmetic.
#[path = "../mspt.rs"]
mod mspt;

mod translations {
    use super::mspt::{Env, Formula, Model, Nat, Poset, Slot, Term, Weights, K, N};
    use super::mspt::{Proof as StageProof, Rule as StageRule};
    use feasnum_kernel::arena::{Arena, ExprId, Tag};
    use feasnum_kernel::derivations::{
        refute_cuts, refute_ferrante_rackoff, refute_solovay_graph, t1_classical_theory, theta_term,
    };
    use feasnum_kernel::kernel::{reachable_postorder, Proof, Reject, Rule, StepId, Theory};
    use std::collections::BTreeMap;

    fn term(a: &Arena, id: ExprId) -> Result<Term, String> {
        use Term::*;
        let n = a.node(id);
        let arg = |i: usize| term(a, n.args[i]).map(Box::new);
        Ok(match n.tag {
            Tag::Var(v) => Var(Slot(v.0.into(), K)),
            Tag::Fn(f) if f == a.s_zero => Zero(K),
            Tag::Fn(f) if f == a.s_succ => Succ(K, arg(0)?),
            Tag::Fn(f) if f == a.s_add => Add(K, arg(0)?, arg(1)?),
            Tag::Fn(f) if f == a.s_mul => Mul(K, arg(0)?, arg(1)?),
            Tag::Fn(f) if f == a.s_exp => Exp(K, N, arg(0)?),
            _ => return Err(format!("unexpected source term {}", a.fmt_expr(id))),
        })
    }

    fn formula(a: &Arena, id: ExprId) -> Result<Formula, String> {
        use Formula::*;
        let n = a.node(id);
        let t = |i: usize| term(a, n.args[i]);
        let f = |i: usize| formula(a, n.args[i]).map(Box::new);
        Ok(match n.tag {
            Tag::Bot => Bot,
            Tag::PredF => E(K, t(0)?),
            Tag::Eq => Eq(K, t(0)?, t(1)?),
            Tag::Le => Le(K, t(0)?, t(1)?),
            Tag::Imp => Imp(f(0)?, f(1)?),
            Tag::And => And(f(0)?, f(1)?),
            Tag::Or => Or(f(0)?, f(1)?),
            Tag::Iff => {
                let (l, r) = (f(0)?, f(1)?);
                And(Box::new(Imp(l.clone(), r.clone())), Box::new(Imp(r, l)))
            }
            Tag::All(v) => All(Slot(v.0.into(), K), f(0)?),
            Tag::Ex(v) => Ex(Slot(v.0.into(), K), f(0)?),
            _ => return Err(format!("unexpected source formula {}", a.fmt_expr(id))),
        })
    }

    fn true_sequent(m: &Model, a: &Arena, hyps: &[ExprId], goal: &Formula) -> Result<bool, String> {
        let context = hyps
            .iter()
            .map(|h| formula(a, *h))
            .collect::<Result<Vec<_>, _>>()?;
        m.valid(&context, goal, &Weights::new())
    }

    fn numeral(t: &Term) -> Option<(usize, usize)> {
        match t {
            Term::Zero(s) => Some((*s, 0)),
            Term::Succ(s, v) => {
                let (inner, n) = numeral(v)?;
                (inner == *s).then_some((*s, n + 1))
            }
            _ => None,
        }
    }

    // In a concrete equality case, a pair of different numerals discharges an
    // impossible hypothesis. Ground evaluates only positive arithmetic atoms.
    fn leaf(
        p: &mut StageProof,
        g: Formula,
        hyps: &mut Vec<(Formula, usize)>,
    ) -> Result<usize, String> {
        if let Some((_, id)) = hyps.iter().find(|(h, _)| h == &g) {
            return Ok(*id);
        }
        if let Formula::Imp(a, b) = g {
            let h = p.push(StageRule::Assume((*a).clone()))?;
            hyps.push(((*a).clone(), h));
            let body = leaf(p, *b, hyps)?;
            hyps.pop();
            return p.push(StageRule::ImpI(body, *a));
        }
        for (hyp, h) in hyps.iter() {
            if let Formula::Eq(s, l, r) = hyp {
                if let (Some((a, i)), Some((b, j))) = (numeral(l), numeral(r)) {
                    if a == *s && b == *s && i != j {
                        let apart = p.push(StageRule::NumeralApart(*s, i, j))?;
                        let bot = p.push(StageRule::MP(apart, *h))?;
                        return if g == Formula::Bot {
                            Ok(bot)
                        } else {
                            p.push(StageRule::BotE(bot, g))
                        };
                    }
                }
            }
        }
        p.push(StageRule::Ground(g))
    }

    fn axiom_cases(p: &mut StageProof, g: Formula, cap: usize) -> Result<usize, String> {
        if let Formula::All(x, body) = g {
            let mut cases = Vec::new();
            for i in 0..=cap {
                let at = body.subst(x, &Term::num(x.1, i))?;
                cases.push(axiom_cases(p, at, cap)?);
            }
            p.push(StageRule::Carnap(x, *body, cases))
        } else {
            leaf(p, g, &mut Vec::new())
        }
    }

    #[derive(Default)]
    struct Prefix {
        proof: StageProof,
        source_ids: BTreeMap<StepId, usize>,
    }

    impl Prefix {
        fn append(
            &mut self,
            a: &Arena,
            src: &Proof,
            id: StepId,
            m: &Model,
            goal: &Formula,
        ) -> Result<(), String> {
            let old = |i: StepId| {
                self.source_ids
                    .get(&i)
                    .copied()
                    .ok_or_else(|| format!("missing source premise {i:?}"))
            };
            let p = &mut self.proof;
            let out = match src.step(id).rule {
                Rule::Axiom(_) => axiom_cases(
                    p,
                    goal.clone(),
                    m.cap(K).as_usize().ok_or("K horizon too large")?,
                )?,
                Rule::Assume(_) => p.push(StageRule::Assume(goal.clone()))?,
                Rule::ImpI { body, discharged } => {
                    p.push(StageRule::ImpI(old(body)?, formula(a, discharged)?))?
                }
                Rule::ImpE { major, minor } => p.push(StageRule::MP(old(major)?, old(minor)?))?,
                Rule::AllE { prem, term: tm } => {
                    let t = term(a, tm)?;
                    let guard = match &t {
                        Term::Var(x) => p.push(StageRule::VarE(*x))?,
                        _ => p.push(StageRule::Ground(Formula::E(K, t.clone())))?,
                    };
                    p.push(StageRule::AllE(old(prem)?, t, guard))?
                }
                Rule::BotC { .. } => {
                    // The graph extracts this implication from a double-negated
                    // conjunction. Its consequent already follows by designation.
                    let Formula::Imp(h, r) = goal else {
                        return Err("no constructive reductio replacement".into());
                    };
                    let Formula::E(s, Term::Var(x)) = r.as_ref() else {
                        return Err("graph reductio target changed".into());
                    };
                    if *s != x.1 {
                        return Err("definedness sort mismatch".into());
                    }
                    let ev = p.push(StageRule::VarE(*x))?;
                    p.push(StageRule::ImpI(ev, (**h).clone()))?
                }
                Rule::BotE { prem, .. } => p.push(StageRule::BotE(old(prem)?, goal.clone()))?,
                ref other => return Err(format!("unhandled strict-prefix rule {other:?}")),
            };
            if p.conclusion(out)? != goal {
                return Err("translated conclusion disagrees with source".into());
            }
            p.check(out, m, &Weights::new())?;
            self.source_ids.insert(id, out);
            Ok(())
        }
    }

    #[derive(Debug)]
    enum Failure {
        Axiom(String),
        Guard(String),
        Classical,
        Type(String),
    }

    impl std::fmt::Display for Failure {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Self::Axiom(name) => write!(f, "{name} is false at the top K event"),
                Self::Guard(term) => write!(f, "guard E_K({term}) is false"),
                Self::Classical => write!(f, "BotC uses classical reductio"),
                Self::Type(reason) => write!(f, "sort rejection: {reason}"),
            }
        }
    }

    struct Line {
        original: usize,
        reachable: usize,
        rule: String,
        failure: Failure,
    }

    impl std::fmt::Display for Line {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "source {} (reachable {}) {}: {}",
                self.original, self.reachable, self.rule, self.failure
            )
        }
    }

    #[derive(Clone, Copy)]
    enum Pass {
        Strict,
        RepairReductio,
        TypesOnly,
    }

    fn first_failure(
        a: &Arena,
        t: &Theory,
        p: &Proof,
        order: &[StepId],
        m: &Model,
        pass: Pass,
    ) -> Result<Line, String> {
        let mut prefix = Prefix::default();
        for (pos, &id) in order.iter().enumerate() {
            let line = p.step(id);
            let goal = formula(a, line.concl)?;
            let rule = match line.rule {
                Rule::Axiom(index) => {
                    format!("axiom {}", t.get_by_index(index).map_err(|e| e.0)?.0)
                }
                Rule::Assume(_) => "Assume".to_owned(),
                Rule::AllE { .. } => "AllE".to_owned(),
                Rule::ExI { .. } => "ExI".to_owned(),
                Rule::BotC { .. } => "BotC".to_owned(),
                ref other => format!("{other:?}"),
            };
            let fail = |failure| Line {
                original: id.index() + 1,
                reachable: pos + 1,
                rule: rule.clone(),
                failure,
            };
            if let Err(reason) = goal.check(m.poset()) {
                return Ok(fail(Failure::Type(reason)));
            }
            let substitution = match line.rule {
                Rule::AllE { term, .. } => Some(term),
                Rule::ExI { witness, .. } => Some(witness),
                _ => None,
            };
            if let Some(tm) = substitution {
                if let Err(reason) = Formula::E(K, term(a, tm)?).check(m.poset()) {
                    return Ok(fail(Failure::Type(reason)));
                }
            }
            if matches!(pass, Pass::TypesOnly) {
                continue;
            }
            if matches!(pass, Pass::Strict) && matches!(line.rule, Rule::BotC { .. }) {
                return Ok(fail(Failure::Classical));
            }
            let admitted = prefix.append(a, p, id, m, &goal);
            if let Some(tm) = substitution {
                let guard = Formula::E(K, term(a, tm)?);
                if !true_sequent(m, a, &line.hyps, &guard)? {
                    if admitted.is_ok() {
                        return Err("checker admitted a false guard".into());
                    }
                    return Ok(fail(Failure::Guard(a.fmt_expr(tm))));
                }
            }
            if !true_sequent(m, a, &line.hyps, &goal)? {
                if admitted.is_ok() {
                    return Err("checker admitted a false axiom".into());
                }
                if let Rule::Axiom(index) = line.rule {
                    return Ok(fail(Failure::Axiom(
                        t.get_by_index(index).map_err(|e| e.0)?.0.into(),
                    )));
                }
                return Err(format!(
                    "unexpected false conclusion of {rule} on source line {}",
                    id.index() + 1
                ));
            }
            admitted.map_err(|e| format!("strict prefix, source line {}: {e}", id.index() + 1))?;
        }
        Err("the pure-K proof reached bottom".into())
    }

    fn stage(cap: usize) -> Result<Model, String> {
        let theta = Nat::pow2(1024);
        Model::new(
            Poset::chain(2),
            vec![Nat::from(cap), theta.clone()],
            theta,
            None,
        )
    }

    pub fn run() -> Result<(), String> {
        let singleton = stage(0)?;
        let three = stage(3)?;
        type Builder = fn(&mut Arena, &Theory, &mut Proof, usize, usize) -> Result<StepId, Reject>;
        for (name, build) in [
            ("two cuts", refute_cuts as Builder),
            ("Ferrante-Rackoff", refute_ferrante_rackoff as Builder),
            ("Solovay graph", refute_solovay_graph as Builder),
        ] {
            let mut a = Arena::new();
            let theta = theta_term(&mut a, 2, 10);
            let t = t1_classical_theory(&mut a, theta).map_err(|e| e.0)?;
            let mut p = Proof::new();
            let root = build(&mut a, &t, &mut p, 2, 10).map_err(|e| e.0)?;
            if p.step(root).concl != a.bot() || !p.step(root).hyps.is_empty() {
                return Err(format!(
                    "{name}: source witness is not a closed contradiction"
                ));
            }
            let mut order = reachable_postorder(&p, root);
            order.sort_unstable();
            let strict = first_failure(&a, &t, &p, &order, &singleton, Pass::Strict)?;
            let base3 = first_failure(&a, &t, &p, &order, &three, Pass::Strict)?;
            let repaired = first_failure(&a, &t, &p, &order, &three, Pass::RepairReductio)?;
            let sorts = first_failure(&a, &t, &p, &order, &three, Pass::TypesOnly)?;
            if !matches!(&repaired.failure, Failure::Axiom(n) if n=="Step0")
                || !matches!(sorts.failure, Failure::Type(_))
            {
                return Err(format!(
                    "{name}: unexpected translation boundary at {repaired} or {sorts}"
                ));
            }
            println!("A {name} ({} reachable lines)", order.len());
            println!("  K=[0,0]  {strict}");
            println!("  K=[0,3]  {base3}");
            if matches!(base3.failure, Failure::Classical) {
                println!("  After constructive replacement  {repaired}");
            }
            println!("  First sort error  {sorts}");
        }
        let y = Term::num(K, 3);
        let one = Term::num(K, 1);
        let ksum = Term::Add(K, Box::new(y.clone()), Box::new(one));
        let pow = Term::Exp(K, N, Box::new(Term::Zero(K)));
        let ill = Term::Add(K, Box::new(y), Box::new(pow.clone()));
        let arrived = three.eval(&pow, &Env::new())?;
        if ill.sort(three.poset()).is_ok()
            || three.eval(&ksum, &Env::new())?.is_some()
            || arrived != Some(Nat::from(1usize))
        {
            return Err("pure-K shift boundary failed".into());
        }
        println!("A countermodels: K=[0,0] or [0,3], N=[0,2^1024], theta=2^1024. At x=max K, S_K(x) is undefined. At x=0, exp_KN(x)=1 in N. Even after spelling that value S_K(0) in K=[0,3], 3+_K 1 is undefined.");
        Ok(())
    }
}

/// Experiment B uses unrestricted ranges. Relativize both sorts into ordinary
/// minimal ND so every typed substitution has a separately checked guard.
mod routing {
    use feasnum_kernel::arena::{Arena, ExprId, SymId, Tag};
    use feasnum_kernel::derivations::{refute_cuts, t1_theory, theta_term};
    use feasnum_kernel::kernel::{reachable_postorder, Proof, Reject, Rule, StepId, Theory};
    use std::collections::HashMap;

    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Domain {
        K,
        N,
    }
    use Domain::{K, N};

    // Unary domain predicates are encoded with disjoint symbol names beneath
    // PredF. The source predicate F itself is eliminated by expand().
    fn domain(a: &mut Arena, d: Domain, t: ExprId) -> ExprId {
        let atom = a.func(
            match d {
                K => "K-designates",
                N => "N-designates",
            },
            vec![t],
        );
        a.pred_f(atom)
    }
    fn iota(a: &mut Arena, t: ExprId) -> ExprId {
        a.func("iota_KN", vec![t])
    }
    fn ks(a: &mut Arena, t: ExprId) -> ExprId {
        a.func("succ_K", vec![t])
    }
    fn kz(a: &mut Arena) -> ExprId {
        a.func("zero_K", vec![])
    }

    fn all(a: &mut Arena, vars: &[(Domain, SymId)], mut body: ExprId) -> ExprId {
        for &(sort, var) in vars.iter().rev() {
            let v = a.var_sym(var);
            let e = domain(a, sort, v);
            let guarded = a.imp(e, body);
            body = a.all(var, guarded);
        }
        body
    }
    fn image_body(a: &mut Arena, y: ExprId) -> (SymId, ExprId) {
        let b = a.sym("image-witness");
        let k = a.var_sym(b);
        let ek = domain(a, K, k);
        let ik = iota(a, k);
        let eq = a.eq(ik, y);
        (b, a.and(ek, eq))
    }
    fn image(a: &mut Arena, y: ExprId) -> ExprId {
        let (k, body) = image_body(a, y);
        a.ex(k, body)
    }
    fn expand(a: &mut Arena, f: ExprId) -> Result<ExprId, Reject> {
        let n = a.node(f).clone();
        match n.tag {
            Tag::PredF => Ok(image(a, n.args[0])),
            Tag::Bot | Tag::Eq => Ok(f),
            Tag::Imp => {
                let l = expand(a, n.args[0])?;
                let r = expand(a, n.args[1])?;
                Ok(a.imp(l, r))
            }
            Tag::All(v) => {
                let body = expand(a, n.args[0])?;
                Ok(all(a, &[(N, v)], body))
            }
            _ => Err(Reject("unexpected connective in two-cut proof".into())),
        }
    }

    fn theory(a: &mut Arena, source: &Theory) -> Result<Theory, Reject> {
        let mut axioms = Vec::new();
        // Closed arithmetic identities interpreted in ordinary Trad N; the
        // fifth transferred axiom is explicitly the shortness hypothesis.
        for name in ["SuccExp0", "ExpStep", "ZeroAdd", "ExpCong", "NotTheta"] {
            let f = expand(a, source.lookup(name)?.1)?;
            axioms.push((name, f));
        }
        let av = a.sym("parameter-1");
        let bv = a.sym("parameter-2");
        let cv = a.sym("parameter-3");
        let x = a.var_sym(av);
        let y = a.var_sym(bv);
        let z = a.var_sym(cv);
        let zero = kz(a);
        let nzero = a.zero();
        axioms.push(("KZero", domain(a, K, zero)));
        axioms.push(("NZero", domain(a, N, nzero)));
        let sx = ks(a, x);
        let es = domain(a, K, sx);
        axioms.push(("KSucc", all(a, &[(K, av)], es)));
        let ix = iota(a, x);
        let ei = domain(a, N, ix);
        axioms.push(("Iota", all(a, &[(K, av)], ei)));
        let iz = iota(a, zero);
        axioms.push(("IZero", a.eq(iz, nzero)));
        let isx = iota(a, sx);
        let six = a.succ(ix);
        let eq = a.eq(isx, six);
        axioms.push(("ISucc", all(a, &[(K, av)], eq)));

        for (name, value) in [("NSucc", a.succ(x)), ("NExp", a.exp(x))] {
            let e = domain(a, N, value);
            axioms.push((name, all(a, &[(N, av)], e)));
        }
        let sum = a.add(x, y);
        let e = domain(a, N, sum);
        axioms.push(("NAdd", all(a, &[(N, av), (N, bv)], e)));
        let xy = a.eq(x, y);
        let yz = a.eq(y, z);
        let xz = a.eq(x, z);
        let t = a.imp(yz, xz);
        let trans = a.imp(xy, t);
        axioms.push(("Trans", all(a, &[(N, av), (N, bv), (N, cv)], trans)));
        let sx = a.succ(x);
        let sy = a.succ(y);
        let eq = a.eq(sx, sy);
        let cong = a.imp(xy, eq);
        axioms.push(("SuccCong", all(a, &[(N, av), (N, bv)], cong)));
        Theory::new(a, axioms)
    }

    struct Replay<'a> {
        a: &'a mut Arena,
        target: Theory,
        p: Proof,
        // Only cache term guards built from the global totality axioms and
        // open variable guards. Local eigenwitness guards are passed directly.
        n_terms: HashMap<ExprId, StepId>,
    }

    impl Replay<'_> {
        fn ax(&mut self, name: &str) -> Result<StepId, Reject> {
            self.p.axiom(&self.target, name)
        }
        fn inst(&mut self, mut p: StepId, args: &[(ExprId, StepId)]) -> Result<StepId, Reject> {
            for &(t, e) in args {
                let arrow = self.p.all_e(self.a, p, t)?;
                p = self.p.imp_e(self.a, arrow, e)?;
            }
            Ok(p)
        }
        fn use_ax(&mut self, name: &str, args: &[(ExprId, StepId)]) -> Result<StepId, Reject> {
            let p = self.ax(name)?;
            self.inst(p, args)
        }
        fn guard_n(&mut self, t: ExprId) -> Result<StepId, Reject> {
            if let Some(&p) = self.n_terms.get(&t) {
                return Ok(p);
            }
            let n = self.a.node(t).clone();
            let p = match n.tag {
                Tag::Var(_) => {
                    let e = domain(self.a, N, t);
                    self.p.assume(self.a, e)?
                }
                Tag::Fn(_) if t == self.a.zero() => self.ax("NZero")?,
                Tag::Fn(f) => {
                    let name = if f == self.a.s_succ {
                        "NSucc"
                    } else if f == self.a.s_add {
                        "NAdd"
                    } else if f == self.a.s_exp {
                        "NExp"
                    } else {
                        return Err(Reject("term outside total N signature".into()));
                    };
                    let mut guards = Vec::new();
                    for c in n.args {
                        guards.push((c, self.guard_n(c)?));
                    }
                    self.use_ax(name, &guards)?
                }
                _ => return Err(Reject("N term expected".into())),
            };
            self.n_terms.insert(t, p);
            Ok(p)
        }
        fn all_n(&mut self, p: StepId, v: SymId) -> Result<StepId, Reject> {
            let t = self.a.var_sym(v);
            let e = domain(self.a, N, t);
            let body = self.p.imp_i(self.a, p, e)?;
            self.p.all_i(self.a, body, v)
        }
        fn image_i(
            &mut self,
            y: ExprId,
            k: ExprId,
            ek: StepId,
            eq: StepId,
        ) -> Result<StepId, Reject> {
            let pair = self.p.and_i(self.a, ek, eq)?;
            let (v, body) = image_body(self.a, y);
            self.p.ex_i(self.a, pair, v, body, k)
        }
        fn image_zero(&mut self) -> Result<StepId, Reject> {
            let eq = self.ax("IZero")?;
            let ek = self.ax("KZero")?;
            let k = kz(self.a);
            self.image_i(self.a.zero(), k, ek, eq)
        }
        // Unpack the image at a fresh eigenvariable. Keep K(k) and i(k)=y
        // within the existential branch; ex_e below enforces freshness.
        fn open_image(
            &mut self,
            y: ExprId,
            sk: SymId,
        ) -> Result<(StepId, ExprId, StepId, StepId), Reject> {
            let im = image(self.a, y);
            let h_im = self.p.assume(self.a, im)?;
            let k = self.a.var_sym(sk);
            let (b, body) = image_body(self.a, y);
            let instance = self.a.subst(body, b, k).map_err(Reject)?;
            let h = self.p.assume(self.a, instance)?;
            Ok((
                h_im,
                instance,
                self.p.and_el(self.a, h)?,
                self.p.and_er(self.a, h)?,
            ))
        }
        fn image_step(&mut self) -> Result<StepId, Reject> {
            let vy = self.a.sym("x"); // binder in source Step0
            let y = self.a.var_sym(vy);
            let ey = self.guard_n(y)?;
            let vk = self.a.sym("step-eigen");
            let k = self.a.var_sym(vk);
            let (h, h_case, ek, iky) = self.open_image(y, vk)?;
            let es = self.use_ax("KSucc", &[(k, ek)])?;
            let ik = iota(self.a, k);
            let eik = self.use_ax("Iota", &[(k, ek)])?;
            let sk = ks(self.a, k);
            let isk = iota(self.a, sk);
            let eisk = self.use_ax("Iota", &[(sk, es)])?;
            let hom = self.use_ax("ISucc", &[(k, ek)])?;
            let cong = self.use_ax("SuccCong", &[(ik, eik), (y, ey)])?;
            let right = self.p.imp_e(self.a, cong, iky)?;
            let sik = self.a.succ(ik);
            let sy = self.a.succ(y);
            let esik = self.use_ax("NSucc", &[(ik, eik)])?;
            let esy = self.use_ax("NSucc", &[(y, ey)])?;
            let trans = self.use_ax("Trans", &[(isk, eisk), (sik, esik), (sy, esy)])?;
            let trans = self.p.imp_e(self.a, trans, hom)?;
            let eq = self.p.imp_e(self.a, trans, right)?;
            let instance = self.image_i(sy, sk, es, eq)?;
            let out = self.p.ex_e(self.a, h, instance, vk, h_case)?;
            let imp = self.p.imp_i(self.a, out, self.p.step(h).concl)?;
            self.all_n(imp, vy)
        }
        fn image_cong(&mut self) -> Result<StepId, Reject> {
            let va = self.a.sym("a");
            let vb = self.a.sym("b");
            let a = self.a.var_sym(va);
            let b = self.a.var_sym(vb);
            let ea = self.guard_n(a)?;
            let eb = self.guard_n(b)?;
            let vk = self.a.sym("cong-eigen");
            let k = self.a.var_sym(vk);
            let (h, h_case, ek, ika) = self.open_image(a, vk)?;
            let ik = iota(self.a, k);
            let eik = self.use_ax("Iota", &[(k, ek)])?;
            let ab = self.a.eq(a, b);
            let eq_ab = self.p.assume(self.a, ab)?;
            let trans = self.use_ax("Trans", &[(ik, eik), (a, ea), (b, eb)])?;
            let trans = self.p.imp_e(self.a, trans, ika)?;
            let eq = self.p.imp_e(self.a, trans, eq_ab)?;
            let instance = self.image_i(b, k, ek, eq)?;
            let out = self.p.ex_e(self.a, h, instance, vk, h_case)?;
            let imp = self.p.imp_i(self.a, out, self.p.step(h).concl)?;
            let imp = self.p.imp_i(self.a, imp, ab)?;
            let qb = self.all_n(imp, vb)?;
            self.all_n(qb, va)
        }
    }

    fn derivation() -> Result<(usize, usize), Reject> {
        let mut a = Arena::new();
        let theta = theta_term(&mut a, 2, 10);
        let t1 = t1_theory(&mut a, theta)?;
        let mut source = Proof::new();
        let root = refute_cuts(&mut a, &t1, &mut source, 2, 10)?;
        let target = theory(&mut a, &t1)?;
        let mut r = Replay {
            a: &mut a,
            target,
            p: Proof::new(),
            n_terms: HashMap::new(),
        };
        let order = reachable_postorder(&source, root);
        let mut steps = HashMap::new();
        for &id in &order {
            let line = source.step(id);
            let out = match line.rule {
                Rule::Axiom(idx) => match t1.get_by_index(idx)?.0 {
                    "Zero0" => r.image_zero()?,
                    "Step0" => r.image_step()?,
                    "Cong0" => r.image_cong()?,
                    name => r.ax(name)?,
                },
                Rule::Assume(f) => {
                    let f = expand(r.a, f)?;
                    r.p.assume_fresh(r.a, f)?
                }
                Rule::ImpI { body, discharged } => {
                    let f = expand(r.a, discharged)?;
                    r.p.imp_i(r.a, steps[&body], f)?
                }
                Rule::ImpE { major, minor } => r.p.imp_e(r.a, steps[&major], steps[&minor])?,
                Rule::AllI { body, var } => r.all_n(steps[&body], var)?,
                Rule::AllE { prem, term } => {
                    let e = r.guard_n(term)?;
                    r.inst(steps[&prem], &[(term, e)])?
                }
                _ => return Err(Reject("unexpected rule in Solovay cut".into())),
            };
            if r.p.step(out).concl != expand(r.a, line.concl)? {
                return Err(Reject(format!(
                    "image translation changed conclusion of line {}",
                    id.index() + 1
                )));
            }
            steps.insert(id, out);
        }
        let last = steps[&root];
        if r.p.step(last).concl != r.a.bot() || !r.p.step(last).hyps.is_empty() {
            return Err(Reject("routed proof did not reach closed absurdity".into()));
        }
        Ok((order.len(), reachable_postorder(&r.p, last).len()))
    }

    fn boundary() -> Result<(), String> {
        use super::mspt::{
            ArrowText, Env, Formula as F, Model, Nat, Poset, Slot, Term as T, Weights,
        };
        use super::mspt::{K as k_sort, N as n_sort};
        let mut m = Model::new(
            Poset::chain(2),
            vec![Nat::from(3usize), Nat::pow2(1024)],
            Nat::pow2(1024),
            Some(2),
        )?;
        let small = Slot(600, k_sort);
        let large = Slot(601, k_sort);
        let witness = ArrowText::single(large, T::Succ(k_sort, Box::new(T::Var(small))));
        let weights = witness.discharge(&m, &Weights::new())?.weights;
        if weights.get(&small) != Some(&0) || weights.get(&large) != Some(&1) {
            return Err("successor witness range shift is incorrect".into());
        }
        let reidentify = ArrowText::single(small, T::Var(large));
        match witness.union(&reidentify).discharge(&m, &Weights::new()) {
            Err(e) if e.contains("dangerous C-cycle") => (),
            _ => return Err("same-range successor witness escaped wdc".into()),
        }
        let image_at = |v: Slot, y: usize| {
            let i = T::Iota(k_sort, n_sort, Box::new(T::Var(v)));
            F::Ex(v, Box::new(F::Eq(n_sort, i, T::num(n_sort, y))))
        };
        let env = Env::new();
        let s = |x: usize| T::Succ(k_sort, Box::new(T::num(k_sort, x)));
        let graded_step = F::All(
            small,
            Box::new(F::Ex(
                large,
                Box::new(F::Eq(
                    k_sort,
                    T::Var(large),
                    T::Succ(k_sort, Box::new(T::Var(small))),
                )),
            )),
        );
        if !m.holds(&graded_step, &weights, &env)?
            || !m.holds(&image_at(small, 2), &weights, &env)?
            || m.holds(&image_at(small, 3), &weights, &env)?
            || !m.holds(&image_at(large, 3), &weights, &env)?
            || m.holds(&image_at(large, 4), &weights, &env)?
            || m.holds(&F::E(k_sort, s(3)), &weights, &env)?
        {
            return Err("graded image boundary witness failed".into());
        }
        m.set_iota_limit(k_sort, n_sort, Nat::from(1usize))?;
        if !m.holds(&image_at(small, 1), &weights, &env)?
            || !m.holds(&F::E(k_sort, s(1)), &weights, &env)?
            || m.holds(&image_at(large, 2), &weights, &env)?
        {
            return Err("partial identification boundary witness failed".into());
        }
        println!("   K_0=[0,2], K_1=[0,3], N=[0,2^1024]: graded successor true; F_0(2), F_1(3) true; F_0(3), F_1(4) false. With iota defined through 1, S_K(1) exists and F_1(2) fails.");
        Ok(())
    }

    pub fn run() -> Result<(), String> {
        let (n, m) = derivation().map_err(|e| e.to_string())?;
        println!("B  Trad N + ungraded K successor + total homomorphic iota + shortness: closed absurdity; {n} source lines, {m} guarded ND lines");
        boundary()
    }
}

mod positive {
    use super::mspt::{
        Checked, Env, Formula, Model, Nat, Poset, Proof, Rule, Slot, Term, Weights, K, N,
    };

    const N1: usize = 2;
    type Result<T> = std::result::Result<T, String>;

    fn succ(t: Term) -> Term {
        Term::Succ(K, Box::new(t))
    }

    fn sum(a: Term, b: Term) -> Term {
        Term::Add(K, Box::new(a), Box::new(b))
    }

    fn and(a: Formula, b: Formula) -> Formula {
        Formula::And(Box::new(a), Box::new(b))
    }

    fn and_successors(x: Slot, y: Slot, v: Slot) -> Formula {
        and(
            Formula::Eq(K, Term::Var(y), succ(Term::Var(x))),
            Formula::Eq(K, Term::Var(v), succ(Term::Var(y))),
        )
    }

    fn successor_copy(p: &mut Proof, x: Slot, y: Slot) -> Result<usize> {
        let sx = succ(Term::Var(x));
        let guard = p.push(Rule::GradedSucc(x))?;
        let identity = p.push(Rule::Refl(guard))?;
        let is_successor = Formula::Eq(K, Term::Var(y), sx.clone());
        let witness = p.push(Rule::ExI(y, is_successor, sx, identity, guard))?;
        p.push(Rule::AllI(x, witness))
    }

    // Isles's two copies have different binders. The second AllE supplies the
    // middle edge w -> y, so the composition is visible without writing SSx.
    fn isles() -> Result<(Proof, usize, Weights)> {
        let mut p = Proof::new();
        let (x, y, w, v) = (Slot(0, K), Slot(1, K), Slot(2, K), Slot(3, K));
        let first = successor_copy(&mut p, x, y)?;
        let second = successor_copy(&mut p, w, v)?;
        let ex = p.push(Rule::VarE(x))?;
        let ey = p.push(Rule::VarE(y))?;
        let ev = p.push(Rule::VarE(v))?;
        let one = p.push(Rule::AllE(first, Term::Var(x), ex))?;
        let two = p.push(Rule::AllE(second, Term::Var(y), ey))?;
        let ay = p.push(Rule::Assume(Formula::Eq(
            K,
            Term::Var(y),
            succ(Term::Var(x)),
        )))?;
        let av = p.push(Rule::Assume(Formula::Eq(
            K,
            Term::Var(v),
            succ(Term::Var(y)),
        )))?;
        let pair = p.push(Rule::AndI(ay, av))?;
        let matrix = and_successors(x, y, v);
        let some_v = p.push(Rule::ExI(v, matrix.clone(), Term::Var(v), pair, ev))?;
        let some_y = p.push(Rule::ExI(
            y,
            Formula::Ex(v, Box::new(matrix)),
            Term::Var(y),
            some_v,
            ey,
        ))?;
        let after_v = p.push(Rule::ExE(two, v, some_y))?;
        let after_y = p.push(Rule::ExE(one, y, after_v))?;
        let root = p.push(Rule::AllI(x, after_y))?;
        Ok((p, root, Weights::new()))
    }

    // The premise at the top of each column survives discharge as a sequent
    // assumption. In particular the larger sum is guarded in monotonicity.
    fn addition() -> Result<Vec<(&'static str, Proof, usize)>> {
        let (a, b, c) = (
            Term::Var(Slot(1, K)),
            Term::Var(Slot(2, K)),
            Term::Var(Slot(3, K)),
        );
        let ab = sum(a.clone(), b.clone());
        let bc = sum(b.clone(), c.clone());
        let mut answers = Vec::new();
        for (name, lhs, rhs) in [
            (
                "K addition, commutativity",
                ab.clone(),
                sum(b.clone(), a.clone()),
            ),
            (
                "K addition, associativity",
                sum(ab, c.clone()),
                sum(a.clone(), bc.clone()),
            ),
        ] {
            let mut p = Proof::new();
            let guard = p.push(Rule::Assume(Formula::E(K, lhs)))?;
            let root = p.push(Rule::AddReorder(guard, rhs))?;
            answers.push((name, p, root));
        }
        let mut p = Proof::new();
        let lower = sum(a.clone(), c);
        let order = p.push(Rule::Assume(Formula::Le(K, a, b)))?;
        let upper_guard = p.push(Rule::Assume(Formula::E(K, bc)))?;
        let root = p.push(Rule::SumLe {
            orders: vec![order],
            guard: upper_guard,
            lower,
        })?;
        answers.push(("K addition, monotonicity", p, root));
        Ok(answers)
    }

    fn parity(base: usize, grade: usize) -> Result<(Proof, usize, Weights)> {
        let mut p = Proof::new();
        let (x, q) = (Slot(0, K), Slot(1, K));
        let double = sum(Term::Var(q), Term::Var(q));
        let even_equation = Formula::Eq(K, Term::Var(x), double.clone());
        let odd_equation = Formula::Eq(K, Term::Var(x), succ(double));
        let even = Formula::Ex(q, Box::new(even_equation.clone()));
        let odd = Formula::Ex(q, Box::new(odd_equation.clone()));
        let mut branches = Vec::new();
        for n in 0..=base + grade {
            let odd_case = n % 2 == 1;
            let numeral = Term::num(K, n);
            let half = Term::num(K, n / 2);
            let (equation, other) = if odd_case {
                (&odd_equation, &even)
            } else {
                (&even_equation, &odd)
            };
            let matrix = equation.subst(x, &numeral)?;
            let eq = p.push(Rule::Ground(matrix.subst(q, &half)?))?;
            let e = p.push(Rule::Ground(Formula::E(K, half.clone())))?;
            let witness = p.push(Rule::ExI(q, matrix, half, eq, e))?;
            branches.push(p.push(Rule::OrI(witness, other.subst(x, &numeral)?, odd_case))?);
        }
        let root = p.push(Rule::Carnap(
            x,
            Formula::Or(Box::new(even), Box::new(odd)),
            branches,
        ))?;
        let mut weights = Weights::new();
        weights.insert(x, grade);
        Ok((p, root, weights))
    }

    fn cross(limit: usize) -> Result<(Proof, usize)> {
        let mut p = Proof::new();
        let slot = Slot(0, K);
        let x = Term::Var(slot);
        let power = Term::Exp(K, N, Box::new(x.clone()));
        let included = Term::Iota(K, N, Box::new(x));
        let next = Term::Succ(N, Box::new(included));
        let lift = Term::Iota(N, N1, Box::new(power.clone()));
        let tower = Term::Exp(N1, N1, Box::new(lift));
        let arrived = Formula::E(N, power.clone());
        let larger = Formula::Le(N, next, power);
        let iterated = Formula::E(N1, tower);
        let mut cases = Vec::new();
        for n in 0..=limit {
            let input = Term::num(K, n);
            let e = p.push(Rule::Ground(arrived.subst(slot, &input)?))?;
            let lt = p.push(Rule::Ground(larger.subst(slot, &input)?))?;
            let two = p.push(Rule::Ground(iterated.subst(slot, &input)?))?;
            let pair = p.push(Rule::AndI(lt, two))?;
            cases.push(p.push(Rule::AndI(e, pair))?);
        }
        let root = p.push(Rule::Carnap(
            slot,
            and(arrived, and(larger, iterated)),
            cases,
        ))?;
        Ok((p, root))
    }

    fn stage(base: usize, cap: usize) -> Result<Model> {
        Model::new(
            Poset::chain(3),
            vec![Nat::from(cap), Nat::pow2(1024), Nat::pow2(2048)],
            Nat::pow2(1024),
            Some(base),
        )
    }

    fn costs(
        label: &str,
        p: &Proof,
        root: usize,
        weights: &Weights,
        base: usize,
        sufficient: usize,
    ) -> Result<Checked> {
        // Exhaust all smaller permissible K horizons, keeping the certificate,
        // base, explicit grades, theta and both long horizons fixed.
        let checked = p.check(root, &stage(base, sufficient)?, weights)?;
        for cap in base..sufficient {
            if p.check(root, &stage(base, cap)?, weights).is_ok() {
                return Err(format!("{label}: certificate already fits K cap {cap}"));
            }
        }
        let mut minimum = sufficient;
        'horizons: for cap in 0..sufficient {
            for candidate_base in 0..=cap {
                if p.check(root, &stage(candidate_base, cap)?, weights).is_ok() {
                    minimum = cap;
                    break 'horizons;
                }
            }
        }
        println!(
            "{label}: {} lines, max w = {}, minimum M_K = {} at base {} ({} over all bases)",
            checked.lines, checked.max_w, sufficient, base, minimum
        );
        Ok(checked)
    }

    pub(super) fn run() -> Result<()> {
        println!("C. Graded arithmetic");
        let (p, root, weights) = isles()?;
        let checked = costs("Isles 4, two successors", &p, root, &weights, 3, 5)?;
        let (x, y, v) = (Slot(0, K), Slot(1, K), Slot(3, K));
        let some_v = Formula::Ex(v, Box::new(and_successors(x, y, v)));
        let theorem = Formula::All(x, Box::new(Formula::Ex(y, Box::new(some_v))));
        if !checked.hypotheses.is_empty()
            || p.conclusion(root)? != &theorem
            || !p
                .arrow_text(root)?
                .contains_composite(v, &succ(succ(Term::Var(x))))
        {
            return Err(
                "Isles proof lost its conclusion, discharge, or twice-successor arrow".into(),
            );
        }
        for (number, expected) in [0, 1, 1, 2].into_iter().enumerate() {
            if checked.weights.get(&Slot(number, K)).copied().unwrap_or(0) != expected {
                return Err("unexpected Isles slot weight".into());
            }
        }
        for (name, p, root) in addition()? {
            costs(name, &p, root, &Weights::new(), 3, 3)?;
        }
        let (p, root, weights) = parity(4, 4)?;
        costs("parity on K_4", &p, root, &weights, 4, 8)?;
        let (p, root) = cross(11)?;
        costs(
            "K < N0 < N1, power, strict order and tower",
            &p,
            root,
            &Weights::new(),
            11,
            11,
        )?;
        let input = Term::num(K, 11);
        let first = Term::Exp(K, N, Box::new(input));
        let at_n0 = Term::Exp(N, N, Box::new(first.clone()));
        let at_n1 = Term::Exp(N1, N1, Box::new(Term::Iota(N, N1, Box::new(first))));
        let model = stage(11, 11)?;
        if model.eval(&at_n0, &Env::new())?.is_some()
            || model.eval(&at_n1, &Env::new())? != Some(Nat::pow2(2048))
        {
            return Err("tower failed to distinguish the two long series".into());
        }
        let slot = Slot(0, K);
        let all_powers = Formula::All(
            slot,
            Box::new(Formula::E(N, Term::Exp(K, N, Box::new(Term::Var(slot))))),
        );
        let insufficient = stage(1025, 1025)?;
        if insufficient.holds(&all_powers, &Weights::new(), &Env::new())? {
            return Err("shortness alone licensed a power beyond N0".into());
        }
        Ok(())
    }
}

// All refutations here pair a specific rejected certificate with a finite
// interpretation of the missing obligation. Unexpected acceptance is fatal.
mod teeth {
    use super::mspt::*;
    type Result<T> = std::result::Result<T, String>;

    fn stage(base: Option<usize>, cap: usize) -> Result<Model> {
        let theta = Nat::pow2(1024);
        Model::new(
            Poset::chain(2),
            vec![Nat::from(cap), theta.clone()],
            theta,
            base,
        )
    }

    fn rejected<T>(attempt: Result<T>, expected: &str) -> Result<String> {
        match attempt {
            Err(e) if e.contains(expected) => Ok(e),
            Err(e) => Err(format!("unexpected rejection: {e}")),
            Ok(_) => Err(format!("accepted certificate despite {expected}")),
        }
    }
    fn require(condition: bool, message: &str) -> Result<()> {
        if condition {
            Ok(())
        } else {
            Err(message.into())
        }
    }
    fn succ(t: Term) -> Term {
        Term::Succ(K, Box::new(t))
    }
    fn power(t: Term, source: Sort) -> Term {
        Term::Exp(source, N, Box::new(t))
    }

    fn guards() -> Result<()> {
        let m = stage(None, 3)?;
        let w = Weights::new();
        let env = Env::new();
        let x = Slot(0, K);
        let t = Term::num(K, 4);
        let a = Formula::E(K, Term::Var(x));
        let mut p = Proof::new();
        let v = p.push(Rule::VarE(x))?;
        let universal = p.push(Rule::AllI(x, v))?;
        let zero = p.push(Rule::Ground(Formula::E(K, Term::Zero(K))))?;
        let message = rejected(p.push(Rule::AllE(universal, t.clone(), zero)), "proof of E")?;
        rejected(
            p.push(Rule::ExI(
                x,
                p.conclusion(zero)?.clone(),
                t.clone(),
                zero,
                zero,
            )),
            "proof of E",
        )?;
        let fake = p.push(Rule::Ground(Formula::E(K, t.clone())))?;
        let bogus = p.push(Rule::AllE(universal, t.clone(), fake))?;
        rejected(p.check(bogus, &m, &w), "false")?;
        require(
            m.holds(p.conclusion(universal)?, &w, &env)? && !m.holds(&a.subst(x, &t)?, &w, &env)?,
            "missing AllE countermodel",
        )?;
        println!("teeth AllE: {message}. In K=[0,3], every variable designates and S(3) does not. ExI rejects the same false guard.");
        Ok(())
    }

    fn degree() -> Result<()> {
        let m = stage(Some(2), 4)?;
        let w = Weights::new();
        let x = Slot(0, K);
        let out = Slot(1, K);
        let mutant = Term::Exp(K, K, Box::new(Term::Var(x)));
        rejected(mutant.sort(m.poset()), "exponentiation")?;
        let err = rejected(
            ArrowText::single(out, mutant).discharge(&m, &w),
            "degree exceeds one",
        )?;
        let env = Env::from([(x, Nat::from(2))]);
        require(
            m.eval(&power(Term::Var(x), K), &env)? == Some(Nat::from(4)),
            "incorrect value for degree witness",
        )?;
        for binary in [Term::Add, Term::Mul] {
            let t = binary(K, Box::new(Term::Var(x)), Box::new(Term::Var(x)));
            rejected(
                ArrowText::single(out, t).discharge(&m, &w),
                "degree exceeds one",
            )?;
        }
        println!("teeth exp_K: {err}. In K=[0,4], the proposed output 4 for input 2 exceeds the one-step range [0,3].");
        Ok(())
    }

    fn contraction() -> Result<()> {
        // The minor uses u -> b to instantiate a graded successor theorem.
        // The major contributes a harmless u -> 0 and a *different* b -> v.
        // A map retaining a single RHS per slot can erase u -> b at this MP.
        let m = stage(Some(1), 2)?;
        let (u, v, b) = (Slot(0, K), Slot(1, K), Slot(2, K));
        let w = Weights::new();
        let mut p = Proof::new();
        let su = succ(Term::Var(u));
        let e = p.push(Rule::GradedSucc(u))?;
        let refl = p.push(Rule::Refl(e))?;
        let body = Formula::Eq(K, Term::Var(v), su.clone());
        let ex = p.push(Rule::ExI(v, body, su.clone(), refl, e))?;
        let all = p.push(Rule::AllI(u, ex))?;
        let eb = p.push(Rule::VarE(b))?;
        let at_b = p.push(Rule::AllE(all, Term::Var(b), eb))?;
        let minor = p.push(Rule::AllI(b, at_b))?;
        let goal = p.conclusion(minor)?.clone();
        let h = p.push(Rule::Assume(goal.clone()))?;
        let id = p.push(Rule::ImpI(h, goal.clone()))?;
        let ab = p.push(Rule::AllI(b, id))?;
        let au = p.push(Rule::AllI(u, ab))?;
        let zero = p.push(Rule::Ground(Formula::E(K, Term::Zero(K))))?;
        let mid = p.push(Rule::AllE(au, Term::Zero(K), zero))?;
        let ev = p.push(Rule::VarE(v))?;
        let major = p.push(Rule::AllE(mid, Term::Var(v), ev))?;
        let minor_cost = p.check(minor, &m, &w)?;
        p.check(major, &m, &w)?;
        let root = p.push(Rule::MP(major, minor))?;
        let err = rejected(p.check(root, &m, &w), "dangerous C-cycle")?;

        let corrupted = p.arrow_text(major)?.union(&ArrowText::single(v, su));
        let false_grades = corrupted.discharge(&m, &w)?.weights;
        require(
            !m.holds(&goal, &false_grades, &Env::new())?,
            "lossy join failed to expose endpoint",
        )?;
        let twice = p.push(Rule::AndI(minor, minor))?;
        let cost = p.check(twice, &m, &w)?;
        require(
            cost.arrows == minor_cost.arrows.add(&minor_cost.arrows)
                && p.arrow_text(twice)?
                    .generator_multiplicity(u, &Term::Var(b))
                    == Nat::from(2),
            "arrow copies contracted",
        )?;
        require(
            p.arrow_text(root)?
                .contains_composite(v, &succ(Term::Var(v))),
            "composite self-dependency missing",
        )?;
        println!("teeth contraction: {err}. Erasing u -> b at MP gives b and v the same [0,2] range. For b=2 there is no v=S(b). Identical uses retain multiplicity two.");
        Ok(())
    }

    fn extension() -> Result<()> {
        let m = stage(Some(1), 2)?;
        let (a, b) = (Slot(0, K), Slot(1, K));
        let w = Weights::from([(b, 1)]);
        let body = Formula::Le(K, Term::Var(a), Term::num(K, 1));
        let mut p = Proof::new();
        let mut cases = Vec::new();
        for n in 0..=1 {
            cases.push(p.push(Rule::Ground(body.subst(a, &Term::num(K, n))?))?);
        }
        let small = p.push(Rule::Carnap(a, body, cases))?;
        p.check(small, &m, &w)?;
        let e = p.push(Rule::VarE(b))?;
        let inst = p.push(Rule::AllE(small, Term::Var(b), e))?;
        let large = p.push(Rule::AllI(b, inst))?;
        require(
            !m.holds(p.conclusion(large)?, &w, &Env::new())?,
            "missing range-extension countermodel",
        )?;
        let err = rejected(p.check(large, &m, &w), "cover the final range")?;
        println!("teeth Ext: {err}. All x <= 1 on [0,1]; x=2 falsifies its extension to [0,2].");
        Ok(())
    }

    pub(super) fn axioms() -> Result<()> {
        let x = Slot(0, K);
        let theta = power(power(Term::num(N, 10), N), N);
        for (base, cap) in [(None, 0), (None, 3), (Some(2), 3)] {
            let m = stage(base, cap)?;
            let w = Weights::new();
            let env = Env::new();
            let mut p = Proof::new();
            let short = p.push(Rule::Short(x, theta.clone()))?;
            let zero = p.push(Rule::Ground(Formula::E(K, Term::Zero(K))))?;
            let root = p.push(Rule::AndI(short, zero))?;
            require(
                p.check(root, &m, &w)?.hypotheses.is_empty(),
                "unclosed shortness certificate",
            )?;
            // Exhaust the finite K operation tables against the integer definitions.
            for i in 0..=cap {
                let a = Term::num(K, i);
                let next = (i < cap).then(|| Nat::from(i + 1));
                require(m.eval(&succ(a.clone()), &env)? == next, "successor table")?;
                require(
                    m.eval(&Term::Iota(K, N, Box::new(a.clone())), &env)? == Some(Nat::from(i)),
                    "inclusion table",
                )?;
                require(
                    m.eval(&power(a.clone(), K), &env)? == Some(Nat::pow2(i)),
                    "cross-power table",
                )?;
                for j in 0..=cap {
                    let b = Term::num(K, j);
                    for (n, t) in [
                        (
                            i + j,
                            Term::Add(K, Box::new(a.clone()), Box::new(b.clone())),
                        ),
                        (
                            i * j,
                            Term::Mul(K, Box::new(a.clone()), Box::new(b.clone())),
                        ),
                    ] {
                        require(
                            m.eval(&t, &env)? == (n <= cap).then(|| Nat::from(n)),
                            "partial binary table",
                        )?;
                    }
                    require(
                        m.holds(&Formula::Eq(K, a.clone(), b), &w, &env)? == (i == j),
                        "strict equality table",
                    )?;
                }
            }
        }
        Ok(())
    }

    fn strictness() -> Result<()> {
        let m = stage(Some(2), 4)?;
        let w = Weights::new();
        let (x, y) = (Term::Var(Slot(0, K)), Term::Var(Slot(1, K)));
        let mut p = Proof::new();
        for t in [succ(x.clone()), Term::Add(K, Box::new(x), Box::new(y))] {
            let e = p.push(Rule::Assume(Formula::E(K, t.clone())))?;
            let refl = p.push(Rule::Refl(e))?;
            let both = p.push(Rule::EqStrict(refl))?;
            let right = p.push(Rule::AndE(both, true))?;
            let children = p.push(Rule::Subterms(right))?;
            require(
                p.check(children, &m, &w)?.hypotheses == [Formula::E(K, t)],
                "strictness lost hypothesis",
            )?;
        }
        // Strict equality transports designation of the numeral. The two
        // directions of this equality give independent disjunction cases.
        let hole = Slot(4, K);
        let one = Term::num(K, 1);
        let a = Term::Var(Slot(5, K));
        let left = Formula::Eq(K, one.clone(), a.clone());
        let right = Formula::Eq(K, a.clone(), one.clone());
        let one_defined = p.push(Rule::Ground(Formula::E(K, one)))?;
        let h_l = p.push(Rule::Assume(left.clone()))?;
        let transport = p.push(Rule::EqSubst {
            equality: h_l,
            premise: one_defined,
            hole,
            context: Formula::E(K, Term::Var(hole)),
        })?;
        let l = p.push(Rule::ImpI(transport, left.clone()))?;
        let h_r = p.push(Rule::Assume(right.clone()))?;
        let strict = p.push(Rule::EqStrict(h_r))?;
        let first = p.push(Rule::AndE(strict, false))?;
        let r = p.push(Rule::ImpI(first, right.clone()))?;
        let disjunction = Formula::Or(Box::new(left), Box::new(right));
        let disj = p.push(Rule::Assume(disjunction.clone()))?;
        let designation = p.push(Rule::OrE(disj, l, r))?;
        require(
            p.conclusion(designation)? == &Formula::E(K, a)
                && p.check(designation, &m, &w)?.hypotheses == [disjunction],
            "strict equality case analysis",
        )?;
        let mut m = m;
        let a = Slot(2, N);
        let b = Slot(3, N);
        m.set_long_range(a, Nat::from(1))?;
        m.set_long_range(b, Nat::from(2))?;
        rejected(
            ArrowText::single(a, Term::Var(b)).discharge(&m, &w),
            "excludes witness",
        )?;
        let captured = Formula::Ex(b, Box::new(Formula::Eq(N, Term::Var(a), Term::Var(b))));
        rejected(captured.subst(a, &Term::Var(b)), "captures")?;
        Ok(())
    }

    pub(super) fn run() -> Result<()> {
        guards()?;
        degree()?;
        contraction()?;
        extension()?;
        strictness()?;
        super::model_teeth()
    }
}
fn model_teeth() -> Result<(), String> {
    use mspt::{Env, Formula, Model, Nat, Poset, Slot, Term, Weights, K, N};
    let limb = Nat::from(u32::MAX as usize);
    if limb.mul(&limb).add(&limb).add(&limb).add(&Nat::from(1)) != Nat::pow2(64) {
        return Err("incorrect carry across a base-2^32 product".into());
    }
    let theta = Nat::pow2(1024);
    let poset = Poset::new(3, &[(K, N), (K, 2)])?;
    let model = Model::new(
        poset,
        vec![Nat::from(3), theta.clone(), theta.clone()],
        theta,
        Some(1),
    )?;
    if Term::Iota(N, 2, Box::new(Term::Zero(N)))
        .sort(model.poset())
        .is_ok()
    {
        return Err("accepted an inclusion between incomparable series".into());
    }
    let w = Weights::new();
    let x = Slot(20, K);
    let env = Env::from([(x, Nat::from(2))]);
    if model.eval(&Term::Var(x), &env)? != Some(Nat::from(2))
        || model.holds(&Formula::E(K, Term::Var(x)), &w, &env).is_ok()
    {
        return Err("confusion between ambient designation and the graded slot range".into());
    }
    let e = Env::new();
    let outside = Term::num(K, 4);
    let product = Term::Mul(K, Box::new(Term::Zero(K)), Box::new(outside.clone()));
    if model.holds(&Formula::Eq(K, outside.clone(), outside), &w, &e)?
        || model.holds(&Formula::E(K, product), &w, &e)?
    {
        return Err("strict atom accepted an undefined operand".into());
    }
    let y = Slot(21, N);
    let step = Formula::All(
        y,
        Box::new(Formula::E(N, Term::Succ(N, Box::new(Term::Var(y))))),
    );
    if model.holds(&step, &w, &e)? {
        return Err("successor was total at a finite long-series endpoint".into());
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let teeth = match (args.next().as_deref(), args.next()) {
        (None, None) => false,
        (Some("--teeth"), None) => true,
        (Some("--help" | "-h"), None) => {
            println!("mspt_check [--teeth]\nRun the three MSPT experiments. --teeth also checks rejected rule mutations.");
            return Ok(());
        }
        _ => return Err("usage: mspt_check [--teeth]".into()),
    };
    teeth::axioms()?;
    translations::run()?;
    routing::run()?;
    positive::run()?;
    if teeth {
        teeth::run()?
    }
    Ok(())
}

fn main() {
    if let Err(message) = run() {
        eprintln!("mspt_check: {message}");
        std::process::exit(1);
    }
}

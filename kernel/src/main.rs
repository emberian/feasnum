use feasnum_kernel::arena::Arena;
use feasnum_kernel::derivations::{
    check_kreisel_failures, exp2_add_tree, refute_boolos_chain, refute_carbone_squaring,
    refute_cuts, refute_dag_doubling, refute_direct, refute_ferrante_rackoff, refute_lemma_s8,
    refute_solovay_graph, refute_unfolded, t1_classical_theory, t1_theory, t2_theory, theta_term,
};
use feasnum_kernel::kernel::{fits, measure, Measures, Proof, Reject, StepId, Theory};
use feasnum_kernel::stream::{encode_stream, verify_stream};

fn check_closed_bot(arena: &Arena, proof: &Proof, root: StepId) -> Result<(), Reject> {
    let st = proof.step(root);
    if !st.hyps.is_empty() {
        return Err(Reject("derivation has undischarged hypotheses".into()));
    }
    if st.concl != arena.bot() {
        return Err(Reject("derivation does not conclude bot".into()));
    }
    Ok(())
}

fn run_teeth() -> Result<(), String> {
    let mut a = Arena::new();
    let th = theta_term(&mut a, 1, 4);
    let t = t1_classical_theory(&mut a, th).unwrap();

    let must_reject = |label: &str, res: Result<(), Reject>| -> Result<(), String> {
        match res {
            Err(e) => {
                println!("rejected  {label:<48} ({e})");
                Ok(())
            }
            Ok(()) => Err(format!("ACCEPTED invalid derivation: {label}")),
        }
    };

    // 1. Detach with wrong minor premise
    must_reject("detach with wrong minor premise", {
        let mut p = Proof::new();
        let z = a.zero();
        let s0 = a.succ(z);
        let st = p.axiom(&t, "Step0").unwrap();
        let st_s0 = p.all_e(&mut a, st, s0).unwrap();
        let z0 = p.axiom(&t, "Zero0").unwrap();
        p.imp_e(&a, st_s0, z0).map(|_| ())
    })?;

    // 2. Generalise over variable free in hypothesis
    must_reject("generalise over variable free in hypothesis", {
        let mut p = Proof::new();
        let sx = a.sym("x");
        let x = a.var_sym(sx);
        let fx = a.pred_f(x);
        let h = p.assume(&a, fx).unwrap();
        p.all_i(&mut a, h, sx).map(|_| ())
    })?;

    // 3. Instantiate with variable capture
    must_reject("instantiate with variable capture", {
        let mut p = Proof::new();
        let sx = a.sym("x");
        let sy = a.sym("y");
        let x = a.var_sym(sx);
        let y = a.var_sym(sy);
        let eq = a.eq(x, y);
        let h = p.assume(&a, eq).unwrap();
        let imp = p.imp_i(&mut a, h, eq).unwrap();
        let ay = p.all_i(&mut a, imp, sy).unwrap();
        let ax = p.all_i(&mut a, ay, sx).unwrap();
        p.all_e(&mut a, ax, y).map(|_| ())
    })?;

    // 4. Missing axiom
    must_reject("use an axiom not in the theory", {
        let mut p = Proof::new();
        p.axiom(&t, "Induction").map(|_| ())
    })?;

    // 5. One successor step short
    must_reject("refute with one successor step missing", {
        let mut a4 = Arena::new();
        let th4 = theta_term(&mut a4, 0, 4);
        let t4 = t1_theory(&mut a4, th4).unwrap();
        let mut p = Proof::new();
        let mut cur = p.axiom(&t4, "Zero0").unwrap();
        let st = p.axiom(&t4, "Step0").unwrap();
        let mut tm = a4.zero();
        for _ in 0..3 {
            let s = p.all_e(&mut a4, st, tm).unwrap();
            cur = p.imp_e(&a4, s, cur).unwrap();
            tm = a4.succ(tm);
        }
        let nth = p.axiom(&t4, "NotTheta").unwrap();
        p.imp_e(&a4, nth, cur).map(|_| ())
    })?;

    // 6. Undischarged hypothesis rejected as closed refutation
    must_reject("count derivation with undischarged hypothesis", {
        let mut a1 = Arena::new();
        let s0 = a1.numeral(1);
        let t1 = t1_theory(&mut a1, s0).unwrap();
        let mut p = Proof::new();
        let fs0 = a1.pred_f(s0);
        let h = p.assume(&a1, fs0).unwrap();
        let nth = p.axiom(&t1, "NotTheta").unwrap();
        let r = p.imp_e(&a1, nth, h).unwrap();
        check_closed_bot(&a1, &p, r)
    })?;

    // 7. Stream budget overflow & stream corruption rejected by Design 1 verifier
    let mut a8 = Arena::new();
    let th8 = theta_term(&mut a8, 0, 8);
    let t8 = t1_theory(&mut a8, th8).unwrap();
    let mut p8 = Proof::new();
    let r8 = refute_lemma_s8(&mut a8, &t8, &mut p8).unwrap();
    let bytes = encode_stream(&a8, &t8, &p8, r8);

    must_reject("stream exceeding byte budget", {
        verify_stream(&bytes, Some(bytes.len() - 1), |ar| {
            let th = theta_term(ar, 0, 8);
            t1_theory(ar, th)
        })
        .map(|_| ())
    })?;

    let mut corrupted = bytes.clone();
    let last = corrupted.len() - 1;
    corrupted[last] ^= 0x03;
    must_reject("corrupted binary proof stream", {
        verify_stream(&corrupted, None, |ar| {
            let th = theta_term(ar, 0, 8);
            t1_theory(ar, th)
        })
        .map(|_| ())
    })?;

    // 8. Non-atomic BotC flagged as non-normal (`is_normal() == false`)
    {
        let mut ac = Arena::new();
        let th2 = theta_term(&mut ac, 1, 1);
        let tc = t1_classical_theory(&mut ac, th2).unwrap();
        let mut pc = Proof::new();
        let rc = refute_solovay_graph(&mut ac, &tc, &mut pc, 1, 1).unwrap();
        let mc = measure(&mut ac, &tc, &pc, rc, "Step0", 1000);
        assert!(
            !mc.is_normal() && mc.non_atomic_botc > 0,
            "Solovay graph uses non-atomic BotC and must not be marked normal"
        );
        println!(
            "verified  non-atomic BotC flagged non-normal           (non_atomic_botc={})",
            mc.non_atomic_botc
        );
    }

    // 9. 64-bit diamond formula tree-size saturation check (cannot wrap around modulo 2^64!)
    {
        let mut ad = Arena::new();
        let z = ad.zero();
        let mut f = ad.pred_f(z);
        for _ in 0..80 {
            f = ad.imp(f, f);
        }
        assert_eq!(
            ad.node(f).tree_size,
            u64::MAX,
            "80-deep formula diamond must saturate u64::MAX instead of wrapping!"
        );
        println!("verified  80-deep formula diamond saturates u64::MAX   (no wrap-around)");
    }

    // 10. Conjunction-projection wdc cycle & ExI witness tree-weight checks (Wave-2 critic probe)
    {
        let mut ap = Arena::new();
        let tp = Theory::new(&ap, vec![]).unwrap();
        let mut pp = Proof::new();
        let v = ap.sym("x");
        let u = ap.sym("y");
        let x = ap.var_sym(v);
        let y = ap.var_sym(u);
        let sx = ap.succ(x);
        let fx = ap.pred_f(x);
        let fsx = ap.pred_f(sx);
        let fy = ap.pred_f(y);
        let prem = pp.assume(&ap, fsx).unwrap();
        let ex = pp.ex_i(&mut ap, prem, u, fy, sx).unwrap();
        let cond = pp.imp_i(&mut ap, ex, fsx).unwrap();
        let closed = pp.all_i(&mut ap, cond, v).unwrap();
        let mex = measure(&mut ap, &tp, &pp, closed, "unused", 10);
        assert_eq!(
            mex.wdc_tree_depth_weight,
            Some(1),
            "ExI witness S(x) must record depth weight 1"
        );

        let all = ap.all(v, fx);
        let body = ap.imp(fsx, fx);
        let downward = ap.all(v, body);
        let h = pp.assume(&ap, all).unwrap();
        let d = pp.assume(&ap, downward).unwrap();
        let inst = pp.all_e(&mut ap, h, sx).unwrap();
        let back = pp.all_e(&mut ap, d, x).unwrap();
        let lowered = pp.imp_e(&ap, back, inst).unwrap();
        let gen = pp.all_i(&mut ap, lowered, v).unwrap();
        let lemma = pp.imp_i(&mut ap, gen, all).unwrap();
        let pair = pp.and_i(&mut ap, lemma, d).unwrap();
        let projected = pp.and_el(&ap, pair).unwrap();
        for (lbl, lem_sid) in [("direct", lemma), ("projected", projected)] {
            let first = pp.imp_e(&ap, lem_sid, h).unwrap();
            let second = pp.imp_e(&ap, lem_sid, first).unwrap();
            let r1 = pp.imp_i(&mut ap, second, all).unwrap();
            let root = pp.imp_i(&mut ap, r1, downward).unwrap();
            let mp_res = measure(&mut ap, &tp, &pp, root, "unused", 10);
            assert!(
                !mp_res.wdc_dag,
                "{lbl} twice-used shifting lemma must be rejected by wdc_dag"
            );
        }
        println!("verified  conjunction-projection wdc cycle & ExI weight (critic probe caught)");
    }

    // 11. A maximal segment through a vacuous ExE: no elimination has an introduction as its
    //     immediate major premise, yet the derivation is not normal.
    {
        let mut ar = Arena::new();
        let te = Theory::new(&ar, vec![]).unwrap();
        let mut p = Proof::new();
        let sx = ar.sym("x");
        let sw = ar.sym("w");
        let x = ar.var_sym(sx);
        let w = ar.var_sym(sw);
        let z = ar.zero();
        let fx = ar.pred_f(x);
        let fw = ar.pred_f(w);
        let b = ar.pred_f(z);
        let h = ar.ex(sx, fx);
        let hb = p.assume(&ar, b).unwrap();
        let id = p.imp_i(&mut ar, hb, b).unwrap();
        let hh = p.assume(&ar, h).unwrap();
        let carried = p.ex_e(&mut ar, hh, id, sw, fw).unwrap();
        let used = p.imp_e(&ar, carried, hb).unwrap();
        let d1 = p.imp_i(&mut ar, used, b).unwrap();
        let root = p.imp_i(&mut ar, d1, h).unwrap();
        assert!(p.step(root).hyps.is_empty());
        let m = measure(&mut ar, &te, &p, root, "unused", 10);
        assert!(
            matches!(p.step(carried).rule, feasnum_kernel::kernel::Rule::ExE { .. })
                && m.detours == 1
                && m.segment_detours == 1
                && !m.is_normal(),
            "ImpI carried through ExE and then eliminated must be reported non-normal"
        );
        println!(
            "verified  maximal segment through vacuous ExE non-normal (detours={}, of which through ExE/OrE={})",
            m.detours, m.segment_detours
        );

        // BotE conclusion used as a major premise is a pending permutation, not a normal form.
        let mut p2 = Proof::new();
        let bot = ar.bot();
        let imp = ar.imp(b, b);
        let hbot = p2.assume(&ar, bot).unwrap();
        let ef = p2.bot_e(&ar, hbot, imp).unwrap();
        let hb2 = p2.assume(&ar, b).unwrap();
        let out = p2.imp_e(&ar, ef, hb2).unwrap();
        let m2 = measure(&mut ar, &te, &p2, out, "unused", 10);
        assert!(m2.detours == 0 && m2.absurd_majors == 1 && !m2.is_normal());
        println!("verified  BotE conclusion as major premise non-normal   (absurd_majors=1)");
    }

    // 12. A saturated size counter fits no budget, including u64::MAX.
    {
        let mut ad = Arena::new();
        let td = Theory::new(&ad, vec![]).unwrap();
        let z = ad.zero();
        let mut f = ad.pred_f(z);
        for _ in 0..80 {
            f = ad.imp(f, f);
        }
        let size = ad.node(f).tree_size;
        assert!(
            !fits(size, u64::MAX) && fits(7, 7) && !fits(8, 7),
            "a saturated counter must fit no budget"
        );
        let mut pd = Proof::new();
        let hf = pd.assume(&ad, f).unwrap();
        let root = pd.imp_i(&mut ad, hf, f).unwrap();
        let md = measure(&mut ad, &td, &pd, root, "unused", 10);
        assert!(md.overflow, "measure must flag a saturated formula size");
        println!("verified  saturated counter fits no budget             (overflow flag set, u64::MAX refused)");
    }

    Ok(())
}

fn fmt_opt(v: Option<usize>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => ">2M-tk".to_string(),
    }
}

fn print_header() {
    println!(
        "{:<24} {:<12} {:>6} {:>6} {:>10} {:>5} {:>5} {:>5} {:>5} {:>5} {:>3} {:>5} {:>10} {:>7} {:>4} {:>7} {:>5}",
        "schema",
        "theta",
        "bytes",
        "lines",
        "tree",
        "l_F",
        "n",
        "k",
        "n_dag",
        "k_dag",
        "r",
        "term",
        "sym_lines",
        "fmax",
        "norm",
        "norm0",
        "wdcD"
    );
}

fn run_row<F, G>(
    name: &str,
    th_desc: &str,
    step_ax: &str,
    theory_fn: G,
    build_fn: F,
) -> Measures
where
    G: Fn(&mut Arena) -> Theory,
    F: FnOnce(&mut Arena, &Theory, &mut Proof) -> Result<StepId, Reject>,
{
    let mut arena = Arena::new();
    let theory = theory_fn(&mut arena);
    let mut proof = Proof::new();
    let root = build_fn(&mut arena, &theory, &mut proof).expect(name);
    check_closed_bot(&arena, &proof, root).expect(name);
    let m = measure(&mut arena, &theory, &proof, root, step_ax, 2_000_000);
    assert!(!m.overflow, "{name}: a size counter saturated; the row would be a lower bound only");

    // Round-trip verify Design 1 binary stream from scratch!
    let stream = encode_stream(&arena, &theory, &proof, root);
    assert_eq!(stream.len(), m.bytes);
    let (a2, _t2, p2, r2) =
        verify_stream(&stream, Some(m.bytes), |ar| Ok(theory_fn(ar))).expect("stream roundtrip");
    check_closed_bot(&a2, &p2, r2).expect("stream closed bot");

    println!(
        "{:<24} {:<12} {:>6} {:>6} {:>10} {:>5} {:>5} {:>5} {:>5} {:>5} {:>3} {:>5} {:>10} {:>7} {:>4} {:>7} {:>5}",
        name,
        th_desc,
        m.bytes,
        m.dag_lines,
        m.tree_lines,
        m.lf,
        m.n_tree,
        m.k_tree,
        m.n_dag,
        m.k_dag,
        m.r,
        m.term_max,
        m.sym_lines_tree,
        m.fmax,
        if m.is_normal() { "yes" } else { "no" },
        fmt_opt(m.norm_step0),
        if m.wdc_dag { "ok" } else { "CYC" }
    );
    m
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|s| s == "--teeth") {
        if let Err(e) = run_teeth() {
            eprintln!("TEETH FAILED: {e}");
            std::process::exit(1);
        }
        return;
    }

    println!("=== Suite A: Core T1[theta] derivations (cross-checked with stream round-trip & detour-normalised Step0 count) ===");
    print_header();

    for &n in &[8usize, 64, 1024] {
        let m = run_row(
            "direct",
            &format!("S^{n} 0"),
            "Step0",
            |a| {
                let th = theta_term(a, 0, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_direct(a, t, p, n),
        );
        assert_eq!(m.dag_lines, 2 * n + 4);
        assert_eq!(m.norm_step0, Some(n));
    }

    let m_s8 = run_row(
        "lemma4 (S^8 witness)",
        "S^8 0",
        "Step0",
        |a| {
            let th = theta_term(a, 0, 8);
            t1_theory(a, th).unwrap()
        },
        refute_lemma_s8,
    );
    assert_eq!(m_s8.dag_lines, 19);
    assert_eq!(m_s8.norm_step0, Some(8));

    for &m_exp in &[3usize, 6, 10] {
        let n = 1usize << m_exp;
        let mb = run_row(
            "boolos tree chain",
            &format!("S^{n} 0"),
            "Step0",
            |a| {
                let th = theta_term(a, 0, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_boolos_chain(a, t, p, m_exp),
        );
        assert_eq!(mb.norm_step0, Some(n));

        let md = run_row(
            "dag unary doubling",
            &format!("S^{n} 0"),
            "Step0",
            |a| {
                let th = theta_term(a, 0, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_dag_doubling(a, t, p, m_exp),
        );
        assert_eq!(md.dag_lines, 6 * m_exp + 7);
        assert_eq!(md.norm_step0, Some(n));
    }

    for &n in &[4usize, 8, 12] {
        let mu = run_row(
            "unfolded normal",
            &format!("2^{n}"),
            "Step0",
            |a| {
                let th = theta_term(a, 1, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_unfolded(a, t, p, n),
        );
        assert_eq!(mu.norm_step0, Some(1usize << n));
    }

    for &n in &[4usize, 8, 12, 64, 1000] {
        let mc = run_row(
            "one cut level",
            &format!("2^{n}"),
            "Step0",
            |a| {
                let th = theta_term(a, 1, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_cuts(a, t, p, 1, n),
        );
        if n <= 12 {
            assert_eq!(mc.norm_step0, Some(1usize << n));
        } else {
            assert_eq!(mc.norm_step0, None);
        }
    }

    for &(h, n) in &[(2usize, 3usize), (2, 10), (3, 0), (5, 0), (8, 0), (12, 0), (16, 0)] {
        let mc = run_row(
            &format!("{h} cut levels (2-occ)"),
            &format!("exp^{h}({n})"),
            "Step0",
            |a| {
                let th = theta_term(a, h, n);
                t1_theory(a, th).unwrap()
            },
            |a, t, p| refute_cuts(a, t, p, h, n),
        );
        if (h, n) == (2, 3) {
            assert_eq!(mc.norm_step0, Some(256));
        }
    }

    println!("\n=== Suite B: Single-occurrence cut shortening (settling Q1b & Q3c up to tower height h = 16) ===");
    print_header();
    for &(h, n) in &[(1usize, 4usize), (2, 10), (3, 0), (5, 0), (8, 0), (12, 0), (16, 0)] {
        run_row(
            &format!("Ferrante-Rackoff h={h}"),
            &format!("exp^{h}({n})"),
            "Step0",
            |a| {
                let th = theta_term(a, h, n);
                t1_classical_theory(a, th).unwrap()
            },
            |a, t, p| refute_ferrante_rackoff(a, t, p, h, n),
        );
    }
    for &(h, n) in &[(1usize, 4usize), (2, 10), (3, 0), (5, 0), (8, 0), (12, 0), (16, 0)] {
        run_row(
            &format!("Solovay graph h={h}"),
            &format!("exp^{h}({n})"),
            "Step0",
            |a| {
                let th = theta_term(a, h, n);
                t1_classical_theory(a, th).unwrap()
            },
            |a, t, p| refute_solovay_graph(a, t, p, h, n),
        );
    }

    println!("\n=== Suite C: T2[2^(2^m)] normal repeated squaring (Carbone 2000 Ex. 4.1, k=0, r=0) ===");
    print_header();
    for &m in &[2usize, 4, 10] {
        let ms = run_row(
            "T2 normal squaring",
            &format!("2^(2^{m})"),
            "StepMul",
            |a| {
                let th = exp2_add_tree(a, m);
                t2_theory(a, th).unwrap()
            },
            |a, t, p| refute_carbone_squaring(a, t, p, m),
        );
        assert!(ms.is_normal() && ms.k_tree == 0 && ms.r == 0);
    }

    println!("\n=== Suite D: Kreisel's Three Failures (Q8a globally minimal 1-line threshold witnesses) ===");
    let kr = check_kreisel_failures().expect("kreisel suite");
    println!(
        "1. Detachment vs internal MP (axioms A := F(0), AB := F(0) -> F(S0)):\n   |- A -> ((A -> B) -> B) : {} DAG lines ({} bytes, 0 axioms)\n   T |- A                  : {} DAG line\n   T |- A -> B             : {} DAG line\n   T |- B                  : {} DAG lines (provably unprovable at budget N = 1 line)",
        kr.internal_mp_lines,
        kr.internal_mp_bytes,
        kr.detach_a_lines,
        kr.detach_ab_lines,
        kr.detach_b_lines
    );
    println!(
        "2. Non-transitivity of equality (axioms 0 = c, c = d, Trans):\n   T |- 0 = c : {} DAG line\n   T |- c = d : {} DAG line\n   T |- 0 = d : {} DAG lines (provably unprovable at budget N = 1 line)",
        kr.eq_left_lines, kr.eq_right_lines, kr.eq_trans_lines
    );
    println!(
        "3. Failure of extensionality on HF terms (empty vs union(empty, empty)):\n   T |- E1 (subset ->)          : {} DAG line\n   T |- E2 (subset <-)          : {} DAG line\n   T |- empty = union(empty,..) : {} DAG lines (provably unprovable at budget N = 1 line)",
        kr.ext_e1_lines, kr.ext_e2_lines, kr.ext_eq_lines
    );
}

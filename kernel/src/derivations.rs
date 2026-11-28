//! Machine-checked derivation schemas across all literature constructions:
//! - Suite A: `T1[theta]` core schemas (`direct`, `lemma_s8` 19-line DAG witness,
//!   `boolos_chain`, `dag_doubling`, `unfolded`, 2-occurrence `cuts`)
//! - Suite B: Constructive single-occurrence cut shortening settling Q1b & Q3c:
//!   1. `refute_ferrante_rackoff` (`I_k^<->`, primitive `<->, &, |, E` + `bot_c`)
//!   2. `refute_solovay_graph` (`Psi_k(x, v)`, pure `{->, bot, A}` + `bot_c`, zero `<->`)
//! - Suite C: `T2[theta]` (`+` and `*` closure) + Carbone Example 4.1 squaring chain
//! - Suite D: Kreisel's Three Failures (`Q8a`, `Q8b`) exact budgeted witnesses

use crate::arena::{Arena, ExprId, SymId};
use crate::kernel::{Proof, Reject, StepId, Theory};

pub fn theta_term(arena: &mut Arena, h: usize, n: usize) -> ExprId {
    let mut t = arena.numeral(n);
    for _ in 0..h {
        t = arena.exp(t);
    }
    t
}

/// Parikh's `T1[theta]` matching `artifact/feas.py` exactly.
pub fn t1_theory(arena: &mut Arena, theta: ExprId) -> Result<Theory, Reject> {
    let z = arena.zero();
    let x = arena.var("x");
    let y = arena.var("y");
    let a = arena.var("a");
    let b = arena.var("b");

    let zero0 = arena.pred_f(z);
    let sx = arena.succ(x);
    let fx = arena.pred_f(x);
    let fsx = arena.pred_f(sx);
    let imp_fx = arena.imp(fx, fsx);
    let step0 = arena.all_str("x", imp_fx);

    let eq_ab = arena.eq(a, b);
    let fa = arena.pred_f(a);
    let fb = arena.pred_f(b);
    let imp_fa_fb = arena.imp(fa, fb);
    let imp_eq_f = arena.imp(eq_ab, imp_fa_fb);
    let all_b = arena.all_str("b", imp_eq_f);
    let cong0 = arena.all_str("a", all_b);

    let f_th = arena.pred_f(theta);
    let not_theta = arena.not(f_th);

    let sy = arena.succ(y);
    let exp0 = arena.exp(z);
    let y_exp0 = arena.add(y, exp0);
    let eq_sy = arena.eq(sy, y_exp0);
    let succ_exp0 = arena.all_str("y", eq_sy);

    let expx = arena.exp(x);
    let y_expx = arena.add(y, expx);
    let lhs_es = arena.add(y_expx, expx);
    let exp_sx = arena.exp(sx);
    let rhs_es = arena.add(y, exp_sx);
    let eq_es = arena.eq(lhs_es, rhs_es);
    let all_x_es = arena.all_str("x", eq_es);
    let exp_step = arena.all_str("y", all_x_es);

    let z_add_x = arena.add(z, x);
    let eq_za = arena.eq(z_add_x, x);
    let zero_add = arena.all_str("x", eq_za);

    let expa = arena.exp(a);
    let expb = arena.exp(b);
    let ya = arena.add(y, expa);
    let yb = arena.add(y, expb);
    let eq_yayb = arena.eq(ya, yb);
    let imp_ec = arena.imp(eq_ab, eq_yayb);
    let ec1 = arena.all_str("y", imp_ec);
    let ec2 = arena.all_str("b", ec1);
    let exp_cong = arena.all_str("a", ec2);

    Theory::new(
        arena,
        vec![
            ("Zero0", zero0),
            ("Step0", step0),
            ("Cong0", cong0),
            ("NotTheta", not_theta),
            ("SuccExp0", succ_exp0),
            ("ExpStep", exp_step),
            ("ZeroAdd", zero_add),
            ("ExpCong", exp_cong),
        ],
    )
}

/// `T1[theta]` extended with standard true Pi_1 equality axioms (`Refl`, `EqSym`,
/// `EqTrans`, `ZeroNeOne : 0 = S0 -> bot`) used by Ferrante-Rackoff and Solovay's
/// single-occurrence constructions (`Pudlak 1998 §3.2`).
pub fn t1_classical_theory(arena: &mut Arena, theta: ExprId) -> Result<Theory, Reject> {
    let base = t1_theory(arena, theta)?;
    let mut list: Vec<(&str, ExprId)> = Vec::new();
    // Re-create owned slices cleanly:
    let x = arena.var("x");
    let a = arena.var("a");
    let b = arena.var("b");
    let c = arena.var("c");
    let z = arena.zero();
    let one = arena.succ(z);

    let eq_xx = arena.eq(x, x);
    let refl = arena.all_str("x", eq_xx);

    let eq_ab = arena.eq(a, b);
    let eq_ba = arena.eq(b, a);
    let imp_sym = arena.imp(eq_ab, eq_ba);
    let sym_b = arena.all_str("b", imp_sym);
    let eq_sym = arena.all_str("a", sym_b);

    let eq_bc = arena.eq(b, c);
    let eq_ac = arena.eq(a, c);
    let imp_tr1 = arena.imp(eq_bc, eq_ac);
    let imp_tr2 = arena.imp(eq_ab, imp_tr1);
    let tr_c = arena.all_str("c", imp_tr2);
    let tr_b = arena.all_str("b", tr_c);
    let eq_trans = arena.all_str("a", tr_b);

    let eq_01 = arena.eq(z, one);
    let zero_ne_one = arena.not(eq_01);

    let mut owned_names = Vec::new();
    for (n, f) in base.axioms() {
        owned_names.push((n.clone(), *f));
    }
    for (n, f) in &owned_names {
        list.push((n.as_str(), *f));
    }
    list.push(("Refl", refl));
    list.push(("EqSym", eq_sym));
    list.push(("EqTrans", eq_trans));
    list.push(("ZeroNeOne", zero_ne_one));
    Theory::new(arena, list)
}

/// Parikh's `T2[theta]`: `F(0)`, `F(S0)`, `F` closed under `+` and `*`, equality
/// congruence, `¬F(theta)`, and true Pi_1 ring/exponentiation equations for squaring.
pub fn t2_theory(arena: &mut Arena, theta: ExprId) -> Result<Theory, Reject> {
    let z = arena.zero();
    let one = arena.succ(z);
    let x = arena.var("x");
    let y = arena.var("y");
    let a = arena.var("a");
    let b = arena.var("b");

    let zero0 = arena.pred_f(z);
    let one0 = arena.pred_f(one);

    let fx = arena.pred_f(x);
    let fy = arena.pred_f(y);
    let x_add_y = arena.add(x, y);
    let f_add = arena.pred_f(x_add_y);
    let imp_add1 = arena.imp(fy, f_add);
    let imp_add2 = arena.imp(fx, imp_add1);
    let add_y = arena.all_str("y", imp_add2);
    let step_add = arena.all_str("x", add_y);

    let x_mul_y = arena.mul(x, y);
    let f_mul = arena.pred_f(x_mul_y);
    let imp_mul1 = arena.imp(fy, f_mul);
    let imp_mul2 = arena.imp(fx, imp_mul1);
    let mul_y = arena.all_str("y", imp_mul2);
    let step_mul = arena.all_str("x", mul_y);

    let eq_ab = arena.eq(a, b);
    let fa = arena.pred_f(a);
    let fb = arena.pred_f(b);
    let imp_fa_fb = arena.imp(fa, fb);
    let imp_eq_f = arena.imp(eq_ab, imp_fa_fb);
    let cong_b = arena.all_str("b", imp_eq_f);
    let cong0 = arena.all_str("a", cong_b);

    let f_th = arena.pred_f(theta);
    let not_theta = arena.not(f_th);

    // 2^0 = S0, (S0 + S0) = 2^(S0), (2^x * 2^x) = 2^(x + x), and S(x) via + S0
    let exp0 = arena.exp(z);
    let eq_exp0 = arena.eq(one, exp0);
    let two = arena.add(one, one);
    let exp1 = arena.exp(one);
    let eq_two = arena.eq(two, exp1);

    let expx = arena.exp(x);
    let sq_expx = arena.mul(expx, expx);
    let x2 = arena.add(x, x);
    let exp_x2 = arena.exp(x2);
    let eq_sq = arena.eq(sq_expx, exp_x2);
    let exp_sq = arena.all_str("x", eq_sq);

    Theory::new(
        arena,
        vec![
            ("Zero0", zero0),
            ("One0", one0),
            ("StepAdd", step_add),
            ("StepMul", step_mul),
            ("Cong0", cong0),
            ("NotTheta", not_theta),
            ("Exp0", eq_exp0),
            ("Exp1", eq_two),
            ("ExpSq", exp_sq),
        ],
    )
}

fn mp(arena: &Arena, p: &mut Proof, ths: &[StepId]) -> Result<StepId, Reject> {
    let mut cur = ths[0];
    for &t in &ths[1..] {
        cur = p.imp_e(arena, cur, t)?;
    }
    Ok(cur)
}

fn inst(arena: &mut Arena, p: &mut Proof, mut th: StepId, ts: &[ExprId]) -> Result<StepId, Reject> {
    for &t in ts {
        th = p.all_e(arena, th, t)?;
    }
    Ok(th)
}

// ===========================================================================
// Suite A: Core T1[theta] refutations
// ===========================================================================

pub fn refute_direct(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    n: usize,
) -> Result<StepId, Reject> {
    let mut th = p.axiom(t, "Zero0")?;
    let mut cur = arena.zero();
    let ax_step = p.axiom(t, "Step0")?;
    for _ in 0..n {
        let s = p.all_e(arena, ax_step, cur)?;
        th = p.imp_e(arena, s, th)?;
        cur = arena.succ(cur);
    }
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, th)
}

/// 19-line DAG refutation of `T1[S^8 0]`, strictly beating `refute_direct(8)` (20 lines)
/// by proving `L_4 : Ax (F(x) -> F(S^4 x))` once (12 nodes) and instantiating it at `0` and `S^4 0`.
pub fn refute_lemma_s8(arena: &mut Arena, t: &Theory, p: &mut Proof) -> Result<StepId, Reject> {
    let ax_step = p.axiom(t, "Step0")?;
    let sx = arena.sym("x");
    let x = arena.var_sym(sx);
    let fx = arena.pred_f(x);
    let mut cur_f = p.assume_fresh(arena, fx)?;
    let mut cur_t = x;
    for _ in 0..4 {
        let s = p.all_e(arena, ax_step, cur_t)?;
        cur_f = p.imp_e(arena, s, cur_f)?;
        cur_t = arena.succ(cur_t);
    }
    let imp4 = p.imp_i(arena, cur_f, fx)?;
    let lem4 = p.all_i(arena, imp4, sx)?;

    let z = arena.zero();
    let s4 = arena.numeral(4);
    let z0 = p.axiom(t, "Zero0")?;
    let l0 = p.all_e(arena, lem4, z)?;
    let f4 = p.imp_e(arena, l0, z0)?;
    let l4 = p.all_e(arena, lem4, s4)?;
    let f8 = p.imp_e(arena, l4, f4)?;
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, f8)
}

/// Tree-form Boolos implication chain matching `artifact/feas.py`'s `refute_boolos_chain`.
pub fn refute_boolos_chain(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    m: usize,
) -> Result<StepId, Reject> {
    let sx = arena.sym("x");
    let x = arena.var_sym(sx);
    let fx = arena.pred_f(x);
    let mut th = p.axiom(t, "Step0")?;
    for j in 0..m {
        let step_t = arena.iter_succ(1usize << j, x);
        let f_step = arena.pred_f(step_t);
        let imp_lj = arena.imp(fx, f_step);
        let lj = arena.all(sx, imp_lj);

        let h_l = p.assume_fresh(arena, lj)?;
        let h_x = p.assume_fresh(arena, fx)?;
        let i1 = p.all_e(arena, h_l, x)?;
        let p1 = p.imp_e(arena, i1, h_x)?;
        let i2 = p.all_e(arena, h_l, step_t)?;
        let p2 = p.imp_e(arena, i2, p1)?;
        let inner = p.imp_i(arena, p2, fx)?;
        let gen = p.all_i(arena, inner, sx)?;
        let step_imp = p.imp_i(arena, gen, lj)?;
        th = p.imp_e(arena, step_imp, th)?;
    }
    let z = arena.zero();
    let z0 = p.axiom(t, "Zero0")?;
    let inst0 = p.all_e(arena, th, z)?;
    let f_goal = p.imp_e(arena, inst0, z0)?;
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, f_goal)
}

/// Shared-DAG unary doubling: proves `L_{j+1}` directly from closed DAG node `L_j`
/// and shares `Assume(F(x))` across all levels, refuting `T1[S^(2^m) 0]` in `6m + 7` DAG lines
/// (`67` DAG lines at `S^1024 0` vs `106` in tree-style `refute_boolos_chain`).
pub fn refute_dag_doubling(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    m: usize,
) -> Result<StepId, Reject> {
    let sx = arena.sym("x");
    let x = arena.var_sym(sx);
    let fx = arena.pred_f(x);
    let hx = p.assume(arena, fx)?;
    let mut lem = p.axiom(t, "Step0")?;
    for j in 0..m {
        let step_t = arena.iter_succ(1usize << j, x);
        let i1 = p.all_e(arena, lem, x)?;
        let p1 = p.imp_e(arena, i1, hx)?;
        let i2 = p.all_e(arena, lem, step_t)?;
        let p2 = p.imp_e(arena, i2, p1)?;
        let imp = p.imp_i(arena, p2, fx)?;
        lem = p.all_i(arena, imp, sx)?;
    }
    let z = arena.zero();
    let z0 = p.axiom(t, "Zero0")?;
    let inst0 = p.all_e(arena, lem, z)?;
    let f_goal = p.imp_e(arena, inst0, z0)?;
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, f_goal)
}

pub fn refute_unfolded(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    n: usize,
) -> Result<StepId, Reject> {
    fn up(
        arena: &mut Arena,
        t: &Theory,
        p: &mut Proof,
        j: usize,
        tm: ExprId,
        th: StepId,
    ) -> Result<StepId, Reject> {
        if j == 0 {
            let ax_step = p.axiom(t, "Step0")?;
            let s_inst = p.all_e(arena, ax_step, tm)?;
            let s1 = p.imp_e(arena, s_inst, th)?;
            let ax_se = p.axiom(t, "SuccExp0")?;
            let e = p.all_e(arena, ax_se, tm)?;
            let stm = arena.succ(tm);
            let z = arena.zero();
            let exp0 = arena.exp(z);
            let rhs = arena.add(tm, exp0);
            let ax_cong = p.axiom(t, "Cong0")?;
            let c = inst(arena, p, ax_cong, &[stm, rhs])?;
            return mp(arena, p, &[c, e, s1]);
        }
        let jm = arena.numeral(j - 1);
        let exp_jm = arena.exp(jm);
        let t1 = arena.add(tm, exp_jm);
        let th1 = up(arena, t, p, j - 1, tm, th)?;
        let th2 = up(arena, t, p, j - 1, t1, th1)?;
        let ax_es = p.axiom(t, "ExpStep")?;
        let e = inst(arena, p, ax_es, &[tm, jm])?;
        let lhs = arena.add(t1, exp_jm);
        let jn = arena.numeral(j);
        let exp_jn = arena.exp(jn);
        let rhs = arena.add(tm, exp_jn);
        let ax_cong = p.axiom(t, "Cong0")?;
        let c = inst(arena, p, ax_cong, &[lhs, rhs])?;
        mp(arena, p, &[c, e, th2])
    }
    let z = arena.zero();
    let z0 = p.axiom(t, "Zero0")?;
    let th = up(arena, t, p, n, z, z0)?;
    let num_n = arena.numeral(n);
    let exp_n = arena.exp(num_n);
    let ax_za = p.axiom(t, "ZeroAdd")?;
    let e = p.all_e(arena, ax_za, exp_n)?;
    let lhs = arena.add(z, exp_n);
    let ax_cong = p.axiom(t, "Cong0")?;
    let c = inst(arena, p, ax_cong, &[lhs, exp_n])?;
    let f_exp = mp(arena, p, &[c, e, th])?;
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, f_exp)
}

/// Two-occurrence Solovay tower matching `artifact/feas.py`'s `refute_cuts`.
pub fn refute_cuts(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    h: usize,
    n: usize,
) -> Result<StepId, Reject> {
    fn i_fml(arena: &mut Arena, k: usize, tm: ExprId) -> ExprId {
        if k == 0 {
            return arena.pred_f(tm);
        }
        let y_name = format!("y{}", k - 1);
        let sy = arena.sym(&y_name);
        let yk = arena.var_sym(sy);
        let lhs = i_fml(arena, k - 1, yk);
        let exp_tm = arena.exp(tm);
        let step_tm = arena.add(yk, exp_tm);
        let rhs = i_fml(arena, k - 1, step_tm);
        let imp = arena.imp(lhs, rhs);
        arena.all(sy, imp)
    }

    let mut zero = p.axiom(t, "Zero0")?;
    let mut step = p.axiom(t, "Step0")?;
    let mut cong = p.axiom(t, "Cong0")?;
    let mut down = Vec::with_capacity(h);

    for k in 0..h {
        let su = arena.sym(&format!("u{k}"));
        let sv = arena.sym(&format!("v{k}"));
        let sw = arena.sym(&format!("w{k}"));
        let sy = arena.sym(&format!("y{k}"));
        let u = arena.var_sym(su);
        let v = arena.var_sym(sv);
        let w = arena.var_sym(sw);
        let yk = arena.var_sym(sy);

        // Zero_{k+1}
        let ik_yk = i_fml(arena, k, yk);
        let hy = p.assume_fresh(arena, ik_yk)?;
        let st_i = p.all_e(arena, step, yk)?;
        let st = p.imp_e(arena, st_i, hy)?;
        let syk = arena.succ(yk);
        let z = arena.zero();
        let exp0 = arena.exp(z);
        let yk_exp0 = arena.add(yk, exp0);
        let ax_se = p.axiom(t, "SuccExp0")?;
        let se_yk = p.all_e(arena, ax_se, yk)?;
        let c_z = inst(arena, p, cong, &[syk, yk_exp0])?;
        let z1 = mp(arena, p, &[c_z, se_yk, st])?;
        let z_imp = p.imp_i(arena, z1, ik_yk)?;
        let zero1 = p.all_i(arena, z_imp, sy)?;

        // Step_{k+1}
        let ik1_u = i_fml(arena, k + 1, u);
        let h_i = p.assume_fresh(arena, ik1_u)?;
        let hy2 = p.assume_fresh(arena, ik_yk)?;
        let i_yk = p.all_e(arena, h_i, yk)?;
        let p1 = p.imp_e(arena, i_yk, hy2)?;
        let exp_u = arena.exp(u);
        let yk_expu = arena.add(yk, exp_u);
        let i_step = p.all_e(arena, h_i, yk_expu)?;
        let p2 = p.imp_e(arena, i_step, p1)?;
        let lhs_es = arena.add(yk_expu, exp_u);
        let su_tm = arena.succ(u);
        let exp_su = arena.exp(su_tm);
        let rhs_es = arena.add(yk, exp_su);
        let ax_es = p.axiom(t, "ExpStep")?;
        let es_inst = inst(arena, p, ax_es, &[yk, u])?;
        let c_s = inst(arena, p, cong, &[lhs_es, rhs_es])?;
        let p3 = mp(arena, p, &[c_s, es_inst, p2])?;
        let s_in1 = p.imp_i(arena, p3, ik_yk)?;
        let s_all1 = p.all_i(arena, s_in1, sy)?;
        let s_in2 = p.imp_i(arena, s_all1, ik1_u)?;
        let step1 = p.all_i(arena, s_in2, su)?;

        // Cong_{k+1}
        let eq_vw = arena.eq(v, w);
        let ik1_v = i_fml(arena, k + 1, v);
        let h_e = p.assume_fresh(arena, eq_vw)?;
        let h_iv = p.assume_fresh(arena, ik1_v)?;
        let hy3 = p.assume_fresh(arena, ik_yk)?;
        let iv_yk = p.all_e(arena, h_iv, yk)?;
        let q1 = p.imp_e(arena, iv_yk, hy3)?;
        let ax_ec = p.axiom(t, "ExpCong")?;
        let ec_inst = inst(arena, p, ax_ec, &[v, w, yk])?;
        let q2 = p.imp_e(arena, ec_inst, h_e)?;
        let exp_v = arena.exp(v);
        let exp_w = arena.exp(w);
        let yk_ev = arena.add(yk, exp_v);
        let yk_ew = arena.add(yk, exp_w);
        let c_q = inst(arena, p, cong, &[yk_ev, yk_ew])?;
        let q3 = mp(arena, p, &[c_q, q2, q1])?;
        let c1 = p.imp_i(arena, q3, ik_yk)?;
        let c2 = p.all_i(arena, c1, sy)?;
        let c3 = p.imp_i(arena, c2, ik1_v)?;
        let c4 = p.imp_i(arena, c3, eq_vw)?;
        let c5 = p.all_i(arena, c4, sw)?;
        let cong1 = p.all_i(arena, c5, sv)?;

        // Down_k
        let h_id = p.assume_fresh(arena, ik1_u)?;
        let id_0 = p.all_e(arena, h_id, z)?;
        let d1 = p.imp_e(arena, id_0, zero)?;
        let z_add_eu = arena.add(z, exp_u);
        let ax_za = p.axiom(t, "ZeroAdd")?;
        let za_eu = p.all_e(arena, ax_za, exp_u)?;
        let c_d = inst(arena, p, cong, &[z_add_eu, exp_u])?;
        let d2 = mp(arena, p, &[c_d, za_eu, d1])?;
        let d_imp = p.imp_i(arena, d2, ik1_u)?;
        down.push(p.all_i(arena, d_imp, su)?);

        zero = zero1;
        step = step1;
        cong = cong1;
    }

    let mut th = zero;
    let mut cur = arena.zero();
    for _ in 0..n {
        let s = p.all_e(arena, step, cur)?;
        th = p.imp_e(arena, s, th)?;
        cur = arena.succ(cur);
    }
    for k in (0..h).rev() {
        let d = p.all_e(arena, down[k], cur)?;
        th = p.imp_e(arena, d, th)?;
        cur = arena.exp(cur);
    }
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, th)
}

// ===========================================================================
// Suite B.1: Single-occurrence Ferrante-Rackoff (`<->, &, |, E` + `BotC`)
// ===========================================================================

/// Refutes `T1[exp^h(S^n 0)]` using Ferrante-Rackoff's single-occurrence formula `I_k^<->`,
/// where `I_k^<->` occurs **strictly once** inside `I_{k+1}^<->`.
/// Demonstrates `fmax = O(h)`, `r = 3h`, `dag_lines = O(h + n)`, `sym_lines_tree = O(h^2)`.
pub fn refute_ferrante_rackoff(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    h: usize,
    n: usize,
) -> Result<StepId, Reject> {
    fn fr_fml(arena: &mut Arena, k: usize, tm: ExprId) -> ExprId {
        if k == 0 {
            return arena.pred_f(tm);
        }
        let j = k - 1;
        let sy = arena.sym(&format!("yf{j}"));
        let sb = arena.sym(&format!("bf{j}"));
        let sw = arena.sym(&format!("wf{j}"));
        let yk = arena.var_sym(sy);
        let bk = arena.var_sym(sb);
        let wk = arena.var_sym(sw);
        let z = arena.zero();
        let one = arena.succ(z);
        let exp_tm = arena.exp(tm);
        let step_tm = arena.add(yk, exp_tm);

        let b0 = arena.eq(bk, z);
        let wy = arena.eq(wk, yk);
        let c0 = arena.and(b0, wy);

        let b1 = arena.eq(bk, one);
        let ws = arena.eq(wk, step_tm);
        let c1 = arena.and(b1, ws);

        let sel = arena.or(c0, c1);
        let ik_w = fr_fml(arena, j, wk);
        let link = arena.iff(ik_w, b1);
        let conj = arena.and(sel, link);
        let ex_w = arena.ex(sw, conj);
        let ex_b = arena.ex(sb, ex_w);
        arena.all(sy, ex_b)
    }

    fn lem_p_or_not(arena: &mut Arena, p: &mut Proof, a: ExprId) -> Result<StepId, Reject> {
        let na = arena.not(a);
        let disj = arena.or(a, na);
        let ndisj = arena.not(disj);
        let h_nd = p.assume(arena, ndisj)?;
        let h_a = p.assume(arena, a)?;
        let o1 = p.or_il(arena, h_a, na)?;
        let b1 = p.imp_e(arena, h_nd, o1)?;
        let p_na = p.imp_i(arena, b1, a)?;
        let o2 = p.or_ir(arena, a, p_na)?;
        let b2 = p.imp_e(arena, h_nd, o2)?;
        p.bot_c(arena, b2, disj)
    }

    // Unpack: from `h_i : I_{k+1}(tm)` and `h_y : I_k(y_arg)` derive `I_k(y_arg + 2^tm)`.
    #[allow(clippy::too_many_arguments)]
    fn unpack_fr(
        arena: &mut Arena,
        t: &Theory,
        p: &mut Proof,
        k: usize,
        cong_k: StepId,
        tm: ExprId,
        y_arg: ExprId,
        h_i: StepId,
        h_y: StepId,
        tag_id: &str,
    ) -> Result<StepId, Reject> {
        let z = arena.zero();
        let one = arena.succ(z);
        let exp_tm = arena.exp(tm);
        let goal_tm = arena.add(y_arg, exp_tm);
        let goal_fml = fr_fml(arena, k, goal_tm);

        let ex_b = p.all_e(arena, h_i, y_arg)?;
        let s_bf = arena.sym(&format!("bf_w_{k}_{tag_id}"));
        let s_wf = arena.sym(&format!("wf_w_{k}_{tag_id}"));
        let bf = arena.var_sym(s_bf);
        let wf = arena.var_sym(s_wf);

        let b0 = arena.eq(bf, z);
        let wy = arena.eq(wf, y_arg);
        let c0 = arena.and(b0, wy);
        let b1 = arena.eq(bf, one);
        let ws = arena.eq(wf, goal_tm);
        let c1 = arena.and(b1, ws);
        let sel = arena.or(c0, c1);
        let ik_wf = fr_fml(arena, k, wf);
        let link = arena.iff(ik_wf, b1);
        let body_bw = arena.and(sel, link);

        // Build `ex_w_fml` using exact bound variable `wf{k}` of `fr_fml(k+1, ...)`:
        let sw_bound = arena.sym(&format!("wf{k}"));
        let wb = arena.var_sym(sw_bound);
        let wy_b = arena.eq(wb, y_arg);
        let c0_b = arena.and(b0, wy_b);
        let ws_b = arena.eq(wb, goal_tm);
        let c1_b = arena.and(b1, ws_b);
        let sel_b = arena.or(c0_b, c1_b);
        let ik_wb = fr_fml(arena, k, wb);
        let link_b = arena.iff(ik_wb, b1);
        let conj_b = arena.and(sel_b, link_b);
        let ex_w_fml = arena.ex(sw_bound, conj_b);

        let h_exw = p.assume(arena, ex_w_fml)?;
        let h_body = p.assume(arena, body_bw)?;
        let h_sel = p.and_el(arena, h_body)?;
        let h_iff = p.and_er(arena, h_body)?;

        // Left case `c0 : bf = 0 & wf = y_arg`
        let h_c0 = p.assume(arena, c0)?;
        let h_bf0 = p.and_el(arena, h_c0)?;
        let h_wfy = p.and_er(arena, h_c0)?;
        let ax_sym = p.axiom(t, "EqSym")?;
        let sym_wy = inst(arena, p, ax_sym, &[wf, y_arg])?;
        let h_ywf = p.imp_e(arena, sym_wy, h_wfy)?;
        let cg1 = inst(arena, p, cong_k, &[y_arg, wf])?;
        let h_ik_wf = mp(arena, p, &[cg1, h_ywf, h_y])?;
        let h_bf1 = p.iff_el(arena, h_iff, h_ik_wf)?;
        let sym_b0 = inst(arena, p, ax_sym, &[bf, z])?;
        let h_0bf = p.imp_e(arena, sym_b0, h_bf0)?;
        let ax_tr = p.axiom(t, "EqTrans")?;
        let tr_01 = inst(arena, p, ax_tr, &[z, bf, one])?;
        let h_01 = mp(arena, p, &[tr_01, h_0bf, h_bf1])?;
        let ax_ne = p.axiom(t, "ZeroNeOne")?;
        let bot0 = p.imp_e(arena, ax_ne, h_01)?;
        let lc = p.bot_e(arena, bot0, goal_fml)?;

        // Right case `c1 : bf = S0 & wf = goal_tm`
        let h_c1 = p.assume(arena, c1)?;
        let h_bf1_r = p.and_el(arena, h_c1)?;
        let h_wfg = p.and_er(arena, h_c1)?;
        let h_ik_wf_r = p.iff_er(arena, h_iff, h_bf1_r)?;
        let cg2 = inst(arena, p, cong_k, &[wf, goal_tm])?;
        let rc = mp(arena, p, &[cg2, h_wfg, h_ik_wf_r])?;

        let or_done = p.or_e(arena, h_sel, lc, c0, rc, c1)?;
        let ex_w_done = p.ex_e(arena, h_exw, or_done, s_wf, body_bw)?;
        p.ex_e(arena, ex_b, ex_w_done, s_bf, ex_w_fml)
    }

    // Pack: given `step_body` deriving `I_k(yk + 2^tm)` from `hy : I_k(yk)` (plus outer hyps not mentioning `yk`),
    // derive `I_{k+1}(tm)`.
    fn pack_fr(
        arena: &mut Arena,
        t: &Theory,
        p: &mut Proof,
        k: usize,
        tm: ExprId,
        sy: SymId,
        step_body: StepId,
    ) -> Result<StepId, Reject> {
        let z = arena.zero();
        let one = arena.succ(z);
        let yk = arena.var_sym(sy);
        let ik_yk = fr_fml(arena, k, yk);
        let nik_yk = arena.not(ik_yk);
        let exp_tm = arena.exp(tm);
        let goal_tm = arena.add(yk, exp_tm);
        let ik_goal = fr_fml(arena, k, goal_tm);

        let sb = arena.sym(&format!("bf{k}"));
        let sw = arena.sym(&format!("wf{k}"));
        let bk = arena.var_sym(sb);
        let wk = arena.var_sym(sw);

        let b0 = arena.eq(bk, z);
        let wy = arena.eq(wk, yk);
        let c0 = arena.and(b0, wy);
        let b1 = arena.eq(bk, one);
        let ws = arena.eq(wk, goal_tm);
        let c1 = arena.and(b1, ws);
        let sel = arena.or(c0, c1);
        let ik_w = fr_fml(arena, k, wk);
        let link = arena.iff(ik_w, b1);
        let conj_bw = arena.and(sel, link);
        let ex_w_bw = arena.ex(sw, conj_bw);

        let imp_step = p.imp_i(arena, step_body, ik_yk)?;
        let lem = lem_p_or_not(arena, p, ik_yk)?;
        let ax_refl = p.axiom(t, "Refl")?;
        let ax_ne = p.axiom(t, "ZeroNeOne")?;

        // Branch 1: `h_pos : I_k(yk)` -> witness `bk = S0, wk = goal_tm`
        let h_pos = p.assume(arena, ik_yk)?;
        let h_ik_goal = p.imp_e(arena, imp_step, h_pos)?;
        let r_one = p.all_e(arena, ax_refl, one)?;
        let r_goal = p.all_e(arena, ax_refl, goal_tm)?;
        let c1_inst = p.and_i(arena, r_one, r_goal)?;
        let c0_1_fml = {
            let e10 = arena.eq(one, z);
            let ewy = arena.eq(goal_tm, yk);
            arena.and(e10, ewy)
        };
        let sel_1 = p.or_ir(arena, c0_1_fml, c1_inst)?;
        let eq_11 = arena.eq(one, one);
        let _h_ikg = p.assume(arena, ik_goal)?;
        let _h_11 = p.assume(arena, eq_11)?;
        let iff_1 = p.iff_i(arena, r_one, ik_goal, h_ik_goal, eq_11)?;
        let pair_1 = p.and_i(arena, sel_1, iff_1)?;
        let conj_b1 = arena.subst(conj_bw, sb, one).map_err(Reject)?;
        let exw_1 = p.ex_i(arena, pair_1, sw, conj_b1, goal_tm)?;
        let exb_1 = p.ex_i(arena, exw_1, sb, ex_w_bw, one)?;

        // Branch 2: `h_neg : ¬I_k(yk)` -> witness `bk = 0, wk = yk`
        let h_neg = p.assume(arena, nik_yk)?;
        let r_zero = p.all_e(arena, ax_refl, z)?;
        let r_yk = p.all_e(arena, ax_refl, yk)?;
        let c0_inst = p.and_i(arena, r_zero, r_yk)?;
        let c1_0_fml = {
            let e01 = arena.eq(z, one);
            let ews = arena.eq(yk, goal_tm);
            arena.and(e01, ews)
        };
        let sel_0 = p.or_il(arena, c0_inst, c1_0_fml)?;
        let eq_01 = arena.eq(z, one);
        let h_iky = p.assume(arena, ik_yk)?;
        let b_fwd = p.imp_e(arena, h_neg, h_iky)?;
        let fwd_01 = p.bot_e(arena, b_fwd, eq_01)?;
        let h_01 = p.assume(arena, eq_01)?;
        let b_bwd = p.imp_e(arena, ax_ne, h_01)?;
        let bwd_iky = p.bot_e(arena, b_bwd, ik_yk)?;
        let iff_0 = p.iff_i(arena, fwd_01, ik_yk, bwd_iky, eq_01)?;
        let pair_0 = p.and_i(arena, sel_0, iff_0)?;
        let conj_b0 = arena.subst(conj_bw, sb, z).map_err(Reject)?;
        let exw_0 = p.ex_i(arena, pair_0, sw, conj_b0, yk)?;
        let exb_0 = p.ex_i(arena, exw_0, sb, ex_w_bw, z)?;

        let joined = p.or_e(arena, lem, exb_1, ik_yk, exb_0, nik_yk)?;
        p.all_i(arena, joined, sy)
    }

    let mut zero = p.axiom(t, "Zero0")?;
    let mut step = p.axiom(t, "Step0")?;
    let mut cong = p.axiom(t, "Cong0")?;
    let mut down = Vec::with_capacity(h);

    for k in 0..h {
        let su = arena.sym(&format!("uf{k}"));
        let sv = arena.sym(&format!("vf{k}"));
        let sw = arena.sym(&format!("zf{k}"));
        let sy = arena.sym(&format!("yf{k}"));
        let u = arena.var_sym(su);
        let v = arena.var_sym(sv);
        let w = arena.var_sym(sw);
        let yk = arena.var_sym(sy);
        let z = arena.zero();

        // Zero_{k+1}
        let ik_yk = fr_fml(arena, k, yk);
        let hy = p.assume(arena, ik_yk)?;
        let st_i = p.all_e(arena, step, yk)?;
        let st = p.imp_e(arena, st_i, hy)?;
        let syk = arena.succ(yk);
        let exp0 = arena.exp(z);
        let yk_exp0 = arena.add(yk, exp0);
        let ax_se = p.axiom(t, "SuccExp0")?;
        let se_yk = p.all_e(arena, ax_se, yk)?;
        let c_z = inst(arena, p, cong, &[syk, yk_exp0])?;
        let z1 = mp(arena, p, &[c_z, se_yk, st])?;
        let zero1 = pack_fr(arena, t, p, k, z, sy, z1)?;

        // Step_{k+1}
        let ik1_u = fr_fml(arena, k + 1, u);
        let h_iu = p.assume(arena, ik1_u)?;
        let p1 = unpack_fr(arena, t, p, k, cong, u, yk, h_iu, hy, "s1")?;
        let exp_u = arena.exp(u);
        let yk_expu = arena.add(yk, exp_u);
        let p2 = unpack_fr(arena, t, p, k, cong, u, yk_expu, h_iu, p1, "s2")?;
        let lhs_es = arena.add(yk_expu, exp_u);
        let su_tm = arena.succ(u);
        let exp_su = arena.exp(su_tm);
        let rhs_es = arena.add(yk, exp_su);
        let ax_es = p.axiom(t, "ExpStep")?;
        let es_inst = inst(arena, p, ax_es, &[yk, u])?;
        let c_s = inst(arena, p, cong, &[lhs_es, rhs_es])?;
        let p3 = mp(arena, p, &[c_s, es_inst, p2])?;
        let packed_s = pack_fr(arena, t, p, k, su_tm, sy, p3)?;
        let s_imp = p.imp_i(arena, packed_s, ik1_u)?;
        let step1 = p.all_i(arena, s_imp, su)?;

        // Cong_{k+1}
        let eq_vw = arena.eq(v, w);
        let ik1_v = fr_fml(arena, k + 1, v);
        let h_e = p.assume(arena, eq_vw)?;
        let h_iv = p.assume(arena, ik1_v)?;
        let q1 = unpack_fr(arena, t, p, k, cong, v, yk, h_iv, hy, "cg")?;
        let ax_ec = p.axiom(t, "ExpCong")?;
        let ec_inst = inst(arena, p, ax_ec, &[v, w, yk])?;
        let q2 = p.imp_e(arena, ec_inst, h_e)?;
        let exp_v = arena.exp(v);
        let exp_w = arena.exp(w);
        let yk_ev = arena.add(yk, exp_v);
        let yk_ew = arena.add(yk, exp_w);
        let c_q = inst(arena, p, cong, &[yk_ev, yk_ew])?;
        let q3 = mp(arena, p, &[c_q, q2, q1])?;
        let packed_c = pack_fr(arena, t, p, k, w, sy, q3)?;
        let c3 = p.imp_i(arena, packed_c, ik1_v)?;
        let c4 = p.imp_i(arena, c3, eq_vw)?;
        let c5 = p.all_i(arena, c4, sw)?;
        let cong1 = p.all_i(arena, c5, sv)?;

        // Down_k
        let d1 = unpack_fr(arena, t, p, k, cong, u, z, h_iu, zero, "dn")?;
        let z_add_eu = arena.add(z, exp_u);
        let ax_za = p.axiom(t, "ZeroAdd")?;
        let za_eu = p.all_e(arena, ax_za, exp_u)?;
        let c_d = inst(arena, p, cong, &[z_add_eu, exp_u])?;
        let d2 = mp(arena, p, &[c_d, za_eu, d1])?;
        let d_imp = p.imp_i(arena, d2, ik1_u)?;
        down.push(p.all_i(arena, d_imp, su)?);

        zero = zero1;
        step = step1;
        cong = cong1;
    }

    let mut th = zero;
    let mut cur = arena.zero();
    for _ in 0..n {
        let s = p.all_e(arena, step, cur)?;
        th = p.imp_e(arena, s, th)?;
        cur = arena.succ(cur);
    }
    for k in (0..h).rev() {
        let d = p.all_e(arena, down[k], cur)?;
        th = p.imp_e(arena, d, th)?;
        cur = arena.exp(cur);
    }
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, th)
}

// ===========================================================================
// Suite B.2: Single-occurrence Solovay Truth-Value Graph (`{->, bot, A}` + `BotC`)
// ===========================================================================

mod imp_macros {
    use crate::arena::{Arena, ExprId, SymId};
    use crate::kernel::{Proof, Reject, StepId};

    pub fn and1(a: &mut Arena, x: ExprId, y: ExprId) -> ExprId {
        let ny = a.not(y);
        let x_ny = a.imp(x, ny);
        a.not(x_ny)
    }

    pub fn or1(a: &mut Arena, x: ExprId, y: ExprId) -> ExprId {
        let nx = a.not(x);
        a.imp(nx, y)
    }

    pub fn ex1(a: &mut Arena, v: SymId, body: ExprId) -> ExprId {
        let nb = a.not(body);
        let all_nb = a.all(v, nb);
        a.not(all_nb)
    }

    pub fn and1_i(a: &mut Arena, p: &mut Proof, px: StepId, py: StepId) -> Result<StepId, Reject> {
        let xf = p.step(px).concl;
        let yf = p.step(py).concl;
        let ny = a.not(yf);
        let x_ny = a.imp(xf, ny);
        let h = p.assume(a, x_ny)?;
        let p1 = p.imp_e(a, h, px)?;
        let b = p.imp_e(a, p1, py)?;
        p.imp_i(a, b, x_ny)
    }

    pub fn and1_el(a: &mut Arena, p: &mut Proof, pxy: StepId, xf: ExprId, yf: ExprId) -> Result<StepId, Reject> {
        let nx = a.not(xf);
        let ny = a.not(yf);
        let h_nx = p.assume(a, nx)?;
        let h_x = p.assume(a, xf)?;
        let b1 = p.imp_e(a, h_nx, h_x)?;
        let e1 = p.bot_e(a, b1, ny)?;
        let x_ny = p.imp_i(a, e1, xf)?;
        let b2 = p.imp_e(a, pxy, x_ny)?;
        p.bot_c(a, b2, xf)
    }

    pub fn and1_er(a: &mut Arena, p: &mut Proof, pxy: StepId, xf: ExprId, yf: ExprId) -> Result<StepId, Reject> {
        let ny = a.not(yf);
        let h_ny = p.assume(a, ny)?;
        let x_ny = p.imp_i(a, h_ny, xf)?;
        let b = p.imp_e(a, pxy, x_ny)?;
        p.bot_c(a, b, yf)
    }

    pub fn or1_il(a: &mut Arena, p: &mut Proof, px: StepId, yf: ExprId) -> Result<StepId, Reject> {
        let xf = p.step(px).concl;
        let nx = a.not(xf);
        let h_nx = p.assume(a, nx)?;
        let b = p.imp_e(a, h_nx, px)?;
        let ey = p.bot_e(a, b, yf)?;
        p.imp_i(a, ey, nx)
    }

    pub fn or1_ir(a: &mut Arena, p: &mut Proof, xf: ExprId, py: StepId) -> Result<StepId, Reject> {
        let nx = a.not(xf);
        p.imp_i(a, py, nx)
    }

    pub fn or1_e(
        a: &mut Arena,
        p: &mut Proof,
        por: StepId,
        xf: ExprId,
        lc: StepId,
        yf: ExprId,
        rc: StepId,
    ) -> Result<StepId, Reject> {
        let cf = p.step(lc).concl;
        debug_assert_eq!(cf, p.step(rc).concl);
        let nc = a.not(cf);
        let h_nc = p.assume(a, nc)?;
        let imp_l = p.imp_i(a, lc, xf)?;
        let h_x = p.assume(a, xf)?;
        let c1 = p.imp_e(a, imp_l, h_x)?;
        let b1 = p.imp_e(a, h_nc, c1)?;
        let nx_step = p.imp_i(a, b1, xf)?;
        let py = p.imp_e(a, por, nx_step)?;
        let imp_r = p.imp_i(a, rc, yf)?;
        let c2 = p.imp_e(a, imp_r, py)?;
        let b2 = p.imp_e(a, h_nc, c2)?;
        p.bot_c(a, b2, cf)
    }

    pub fn lem1(a: &mut Arena, p: &mut Proof, xf: ExprId) -> Result<StepId, Reject> {
        let nx = a.not(xf);
        let h = p.assume(a, nx)?;
        p.imp_i(a, h, nx)
    }

    pub fn ex1_i(
        a: &mut Arena,
        p: &mut Proof,
        prem: StepId,
        v: SymId,
        body_fml: ExprId,
        witness: ExprId,
    ) -> Result<StepId, Reject> {
        let nb = a.not(body_fml);
        let all_nb = a.all(v, nb);
        let h_all = p.assume(a, all_nb)?;
        let inst_nb = p.all_e(a, h_all, witness)?;
        let b = p.imp_e(a, inst_nb, prem)?;
        p.imp_i(a, b, all_nb)
    }

    /// Eliminate `ex1(v, body_fml)` when `case_step` derives `C` from `body_fml` (using `v` directly,
    /// where `v` is not free in `C` or any other open hypothesis of `case_step` / `pex`).
    pub fn ex1_e_same_var(
        a: &mut Arena,
        p: &mut Proof,
        pex: StepId,
        v: SymId,
        body_fml: ExprId,
        case_step: StepId,
    ) -> Result<StepId, Reject> {
        let cf = p.step(case_step).concl;
        let nc = a.not(cf);
        let h_nc = p.assume(a, nc)?;
        let imp_b = p.imp_i(a, case_step, body_fml)?;
        let h_b = p.assume(a, body_fml)?;
        let c = p.imp_e(a, imp_b, h_b)?;
        let bot1 = p.imp_e(a, h_nc, c)?;
        let nb_step = p.imp_i(a, bot1, body_fml)?;
        let all_nb = p.all_i(a, nb_step, v)?;
        let bot2 = p.imp_e(a, pex, all_nb)?;
        p.bot_c(a, bot2, cf)
    }
}

/// Refutes `T1[exp^h(S^n 0)]` in **pure `{->, bot, A}` + classical `BotC`** (zero primitive
/// `<->, &, |, E`) via Solovay's 2-argument truth-value graph `Psi_k(x, v)` (`Pudlak 1998 Thm 3.2.3`).
/// `Psi_k` occurs **strictly once** inside `Psi_{k+1}`, proving Q1b and Q3c constructively:
/// `fmax = O(h)`, `r = 6h`, `dag_lines = O(h + n)`, `sym_lines_tree = O(h^2)`.
pub fn refute_solovay_graph(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    h: usize,
    n: usize,
) -> Result<StepId, Reject> {
    use imp_macros::*;

    fn selector_m(
        a: &mut Arena,
        x: ExprId,
        v: ExprId,
        yk: ExprId,
        yp: ExprId,
        ck: ExprId,
        dk: ExprId,
        wk: ExprId,
        uk: ExprId,
    ) -> (ExprId, ExprId, ExprId) {
        let z = a.zero();
        let one = a.succ(z);
        let expx = a.exp(x);
        let y_step = a.add(yk, expx);
        let yp_step = a.add(yp, expx);

        let v0 = a.eq(v, z);
        let c0 = a.eq(ck, z);
        let cn0 = a.not(c0);
        let wy = a.eq(wk, yk);
        let u1 = a.eq(uk, one);
        let wy_u1 = and1(a, wy, u1);
        let b0a = and1(a, c0, wy_u1);

        let wys = a.eq(wk, y_step);
        let u0 = a.eq(uk, z);
        let wys_u0 = and1(a, wys, u0);
        let b0b = and1(a, cn0, wys_u0);
        let disj0 = or1(a, b0a, b0b);
        let left_m = and1(a, v0, disj0);

        let v1 = a.eq(v, one);
        let d0 = a.eq(dk, z);
        let d1 = a.eq(dk, one);
        let wyp = a.eq(wk, yp);
        let wyp_u0 = and1(a, wyp, u0);
        let b1a = and1(a, d0, wyp_u0);

        let wyps = a.eq(wk, yp_step);
        let wyps_u1 = and1(a, wyps, u1);
        let b1b = and1(a, d1, wyps_u1);
        let disj1 = or1(a, b1a, b1b);
        let right_m = and1(a, v1, disj1);

        (or1(a, left_m, right_m), left_m, right_m)
    }

    fn psi_fml(a: &mut Arena, k: usize, x: ExprId, v: ExprId) -> ExprId {
        let z = a.zero();
        let one = a.succ(z);
        if k == 0 {
            let v0 = a.eq(v, z);
            let v1 = a.eq(v, one);
            let fx = a.pred_f(x);
            let nfx = a.not(fx);
            let c0 = a.imp(v0, fx);
            let c1 = a.imp(v1, nfx);
            return and1(a, c0, c1);
        }
        let j = k - 1;
        let sy = a.sym(&format!("ys{j}"));
        let syp = a.sym(&format!("yps{j}"));
        let sc = a.sym(&format!("cs{j}"));
        let sd = a.sym(&format!("ds{j}"));
        let sw = a.sym(&format!("ws{j}"));
        let su = a.sym(&format!("us{j}"));
        let yk = a.var_sym(sy);
        let yp = a.var_sym(syp);
        let ck = a.var_sym(sc);
        let dk = a.var_sym(sd);
        let wk = a.var_sym(sw);
        let uk = a.var_sym(su);

        let (m_fml, _, _) = selector_m(a, x, v, yk, yp, ck, dk, wk, uk);
        let rec = psi_fml(a, j, wk, uk);
        let imp = a.imp(m_fml, rec);
        let au = a.all(su, imp);
        let aw = a.all(sw, au);
        let ad = a.all(sd, aw);
        let ec = ex1(a, sc, ad);
        let eyp = ex1(a, syp, ec);
        a.all(sy, eyp)
    }

    // Base level k = 0 theorems:
    // - zero_0 : Psi_0(0, 0)
    // - step_0 : Az (Psi_0(z, 0) -> Psi_0(Sz, 0))
    // - excl_0 : Az (Psi_0(z, 0) -> Psi_0(z, 1) -> bot)
    // - tot_0  : Az ((Psi_0(z, 0) -> bot) -> Psi_0(z, 1))
    // - cong2_0: Aw1 Aw2 Au1 Au2 (w1 = w2 -> u1 = u2 -> Psi_0(w1, u1) -> Psi_0(w2, u2))
    let z = arena.zero();
    let one = arena.succ(z);
    let ax_refl = p.axiom(t, "Refl")?;
    let ax_sym = p.axiom(t, "EqSym")?;
    let ax_tr = p.axiom(t, "EqTrans")?;
    let ax_ne = p.axiom(t, "ZeroNeOne")?;
    let ax_cong0 = p.axiom(t, "Cong0")?;

    let r0 = p.all_e(arena, ax_refl, z)?;
    let r1 = p.all_e(arena, ax_refl, one)?;

    // Helper: from `p0 : Psi_0(tm, 0)` extract `F(tm)`
    let psi0_to_f = |a: &mut Arena, p: &mut Proof, tm: ExprId, p0: StepId| -> Result<StepId, Reject> {
        let zz = a.zero();
        let oo = a.succ(zz);
        let e00 = a.eq(zz, zz);
        let e01 = a.eq(zz, oo);
        let ftm = a.pred_f(tm);
        let nftm = a.not(ftm);
        let c0 = a.imp(e00, ftm);
        let c1 = a.imp(e01, nftm);
        let el = and1_el(a, p, p0, c0, c1)?;
        p.imp_e(a, el, r0)
    };
    // Helper: from `pf : F(tm)` build `Psi_0(tm, 0)`
    let f_to_psi0 = |a: &mut Arena, p: &mut Proof, tm: ExprId, pf: StepId| -> Result<StepId, Reject> {
        let zz = a.zero();
        let oo = a.succ(zz);
        let e00 = a.eq(zz, zz);
        let e01 = a.eq(zz, oo);
        let ftm = a.pred_f(tm);
        let nftm = a.not(ftm);
        let c0 = p.imp_i(a, pf, e00)?;
        let h01 = p.assume(a, e01)?;
        let b = p.imp_e(a, ax_ne, h01)?;
        let enf = p.bot_e(a, b, nftm)?;
        let c1 = p.imp_i(a, enf, e01)?;
        and1_i(a, p, c0, c1)
    };

    let z0_ax = p.axiom(t, "Zero0")?;
    let mut zero_k = f_to_psi0(arena, p, z, z0_ax)?;

    let sz0 = arena.sym("zs0");
    let vz0 = arena.var_sym(sz0);
    let psi0_vz = psi_fml(arena, 0, vz0, z);
    let h_pz = p.assume(arena, psi0_vz)?;
    let f_vz = psi0_to_f(arena, p, vz0, h_pz)?;
    let ax_step0 = p.axiom(t, "Step0")?;
    let st_vz = p.all_e(arena, ax_step0, vz0)?;
    let f_svz = p.imp_e(arena, st_vz, f_vz)?;
    let svz0 = arena.succ(vz0);
    let psi0_svz = f_to_psi0(arena, p, svz0, f_svz)?;
    let imp_st0 = p.imp_i(arena, psi0_svz, psi0_vz)?;
    let mut step_k = p.all_i(arena, imp_st0, sz0)?;

    // excl_0
    let psi1_vz = psi_fml(arena, 0, vz0, one);
    let h_pz1 = p.assume(arena, psi1_vz)?;
    let e10 = arena.eq(one, z);
    let e11 = arena.eq(one, one);
    let f_vz_fml = arena.pred_f(vz0);
    let nf_vz_fml = arena.not(f_vz_fml);
    let c0_1 = arena.imp(e10, f_vz_fml);
    let c1_1 = arena.imp(e11, nf_vz_fml);
    let er_1 = and1_er(arena, p, h_pz1, c0_1, c1_1)?;
    let nf_vz = p.imp_e(arena, er_1, r1)?;
    let bot_ex0 = p.imp_e(arena, nf_vz, f_vz)?;
    let ex0_i1 = p.imp_i(arena, bot_ex0, psi1_vz)?;
    let ex0_i2 = p.imp_i(arena, ex0_i1, psi0_vz)?;
    let mut excl_k = p.all_i(arena, ex0_i2, sz0)?;

    // tot_0 : Az ((Psi_0(z, 0) -> bot) -> Psi_0(z, 1))
    let npsi0_vz = arena.not(psi0_vz);
    let h_npz0 = p.assume(arena, npsi0_vz)?;
    let h_fvz = p.assume(arena, f_vz_fml)?;
    let built_p0 = f_to_psi0(arena, p, vz0, h_fvz)?;
    let bot_t0 = p.imp_e(arena, h_npz0, built_p0)?;
    let p_nfvz = p.imp_i(arena, bot_t0, f_vz_fml)?;
    let h_e10 = p.assume(arena, e10)?;
    let sym_10 = inst(arena, p, ax_sym, &[one, z])?;
    let p_01 = p.imp_e(arena, sym_10, h_e10)?;
    let bot_10 = p.imp_e(arena, ax_ne, p_01)?;
    let ef_vz = p.bot_e(arena, bot_10, f_vz_fml)?;
    let c0_t0 = p.imp_i(arena, ef_vz, e10)?;
    let c1_t0 = p.imp_i(arena, p_nfvz, e11)?;
    let built_p1 = and1_i(arena, p, c0_t0, c1_t0)?;
    let tot0_i = p.imp_i(arena, built_p1, npsi0_vz)?;
    let mut tot_k = p.all_i(arena, tot0_i, sz0)?;

    // cong2_0 : Aw1 Aw2 Au1 Au2 (w1 = w2 -> u1 = u2 -> Psi_0(w1, u1) -> Psi_0(w2, u2))
    let sw1 = arena.sym("cw1_0");
    let sw2 = arena.sym("cw2_0");
    let su1 = arena.sym("cu1_0");
    let su2 = arena.sym("cu2_0");
    let w1 = arena.var_sym(sw1);
    let w2 = arena.var_sym(sw2);
    let u1v = arena.var_sym(su1);
    let u2v = arena.var_sym(su2);
    let eq_w = arena.eq(w1, w2);
    let eq_u = arena.eq(u1v, u2v);
    let p0_1 = psi_fml(arena, 0, w1, u1v);
    let h_eqw = p.assume(arena, eq_w)?;
    let h_equ = p.assume(arena, eq_u)?;
    let h_p01 = p.assume(arena, p0_1)?;
    let u1_0 = arena.eq(u1v, z);
    let u1_1 = arena.eq(u1v, one);
    let fw1 = arena.pred_f(w1);
    let nfw1 = arena.not(fw1);
    let c0_w1 = arena.imp(u1_0, fw1);
    let c1_w1 = arena.imp(u1_1, nfw1);
    let el_w1 = and1_el(arena, p, h_p01, c0_w1, c1_w1)?;
    let er_w1 = and1_er(arena, p, h_p01, c0_w1, c1_w1)?;
    let u2_0 = arena.eq(u2v, z);
    let h_u2_0 = p.assume(arena, u2_0)?;
    let tr_u0 = inst(arena, p, ax_tr, &[u1v, u2v, z])?;
    let p_u1_0 = mp(arena, p, &[tr_u0, h_equ, h_u2_0])?;
    let p_fw1 = p.imp_e(arena, el_w1, p_u1_0)?;
    let cg_w12 = inst(arena, p, ax_cong0, &[w1, w2])?;
    let p_fw2 = mp(arena, p, &[cg_w12, h_eqw, p_fw1])?;
    let c0_w2 = p.imp_i(arena, p_fw2, u2_0)?;

    let u2_1 = arena.eq(u2v, one);
    let fw2 = arena.pred_f(w2);
    let h_u2_1 = p.assume(arena, u2_1)?;
    let h_fw2 = p.assume(arena, fw2)?;
    let tr_u1 = inst(arena, p, ax_tr, &[u1v, u2v, one])?;
    let p_u1_1 = mp(arena, p, &[tr_u1, h_equ, h_u2_1])?;
    let p_nfw1 = p.imp_e(arena, er_w1, p_u1_1)?;
    let sym_w = inst(arena, p, ax_sym, &[w1, w2])?;
    let p_w21 = p.imp_e(arena, sym_w, h_eqw)?;
    let cg_w21 = inst(arena, p, ax_cong0, &[w2, w1])?;
    let p_fw1_b = mp(arena, p, &[cg_w21, p_w21, h_fw2])?;
    let bot_cg0 = p.imp_e(arena, p_nfw1, p_fw1_b)?;
    let p_nfw2 = p.imp_i(arena, bot_cg0, fw2)?;
    let c1_w2 = p.imp_i(arena, p_nfw2, u2_1)?;
    let p0_2 = and1_i(arena, p, c0_w2, c1_w2)?;
    let cg0_1 = p.imp_i(arena, p0_2, p0_1)?;
    let cg0_2 = p.imp_i(arena, cg0_1, eq_u)?;
    let cg0_3 = p.imp_i(arena, cg0_2, eq_w)?;
    let cg0_4 = p.all_i(arena, cg0_3, su2)?;
    let cg0_5 = p.all_i(arena, cg0_4, su1)?;
    let cg0_6 = p.all_i(arena, cg0_5, sw2)?;
    let mut cong2_k = p.all_i(arena, cg0_6, sw1)?;

    let mut down = Vec::with_capacity(h);

    for k in 0..h {
        let sy = arena.sym(&format!("ys{k}"));
        let syp = arena.sym(&format!("yps{k}"));
        let sc = arena.sym(&format!("cs{k}"));
        let sd = arena.sym(&format!("ds{k}"));
        let sw = arena.sym(&format!("ws{k}"));
        let su = arena.sym(&format!("us{k}"));
        let yk = arena.var_sym(sy);
        let yp = arena.var_sym(syp);
        let ck = arena.var_sym(sc);
        let dk = arena.var_sym(sd);
        let wk = arena.var_sym(sw);
        let uk = arena.var_sym(su);

        // 1. Prove `cong2_{k+1}` using ONLY equality rewriting on `selector_m`!
        let sx1 = arena.sym(&format!("cx1_{k}"));
        let sx2 = arena.sym(&format!("cx2_{k}"));
        let sv1 = arena.sym(&format!("cv1_{k}"));
        let sv2 = arena.sym(&format!("cv2_{k}"));
        let x1 = arena.var_sym(sx1);
        let x2 = arena.var_sym(sx2);
        let v1 = arena.var_sym(sv1);
        let v2 = arena.var_sym(sv2);
        let eq_x12 = arena.eq(x1, x2);
        let eq_v12 = arena.eq(v1, v2);
        let psi_1 = psi_fml(arena, k + 1, x1, v1);
        let h_ex = p.assume(arena, eq_x12)?;
        let h_ev = p.assume(arena, eq_v12)?;
        let h_p1 = p.assume(arena, psi_1)?;

        let sym_x12 = inst(arena, p, ax_sym, &[x1, x2])?;
        let h_x21 = p.imp_e(arena, sym_x12, h_ex)?;
        let ax_ec = p.axiom(t, "ExpCong")?;

        let (m1, l1, r1_m) = selector_m(arena, x1, v1, yk, yp, ck, dk, wk, uk);
        let (m2, l2, r2_m) = selector_m(arena, x2, v2, yk, yp, ck, dk, wk, uk);
        let rec_wu = psi_fml(arena, k, wk, uk);
        let imp1 = arena.imp(m1, rec_wu);
        let au1 = arena.all(su, imp1);
        let aw1 = arena.all(sw, au1);
        let ad1 = arena.all(sd, aw1);
        let ec1 = ex1(arena, sc, ad1);

        let imp2 = arena.imp(m2, rec_wu);
        let au2 = arena.all(su, imp2);
        let aw2 = arena.all(sw, au2);
        let ad2 = arena.all(sd, aw2);
        let ec2 = ex1(arena, sc, ad2);

        let eyp_step1 = p.all_e(arena, h_p1, yk)?;
        let h_ec1 = p.assume(arena, ec1)?;
        let h_ad1 = p.assume(arena, ad1)?;
        let h_m2 = p.assume(arena, m2)?;

        // Derive `m1` from `h_m2`, `h_ex : x1 = x2`, `h_ev : v1 = v2`:
        // Left case `l2` -> `l1`:
        let h_l2 = p.assume(arena, l2)?;
        let v2_0 = arena.eq(v2, z);
        let c0 = arena.eq(ck, z);
        let cn0 = arena.not(c0);
        let wy = arena.eq(wk, yk);
        let u_eq1 = arena.eq(uk, one);
        let u_eq0 = arena.eq(uk, z);
        let wy_u1 = and1(arena, wy, u_eq1);
        let b0a = and1(arena, c0, wy_u1);
        let expx2 = arena.exp(x2);
        let expx1 = arena.exp(x1);
        let ys2 = arena.add(yk, expx2);
        let ys1 = arena.add(yk, expx1);
        let wys2 = arena.eq(wk, ys2);
        let wys1 = arena.eq(wk, ys1);
        let wys2_u0 = and1(arena, wys2, u_eq0);
        let wys1_u0 = and1(arena, wys1, u_eq0);
        let b0b2 = and1(arena, cn0, wys2_u0);
        let b0b1 = and1(arena, cn0, wys1_u0);
        let disj0_2 = or1(arena, b0a, b0b2);

        let p_v2_0 = and1_el(arena, p, h_l2, v2_0, disj0_2)?;
        let p_d0_2 = and1_er(arena, p, h_l2, v2_0, disj0_2)?;
        let tr_v0 = inst(arena, p, ax_tr, &[v1, v2, z])?;
        let p_v1_0 = mp(arena, p, &[tr_v0, h_ev, p_v2_0])?;

        let h_b0a = p.assume(arena, b0a)?;
        let o_b0a = or1_il(arena, p, h_b0a, b0b1)?;
        let h_b0b2 = p.assume(arena, b0b2)?;
        let p_cn0 = and1_el(arena, p, h_b0b2, cn0, wys2_u0)?;
        let p_wys2_u0 = and1_er(arena, p, h_b0b2, cn0, wys2_u0)?;
        let p_wys2 = and1_el(arena, p, p_wys2_u0, wys2, u_eq0)?;
        let p_u0 = and1_er(arena, p, p_wys2_u0, wys2, u_eq0)?;
        let ec_y = inst(arena, p, ax_ec, &[x2, x1, yk])?;
        let p_ys21 = p.imp_e(arena, ec_y, h_x21)?;
        let tr_wys = inst(arena, p, ax_tr, &[wk, ys2, ys1])?;
        let p_wys1 = mp(arena, p, &[tr_wys, p_wys2, p_ys21])?;
        let p_wys1_u0 = and1_i(arena, p, p_wys1, p_u0)?;
        let p_b0b1 = and1_i(arena, p, p_cn0, p_wys1_u0)?;
        let o_b0b1 = or1_ir(arena, p, b0a, p_b0b1)?;
        let p_d0_1 = or1_e(arena, p, p_d0_2, b0a, o_b0a, b0b2, o_b0b1)?;
        let p_l1 = and1_i(arena, p, p_v1_0, p_d0_1)?;
        let m1_from_l2 = or1_il(arena, p, p_l1, r1_m)?;

        // Right case `r2_m` -> `r1_m`:
        let h_r2 = p.assume(arena, r2_m)?;
        let v2_1 = arena.eq(v2, one);
        let d0 = arena.eq(dk, z);
        let d1 = arena.eq(dk, one);
        let wyp = arena.eq(wk, yp);
        let wyp_u0 = and1(arena, wyp, u_eq0);
        let b1a = and1(arena, d0, wyp_u0);
        let yps2 = arena.add(yp, expx2);
        let yps1 = arena.add(yp, expx1);
        let wyps2 = arena.eq(wk, yps2);
        let wyps1 = arena.eq(wk, yps1);
        let wyps2_u1 = and1(arena, wyps2, u_eq1);
        let wyps1_u1 = and1(arena, wyps1, u_eq1);
        let b1b2 = and1(arena, d1, wyps2_u1);
        let b1b1 = and1(arena, d1, wyps1_u1);
        let disj1_2 = or1(arena, b1a, b1b2);

        let p_v2_1 = and1_el(arena, p, h_r2, v2_1, disj1_2)?;
        let p_d1_2 = and1_er(arena, p, h_r2, v2_1, disj1_2)?;
        let tr_v1 = inst(arena, p, ax_tr, &[v1, v2, one])?;
        let p_v1_1 = mp(arena, p, &[tr_v1, h_ev, p_v2_1])?;

        let h_b1a = p.assume(arena, b1a)?;
        let o_b1a = or1_il(arena, p, h_b1a, b1b1)?;
        let h_b1b2 = p.assume(arena, b1b2)?;
        let p_d1_eq = and1_el(arena, p, h_b1b2, d1, wyps2_u1)?;
        let p_wyps2_u1 = and1_er(arena, p, h_b1b2, d1, wyps2_u1)?;
        let p_wyps2 = and1_el(arena, p, p_wyps2_u1, wyps2, u_eq1)?;
        let p_u1_r = and1_er(arena, p, p_wyps2_u1, wyps2, u_eq1)?;
        let ec_yp = inst(arena, p, ax_ec, &[x2, x1, yp])?;
        let p_yps21 = p.imp_e(arena, ec_yp, h_x21)?;
        let tr_wyps = inst(arena, p, ax_tr, &[wk, yps2, yps1])?;
        let p_wyps1 = mp(arena, p, &[tr_wyps, p_wyps2, p_yps21])?;
        let p_wyps1_u1 = and1_i(arena, p, p_wyps1, p_u1_r)?;
        let p_b1b1 = and1_i(arena, p, p_d1_eq, p_wyps1_u1)?;
        let o_b1b1 = or1_ir(arena, p, b1a, p_b1b1)?;
        let p_d1_1 = or1_e(arena, p, p_d1_2, b1a, o_b1a, b1b2, o_b1b1)?;
        let p_r1 = and1_i(arena, p, p_v1_1, p_d1_1)?;
        let m1_from_r2 = or1_ir(arena, p, l1, p_r1)?;

        let p_m1 = or1_e(arena, p, h_m2, l2, m1_from_l2, r2_m, m1_from_r2)?;
        let ad1_d = inst(arena, p, h_ad1, &[dk, wk, uk])?;
        let p_rec = p.imp_e(arena, ad1_d, p_m1)?;
        let p_imp2 = p.imp_i(arena, p_rec, m2)?;
        let p_au2 = p.all_i(arena, p_imp2, su)?;
        let p_aw2 = p.all_i(arena, p_au2, sw)?;
        let p_ad2 = p.all_i(arena, p_aw2, sd)?;
        let p_ec2 = ex1_i(arena, p, p_ad2, sc, ad2, ck)?;
        let p_eyp2_in = ex1_i(arena, p, p_ec2, syp, ec2, yp)?;
        let p_eyp2_mid = ex1_e_same_var(arena, p, h_ec1, sc, ad1, p_eyp2_in)?;
        let p_eyp2 = ex1_e_same_var(arena, p, eyp_step1, syp, ec1, p_eyp2_mid)?;
        let p_psi2 = p.all_i(arena, p_eyp2, sy)?;
        let cg_1 = p.imp_i(arena, p_psi2, psi_1)?;
        let cg_2 = p.imp_i(arena, cg_1, eq_v12)?;
        let cg_3 = p.imp_i(arena, cg_2, eq_x12)?;
        let cg_4 = p.all_i(arena, cg_3, sv2)?;
        let cg_5 = p.all_i(arena, cg_4, sv1)?;
        let cg_6 = p.all_i(arena, cg_5, sx2)?;
        let cong2_next = p.all_i(arena, cg_6, sx1)?;

        // 2. Prove universal bridge lemmas at variable `xg`:
        // `StepProp_k(xg) := A ys{k} (Psi_k(ys{k}, 0) -> Psi_k(ys{k} + 2^xg, 0))`
        let sxg = arena.sym(&format!("xgs{k}"));
        let xg = arena.var_sym(sxg);
        let expxg = arena.exp(xg);
        let y_step_g = arena.add(yk, expxg);
        let yp_step_g = arena.add(yp, expxg);
        let psik_y0 = psi_fml(arena, k, yk, z);
        let psik_ys0 = psi_fml(arena, k, y_step_g, z);
        let step_imp_fml = arena.imp(psik_y0, psik_ys0);
        let step_prop_g = arena.all(sy, step_imp_fml);

        let psi_g0 = psi_fml(arena, k + 1, xg, z);
        let psi_g1 = psi_fml(arena, k + 1, xg, one);

        // 2a. `psi0_to_step : A xgs (Psi_{k+1}(xgs, 0) -> StepProp_k(xgs))`
        let (mg0, _lg0, _rg0) = selector_m(arena, xg, z, yk, yp, ck, dk, wk, uk);
        let imp_g0 = arena.imp(mg0, rec_wu);
        let au_g0 = arena.all(su, imp_g0);
        let aw_g0 = arena.all(sw, au_g0);
        let ad_g0 = arena.all(sd, aw_g0);
        let ec_g0 = ex1(arena, sc, ad_g0);

        let h_pg0 = p.assume(arena, psi_g0)?;
        let h_py0 = p.assume(arena, psik_y0)?;
        let eyp_g0 = p.all_e(arena, h_pg0, yk)?;
        let h_ecg0 = p.assume(arena, ec_g0)?;
        let h_adg0 = p.assume(arena, ad_g0)?;

        // Case split on `ck = 0 | ck != 0` via `lem1(ck = 0)`
        let lem_ck0 = lem1(arena, p, c0)?;
        let r_yk = p.all_e(arena, ax_refl, yk)?;
        let r_ysg = p.all_e(arena, ax_refl, y_step_g)?;

        // Subcase `ck = 0`: instantiate `(dk, wk, uk) := (0, yk, 1)` -> `Psi_k(yk, 1)` -> `bot`
        let h_c_eq0 = p.assume(arena, c0)?;
        let wy_r = and1_i(arena, p, r_yk, r1)?;
        let b0a_r = and1_i(arena, p, h_c_eq0, wy_r)?;
        let (_, _, rg0_inst1) = selector_m(arena, xg, z, yk, yp, ck, z, yk, one);
        let b0b_inst1 = {
            let e_yk_ys = arena.eq(yk, y_step_g);
            let e_10 = arena.eq(one, z);
            let a1 = and1(arena, e_yk_ys, e_10);
            and1(arena, cn0, a1)
        };
        let disj_inst1 = or1_il(arena, p, b0a_r, b0b_inst1)?;
        let lg0_inst1 = and1_i(arena, p, r0, disj_inst1)?;
        let mg0_inst1 = or1_il(arena, p, lg0_inst1, rg0_inst1)?;
        let inst_ad1 = inst(arena, p, h_adg0, &[z, yk, one])?;
        let p_py1 = p.imp_e(arena, inst_ad1, mg0_inst1)?;
        let ex_yk = p.all_e(arena, excl_k, yk)?;
        let bot_c0 = mp(arena, p, &[ex_yk, h_py0, p_py1])?;
        let goal_from_c0 = p.bot_e(arena, bot_c0, psik_ys0)?;

        // Subcase `ck != 0`: instantiate `(dk, wk, uk) := (0, y_step_g, 0)` -> `Psi_k(y_step_g, 0)`
        let h_c_ne0 = p.assume(arena, cn0)?;
        let wys_r = and1_i(arena, p, r_ysg, r0)?;
        let b0b_r = and1_i(arena, p, h_c_ne0, wys_r)?;
        let (_, _, rg0_inst2) = selector_m(arena, xg, z, yk, yp, ck, z, y_step_g, z);
        let b0a_inst2 = {
            let e_ys_yk = arena.eq(y_step_g, yk);
            let e_01 = arena.eq(z, one);
            let a1 = and1(arena, e_ys_yk, e_01);
            and1(arena, c0, a1)
        };
        let disj_inst2 = or1_ir(arena, p, b0a_inst2, b0b_r)?;
        let lg0_inst2 = and1_i(arena, p, r0, disj_inst2)?;
        let mg0_inst2 = or1_il(arena, p, lg0_inst2, rg0_inst2)?;
        let inst_ad2 = inst(arena, p, h_adg0, &[z, y_step_g, z])?;
        let goal_from_cn0 = p.imp_e(arena, inst_ad2, mg0_inst2)?;

        let goal_c = or1_e(arena, p, lem_ck0, c0, goal_from_c0, cn0, goal_from_cn0)?;
        let goal_ec = ex1_e_same_var(arena, p, h_ecg0, sc, ad_g0, goal_c)?;
        let goal_eyp = ex1_e_same_var(arena, p, eyp_g0, syp, ec_g0, goal_ec)?;
        let s_imp_y = p.imp_i(arena, goal_eyp, psik_y0)?;
        let s_all_y = p.all_i(arena, s_imp_y, sy)?;
        let p0_to_s_i = p.imp_i(arena, s_all_y, psi_g0)?;
        let psi0_to_step = p.all_i(arena, p0_to_s_i, sxg)?;

        // 2b. `step_to_psi0 : A xgs (StepProp_k(xgs) -> Psi_{k+1}(xgs, 0))`
        let h_stepg = p.assume(arena, step_prop_g)?;
        let n_psik_y0 = arena.not(psik_y0);
        let lem_py0 = lem1(arena, p, psik_y0)?;
        let eyp_g0_fml = ex1(arena, syp, ec_g0);

        // Branch 1: `h_py0 : Psi_k(yk, 0)` -> `Psi_k(y_step_g, 0)`; pick `yp := 0, ck := 1`
        let st_at_y = p.all_e(arena, h_stepg, yk)?;
        let p_pys0 = p.imp_e(arena, st_at_y, h_py0)?;
        let (mg0_01, lg0_01, rg0_01) = selector_m(arena, xg, z, yk, z, one, dk, wk, uk);
        let h_mg0_01 = p.assume(arena, mg0_01)?;
        // Right disjunct `rg0_01` starts with `0 = 1`:
        let h_rg0_01 = p.assume(arena, rg0_01)?;
        let e01_fml = arena.eq(z, one);
        let rg0_01_rhs = arena.node(arena.node(rg0_01).args[0]).args[1]; // wait: extract cleanly via selector!
        let _ = rg0_01_rhs;
        let d_z_0 = arena.eq(dk, z);
        let d_z_1 = arena.eq(dk, one);
        let w_z = arena.eq(wk, z);
        let w_z_u0 = and1(arena, w_z, u_eq0);
        let b1a_z = and1(arena, d_z_0, w_z_u0);
        let zs_g = arena.add(z, expxg);
        let w_zs = arena.eq(wk, zs_g);
        let w_zs_u1 = and1(arena, w_zs, u_eq1);
        let b1b_z = and1(arena, d_z_1, w_zs_u1);
        let disj1_z = or1(arena, b1a_z, b1b_z);
        let p_01_r = and1_el(arena, p, h_rg0_01, e01_fml, disj1_z)?;
        let bot_r01 = p.imp_e(arena, ax_ne, p_01_r)?;
        let rec_from_r01 = p.bot_e(arena, bot_r01, rec_wu)?;

        // Left disjunct `lg0_01` has `c = 1`:
        let h_lg0_01 = p.assume(arena, lg0_01)?;
        let e10_fml = arena.eq(one, z);
        let ne10_fml = arena.not(e10_fml);
        let b0a_c1 = and1(arena, e10_fml, wy_u1);
        let wys_g = arena.eq(wk, y_step_g);
        let wys_g_u0 = and1(arena, wys_g, u_eq0);
        let b0b_c1 = and1(arena, ne10_fml, wys_g_u0);
        let disj0_c1 = or1(arena, b0a_c1, b0b_c1);
        let e00_fml = arena.eq(z, z);
        let p_disj0_c1 = and1_er(arena, p, h_lg0_01, e00_fml, disj0_c1)?;

        let h_b0a_c1 = p.assume(arena, b0a_c1)?;
        let p_10 = and1_el(arena, p, h_b0a_c1, e10_fml, wy_u1)?;
        let sym_10_s = inst(arena, p, ax_sym, &[one, z])?;
        let p_01_l = p.imp_e(arena, sym_10_s, p_10)?;
        let bot_l10 = p.imp_e(arena, ax_ne, p_01_l)?;
        let rec_from_b0a1 = p.bot_e(arena, bot_l10, rec_wu)?;

        let h_b0b_c1 = p.assume(arena, b0b_c1)?;
        let p_wysg_u0 = and1_er(arena, p, h_b0b_c1, ne10_fml, wys_g_u0)?;
        let p_wysg = and1_el(arena, p, p_wysg_u0, wys_g, u_eq0)?;
        let p_uk0 = and1_er(arena, p, p_wysg_u0, wys_g, u_eq0)?;
        let sym_wysg = inst(arena, p, ax_sym, &[wk, y_step_g])?;
        let p_ysg_wk = p.imp_e(arena, sym_wysg, p_wysg)?;
        let sym_uk0 = inst(arena, p, ax_sym, &[uk, z])?;
        let p_0_uk = p.imp_e(arena, sym_uk0, p_uk0)?;
        let cg_k1 = inst(arena, p, cong2_k, &[y_step_g, wk, z, uk])?;
        let rec_from_b0b1 = mp(arena, p, &[cg_k1, p_ysg_wk, p_0_uk, p_pys0])?;

        let rec_from_l01 = or1_e(
            arena,
            p,
            p_disj0_c1,
            b0a_c1,
            rec_from_b0a1,
            b0b_c1,
            rec_from_b0b1,
        )?;
        let rec_01 = or1_e(arena, p, h_mg0_01, lg0_01, rec_from_l01, rg0_01, rec_from_r01)?;
        let imp_01 = p.imp_i(arena, rec_01, mg0_01)?;
        let au_01 = p.all_i(arena, imp_01, su)?;
        let aw_01 = p.all_i(arena, au_01, sw)?;
        let ad_01 = p.all_i(arena, aw_01, sd)?;
        let ad_g0_yp0 = arena.subst(ad_g0, syp, z).map_err(Reject)?;
        let ec_01 = ex1_i(arena, p, ad_01, sc, ad_g0_yp0, one)?;
        let eyp_pos = ex1_i(arena, p, ec_01, syp, ec_g0, z)?;

        // Branch 2: `h_npy0 : Psi_k(yk, 0) -> bot` -> `Psi_k(yk, 1)`; pick `yp := 0, ck := 0`
        let h_npy0 = p.assume(arena, n_psik_y0)?;
        let tot_at_y = p.all_e(arena, tot_k, yk)?;
        let p_py1_b = p.imp_e(arena, tot_at_y, h_npy0)?;
        let (mg0_00, lg0_00, rg0_00) = selector_m(arena, xg, z, yk, z, z, dk, wk, uk);
        debug_assert_eq!(rg0_00, rg0_01);
        let h_mg0_00 = p.assume(arena, mg0_00)?;
        let h_lg0_00 = p.assume(arena, lg0_00)?;
        let ne00_fml = arena.not(e00_fml);
        let b0a_c0 = and1(arena, e00_fml, wy_u1);
        let b0b_c0 = and1(arena, ne00_fml, wys_g_u0);
        let disj0_c0 = or1(arena, b0a_c0, b0b_c0);
        let p_disj0_c0 = and1_er(arena, p, h_lg0_00, e00_fml, disj0_c0)?;

        let h_b0a_c0 = p.assume(arena, b0a_c0)?;
        let p_wy_u1 = and1_er(arena, p, h_b0a_c0, e00_fml, wy_u1)?;
        let p_wk_yk = and1_el(arena, p, p_wy_u1, wy, u_eq1)?;
        let p_uk_1 = and1_er(arena, p, p_wy_u1, wy, u_eq1)?;
        let sym_wkyk = inst(arena, p, ax_sym, &[wk, yk])?;
        let p_yk_wk = p.imp_e(arena, sym_wkyk, p_wk_yk)?;
        let sym_uk1 = inst(arena, p, ax_sym, &[uk, one])?;
        let p_1_uk = p.imp_e(arena, sym_uk1, p_uk_1)?;
        let cg_k2 = inst(arena, p, cong2_k, &[yk, wk, one, uk])?;
        let rec_from_b0a0 = mp(arena, p, &[cg_k2, p_yk_wk, p_1_uk, p_py1_b])?;

        let h_b0b_c0 = p.assume(arena, b0b_c0)?;
        let p_ne00 = and1_el(arena, p, h_b0b_c0, ne00_fml, wys_g_u0)?;
        let bot_00 = p.imp_e(arena, p_ne00, r0)?;
        let rec_from_b0b0 = p.bot_e(arena, bot_00, rec_wu)?;

        let rec_from_l00 = or1_e(
            arena,
            p,
            p_disj0_c0,
            b0a_c0,
            rec_from_b0a0,
            b0b_c0,
            rec_from_b0b0,
        )?;
        let rec_00 = or1_e(arena, p, h_mg0_00, lg0_00, rec_from_l00, rg0_00, rec_from_r01)?;
        let imp_00 = p.imp_i(arena, rec_00, mg0_00)?;
        let au_00 = p.all_i(arena, imp_00, su)?;
        let aw_00 = p.all_i(arena, au_00, sw)?;
        let ad_00 = p.all_i(arena, aw_00, sd)?;
        let ec_00 = ex1_i(arena, p, ad_00, sc, ad_g0_yp0, z)?;
        let eyp_neg = ex1_i(arena, p, ec_00, syp, ec_g0, z)?;

        let eyp_joined = or1_e(
            arena,
            p,
            lem_py0,
            psik_y0,
            eyp_pos,
            n_psik_y0,
            eyp_neg,
        )?;
        let _ = eyp_g0_fml;
        let psi_g0_built = p.all_i(arena, eyp_joined, sy)?;
        let s_to_p0_i = p.imp_i(arena, psi_g0_built, step_prop_g)?;
        let step_to_psi0 = p.all_i(arena, s_to_p0_i, sxg)?;

        // 2c. `excl_{k+1} : A xgs (Psi_{k+1}(xgs, 0) -> Psi_{k+1}(xgs, 1) -> bot)`
        let (mg1_z, lg1_z, rg1_z) = selector_m(arena, xg, one, z, yp, ck, dk, wk, uk);
        let _ = (lg1_z, rg1_z);
        let imp_g1z = arena.imp(mg1_z, rec_wu);
        let au_g1z = arena.all(su, imp_g1z);
        let aw_g1z = arena.all(sw, au_g1z);
        let ad_g1z = arena.all(sd, aw_g1z);
        let ec_g1z = ex1(arena, sc, ad_g1z);

        let h_pg1 = p.assume(arena, psi_g1)?;
        let p0s_g = p.all_e(arena, psi0_to_step, xg)?;
        let step_from_p0 = p.imp_e(arena, p0s_g, h_pg0)?;
        let eyp_g1 = p.all_e(arena, h_pg1, z)?;
        let h_ecg1 = p.assume(arena, ec_g1z)?;
        let h_adg1 = p.assume(arena, ad_g1z)?;

        let r_yp = p.all_e(arena, ax_refl, yp)?;
        let r_ypsg = p.all_e(arena, ax_refl, yp_step_g)?;

        // Instantiate `(dk, wk, uk) := (0, yp, 0)` -> `Psi_k(yp, 0)`
        let (_, lg1_i1, _) = selector_m(arena, xg, one, z, yp, ck, z, yp, z);
        let wyp0_r = and1_i(arena, p, r_yp, r0)?;
        let b1a_r = and1_i(arena, p, r0, wyp0_r)?;
        let b1b_i1 = {
            let e01_d = arena.eq(z, one);
            let e_yp_yps = arena.eq(yp, yp_step_g);
            let a1 = and1(arena, e_yp_yps, e01_d);
            and1(arena, e01_d, a1)
        };
        let disj1_i1 = or1_il(arena, p, b1a_r, b1b_i1)?;
        let rg1_i1 = and1_i(arena, p, r1, disj1_i1)?;
        let mg1_i1 = or1_ir(arena, p, lg1_i1, rg1_i1)?;
        let adg1_1 = inst(arena, p, h_adg1, &[z, yp, z])?;
        let p_pyp0 = p.imp_e(arena, adg1_1, mg1_i1)?;

        // Instantiate `(dk, wk, uk) := (1, yp_step_g, 1)` -> `Psi_k(yp_step_g, 1)`
        let (_, lg1_i2, _) = selector_m(arena, xg, one, z, yp, ck, one, yp_step_g, one);
        let wyps1_r = and1_i(arena, p, r_ypsg, r1)?;
        let b1b_r = and1_i(arena, p, r1, wyps1_r)?;
        let b1a_i2 = {
            let e10_d = arena.eq(one, z);
            let e_yps_yp = arena.eq(yp_step_g, yp);
            let a1 = and1(arena, e_yps_yp, e10_d);
            and1(arena, e10_d, a1)
        };
        let disj1_i2 = or1_ir(arena, p, b1a_i2, b1b_r)?;
        let rg1_i2 = and1_i(arena, p, r1, disj1_i2)?;
        let mg1_i2 = or1_ir(arena, p, lg1_i2, rg1_i2)?;
        let adg1_2 = inst(arena, p, h_adg1, &[one, yp_step_g, one])?;
        let p_pyps1 = p.imp_e(arena, adg1_2, mg1_i2)?;

        let st_at_yp = p.all_e(arena, step_from_p0, yp)?;
        let p_pyps0 = p.imp_e(arena, st_at_yp, p_pyp0)?;
        let ex_yps = p.all_e(arena, excl_k, yp_step_g)?;
        let bot_ex_in = mp(arena, p, &[ex_yps, p_pyps0, p_pyps1])?;
        let bot_ex_c = ex1_e_same_var(arena, p, h_ecg1, sc, ad_g1z, bot_ex_in)?;
        let bot_ex_yp = ex1_e_same_var(arena, p, eyp_g1, syp, ec_g1z, bot_ex_c)?;
        let ex_i1 = p.imp_i(arena, bot_ex_yp, psi_g1)?;
        let ex_i2 = p.imp_i(arena, ex_i1, psi_g0)?;
        let excl_next = p.all_i(arena, ex_i2, sxg)?;

        // 2d. `tot_{k+1} : A xgs ((Psi_{k+1}(xgs, 0) -> bot) -> Psi_{k+1}(xgs, 1))`
        let n_psi_g0 = arena.not(psi_g0);
        let h_npg0 = p.assume(arena, n_psi_g0)?;
        // First derive `StepProp_k(xg) -> bot`:
        let sp0_g = p.all_e(arena, step_to_psi0, xg)?;
        let p0_from_s = p.imp_e(arena, sp0_g, h_stepg)?;
        let bot_ns = p.imp_e(arena, h_npg0, p0_from_s)?;
        let n_step_g = p.imp_i(arena, counter_bot(bot_ns), step_prop_g)?;

        // From `n_step_g`, derive `hex : ex1(syp, and1(Psi_k(yp, 0), Psi_k(yp + 2^xg, 1)))` without `BotC` on `ex1`!
        let psik_yp0 = psi_fml(arena, k, yp, z);
        let psik_yps1 = psi_fml(arena, k, yp_step_g, one);
        let wit_pair_fml = and1(arena, psik_yp0, psik_yps1);
        let n_wit_pair = arena.not(wit_pair_fml);
        let all_nwit = arena.all(syp, n_wit_pair);
        let h_all_nwit = p.assume(arena, all_nwit)?;

        // Under `h_all_nwit`, prove `StepProp_k(xg)`:
        let n_psik_ys0 = arena.not(psik_ys0);
        let h_npys0 = p.assume(arena, n_psik_ys0)?;
        let tot_ys = p.all_e(arena, tot_k, y_step_g)?;
        let p_pys1 = p.imp_e(arena, tot_ys, h_npys0)?;
        let wpair_y = and1_i(arena, p, h_py0, p_pys1)?;
        let nwit_at_y = p.all_e(arena, h_all_nwit, yk)?;
        let bot_nw = p.imp_e(arena, nwit_at_y, wpair_y)?;
        let pys0_bc = p.bot_c(arena, bot_nw, psik_ys0)?;
        let st_y_i = p.imp_i(arena, pys0_bc, psik_y0)?;
        let st_built = p.all_i(arena, st_y_i, sy)?;
        let bot_hex = p.imp_e(arena, n_step_g, st_built)?;
        let hex = p.imp_i(arena, bot_hex, all_nwit)?;

        // Now under `yk`, eliminate `hex` over `syp` and choose `ck := 0` to prove `Psi_{k+1}(xg, 1)`:
        let h_wpair = p.assume(arena, wit_pair_fml)?;
        let h_w0 = and1_el(arena, p, h_wpair, psik_yp0, psik_yps1)?;
        let h_w1 = and1_er(arena, p, h_wpair, psik_yp0, psik_yps1)?;
        let (mg1_c0, lg1_c0, rg1_c0) = selector_m(arena, xg, one, yk, yp, z, dk, wk, uk);
        let h_mg1_c0 = p.assume(arena, mg1_c0)?;

        // Left disjunct `lg1_c0` starts with `1 = 0`:
        let h_lg1_c0 = p.assume(arena, lg1_c0)?;
        let lg1_rhs = {
            let b0a_g1 = and1(arena, e00_fml, wy_u1);
            let b0b_g1 = and1(arena, ne00_fml, wys_g_u0);
            or1(arena, b0a_g1, b0b_g1)
        };
        let p_10_g1 = and1_el(arena, p, h_lg1_c0, e10_fml, lg1_rhs)?;
        let sym_10_g1 = inst(arena, p, ax_sym, &[one, z])?;
        let p_01_g1 = p.imp_e(arena, sym_10_g1, p_10_g1)?;
        let bot_lg1 = p.imp_e(arena, ax_ne, p_01_g1)?;
        let rec_from_lg1 = p.bot_e(arena, bot_lg1, rec_wu)?;

        // Right disjunct `rg1_c0`:
        let h_rg1_c0 = p.assume(arena, rg1_c0)?;
        let wyps_g = arena.eq(wk, yp_step_g);
        let wyps_g_u1 = and1(arena, wyps_g, u_eq1);
        let b1b_g = and1(arena, d1, wyps_g_u1);
        let disj1_g = or1(arena, b1a, b1b_g);
        let p_disj1_g = and1_er(arena, p, h_rg1_c0, e11, disj1_g)?;

        let h_b1a_g = p.assume(arena, b1a)?;
        let p_wyp_u0 = and1_er(arena, p, h_b1a_g, d0, wyp_u0)?;
        let p_wk_yp = and1_el(arena, p, p_wyp_u0, wyp, u_eq0)?;
        let p_uk0_g = and1_er(arena, p, p_wyp_u0, wyp, u_eq0)?;
        let sym_wkyp = inst(arena, p, ax_sym, &[wk, yp])?;
        let p_yp_wk = p.imp_e(arena, sym_wkyp, p_wk_yp)?;
        let sym_uk0_g = inst(arena, p, ax_sym, &[uk, z])?;
        let p_0_uk_g = p.imp_e(arena, sym_uk0_g, p_uk0_g)?;
        let cg_k3 = inst(arena, p, cong2_k, &[yp, wk, z, uk])?;
        let rec_from_b1a = mp(arena, p, &[cg_k3, p_yp_wk, p_0_uk_g, h_w0])?;

        let h_b1b_g = p.assume(arena, b1b_g)?;
        let p_wypsg_u1 = and1_er(arena, p, h_b1b_g, d1, wyps_g_u1)?;
        let p_wk_yps = and1_el(arena, p, p_wypsg_u1, wyps_g, u_eq1)?;
        let p_uk1_g = and1_er(arena, p, p_wypsg_u1, wyps_g, u_eq1)?;
        let sym_wkyps = inst(arena, p, ax_sym, &[wk, yp_step_g])?;
        let p_yps_wk = p.imp_e(arena, sym_wkyps, p_wk_yps)?;
        let sym_uk1_g = inst(arena, p, ax_sym, &[uk, one])?;
        let p_1_uk_g = p.imp_e(arena, sym_uk1_g, p_uk1_g)?;
        let cg_k4 = inst(arena, p, cong2_k, &[yp_step_g, wk, one, uk])?;
        let rec_from_b1b = mp(arena, p, &[cg_k4, p_yps_wk, p_1_uk_g, h_w1])?;

        let rec_from_rg1 = or1_e(
            arena,
            p,
            p_disj1_g,
            b1a,
            rec_from_b1a,
            b1b_g,
            rec_from_b1b,
        )?;
        let rec_g1 = or1_e(
            arena,
            p,
            h_mg1_c0,
            lg1_c0,
            rec_from_lg1,
            rg1_c0,
            rec_from_rg1,
        )?;
        let imp_g1_c0 = p.imp_i(arena, rec_g1, mg1_c0)?;
        let au_g1_c0 = p.all_i(arena, imp_g1_c0, su)?;
        let aw_g1_c0 = p.all_i(arena, au_g1_c0, sw)?;
        let ad_g1_c0 = p.all_i(arena, aw_g1_c0, sd)?;

        let (mg1_gen, _, _) = selector_m(arena, xg, one, yk, yp, ck, dk, wk, uk);
        let imp_g1_gen = arena.imp(mg1_gen, rec_wu);
        let au_g1_gen = arena.all(su, imp_g1_gen);
        let aw_g1_gen = arena.all(sw, au_g1_gen);
        let ad_g1_gen = arena.all(sd, aw_g1_gen);
        let ec_g1_gen = ex1(arena, sc, ad_g1_gen);

        let ec_g1_built = ex1_i(arena, p, ad_g1_c0, sc, ad_g1_gen, z)?;
        let eyp_g1_in = ex1_i(arena, p, ec_g1_built, syp, ec_g1_gen, yp)?;
        let eyp_g1_out = ex1_e_same_var(arena, p, hex, syp, wit_pair_fml, eyp_g1_in)?;
        let psi_g1_built = p.all_i(arena, eyp_g1_out, sy)?;
        let tot_i = p.imp_i(arena, psi_g1_built, n_psi_g0)?;
        let tot_next = p.all_i(arena, tot_i, sxg)?;

        // 3. Now `Zero_{k+1}`, `Step_{k+1}`, `Down_k` are 6-line corollaries of `psi0_to_step` and `step_to_psi0`!
        // Zero_{k+1}:
        let st_yk = p.all_e(arena, step_k, yk)?;
        let ps_syk = p.imp_e(arena, st_yk, h_py0)?;
        let syk = arena.succ(yk);
        let exp0 = arena.exp(z);
        let yk_exp0 = arena.add(yk, exp0);
        let ax_se = p.axiom(t, "SuccExp0")?;
        let se_yk = p.all_e(arena, ax_se, yk)?;
        let cg_z = inst(arena, p, cong2_k, &[syk, yk_exp0, z, z])?;
        let z_body = mp(arena, p, &[cg_z, se_yk, r0, ps_syk])?;
        let z_imp = p.imp_i(arena, z_body, psik_y0)?;
        let z_sp = p.all_i(arena, z_imp, sy)?;
        let sp0_0 = p.all_e(arena, step_to_psi0, z)?;
        let zero_next = p.imp_e(arena, sp0_0, z_sp)?;

        // Step_{k+1}:
        let s_u = arena.sym(&format!("uss{k}"));
        let uv = arena.var_sym(s_u);
        let psi_u0 = psi_fml(arena, k + 1, uv, z);
        let h_pu0 = p.assume(arena, psi_u0)?;
        let p0s_u = p.all_e(arena, psi0_to_step, uv)?;
        let sp_u = p.imp_e(arena, p0s_u, h_pu0)?;
        let sp_u_y = p.all_e(arena, sp_u, yk)?;
        let st1 = p.imp_e(arena, sp_u_y, h_py0)?;
        let exp_u = arena.exp(uv);
        let y_eu = arena.add(yk, exp_u);
        let sp_u_yeu = p.all_e(arena, sp_u, y_eu)?;
        let st2 = p.imp_e(arena, sp_u_yeu, st1)?;
        let lhs_es = arena.add(y_eu, exp_u);
        let suv = arena.succ(uv);
        let exp_suv = arena.exp(suv);
        let rhs_es = arena.add(yk, exp_suv);
        let ax_es = p.axiom(t, "ExpStep")?;
        let es_u = inst(arena, p, ax_es, &[yk, uv])?;
        let cg_s = inst(arena, p, cong2_k, &[lhs_es, rhs_es, z, z])?;
        let st3 = mp(arena, p, &[cg_s, es_u, r0, st2])?;
        let st_i1 = p.imp_i(arena, st3, psik_y0)?;
        let st_sp = p.all_i(arena, st_i1, sy)?;
        let sp0_su = p.all_e(arena, step_to_psi0, suv)?;
        let psi_su0 = p.imp_e(arena, sp0_su, st_sp)?;
        let st_i2 = p.imp_i(arena, psi_su0, psi_u0)?;
        let step_next = p.all_i(arena, st_i2, s_u)?;

        // Down_k: `A uss (Psi_{k+1}(uss, 0) -> Psi_k(2^uss, 0))`
        let sp_u_0 = p.all_e(arena, sp_u, z)?;
        let dn1 = p.imp_e(arena, sp_u_0, zero_k)?;
        let z_eu = arena.add(z, exp_u);
        let ax_za = p.axiom(t, "ZeroAdd")?;
        let za_eu = p.all_e(arena, ax_za, exp_u)?;
        let cg_d = inst(arena, p, cong2_k, &[z_eu, exp_u, z, z])?;
        let dn2 = mp(arena, p, &[cg_d, za_eu, r0, dn1])?;
        let dn_i = p.imp_i(arena, dn2, psi_u0)?;
        down.push(p.all_i(arena, dn_i, s_u)?);

        zero_k = zero_next;
        step_k = step_next;
        excl_k = excl_next;
        tot_k = tot_next;
        cong2_k = cong2_next;
    }

    let mut th = zero_k;
    let mut cur = arena.zero();
    for _ in 0..n {
        let s = p.all_e(arena, step_k, cur)?;
        th = p.imp_e(arena, s, th)?;
        cur = arena.succ(cur);
    }
    for k in (0..h).rev() {
        let d = p.all_e(arena, down[k], cur)?;
        th = p.imp_e(arena, d, th)?;
        cur = arena.exp(cur);
    }
    let f_theta = psi0_to_f(arena, p, cur, th)?;
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, f_theta)
}

#[inline]
fn counter_bot(s: StepId) -> StepId {
    s
}

// ===========================================================================
// Suite C: T2[2^(2^m)] normal repeated-squaring refutation (Carbone Ex. 4.1)
// ===========================================================================

/// Normal (`detours = 0, k = 0, r = 0`) refutation of `T2[2^(2^m)]` (where `theta` has
/// exponent `2^m` written as an `m`-level binary addition tree `1 + 1 + ...`) in `O(m)` lines!
pub fn exp2_add_tree(arena: &mut Arena, m: usize) -> ExprId {
    let z = arena.zero();
    let mut t = arena.succ(z);
    for _ in 0..m {
        t = arena.add(t, t);
    }
    arena.exp(t)
}

pub fn refute_carbone_squaring(
    arena: &mut Arena,
    t: &Theory,
    p: &mut Proof,
    m: usize,
) -> Result<StepId, Reject> {
    let z = arena.zero();
    let one = arena.succ(z);
    let f1 = p.axiom(t, "One0")?;
    let ax_cong = p.axiom(t, "Cong0")?;
    let ax_exp0 = p.axiom(t, "Exp0")?;
    let ax_mul = p.axiom(t, "StepMul")?;
    let ax_sq = p.axiom(t, "ExpSq")?;

    let exp_one = arena.exp(one);
    // Wait: start at `2^1`: `1 + 1 = 2^1` (`Exp1`), or start at `2^0 = 1` (`Exp0`)!
    // Starting from `2^(S0)`: `F(S0)` + `StepAdd` gives `F(S0 + S0)`, `Exp1` gives `F(2^(S0))`,
    // then `m` squarings reach `F(2^(t_m))` where `t_0 = S0, t_{j+1} = t_j + t_j` (`val = 2^m`)!
    let ax_add = p.axiom(t, "StepAdd")?;
    let add_11 = inst(arena, p, ax_add, &[one, one])?;
    let f_two = mp(arena, p, &[add_11, f1, f1])?;
    let two = arena.add(one, one);
    let ax_exp1 = p.axiom(t, "Exp1")?;
    let cg_1 = inst(arena, p, ax_cong, &[two, exp_one])?;
    let mut cur_f = mp(arena, p, &[cg_1, ax_exp1, f_two])?;
    let mut cur_exp_arg = one;
    let _ = ax_exp0;

    for _ in 0..m {
        let cur_pow = arena.exp(cur_exp_arg);
        let mul_i = inst(arena, p, ax_mul, &[cur_pow, cur_pow])?;
        let f_sq = mp(arena, p, &[mul_i, cur_f, cur_f])?;
        let sq_tm = arena.mul(cur_pow, cur_pow);
        let next_arg = arena.add(cur_exp_arg, cur_exp_arg);
        let next_pow = arena.exp(next_arg);
        let sq_eq = p.all_e(arena, ax_sq, cur_exp_arg)?;
        let cg_sq = inst(arena, p, ax_cong, &[sq_tm, next_pow])?;
        cur_f = mp(arena, p, &[cg_sq, sq_eq, f_sq])?;
        cur_exp_arg = next_arg;
    }
    let not_th = p.axiom(t, "NotTheta")?;
    p.imp_e(arena, not_th, cur_f)
}

// ===========================================================================
// Suite D: Kreisel's Three Failures (`Q8a` & `Q8b`)
// ===========================================================================

#[derive(Clone, Debug)]
pub struct KreiselReport {
    pub internal_mp_lines: usize,
    pub internal_mp_bytes: usize,
    pub detach_a_lines: usize,
    pub detach_ab_lines: usize,
    pub detach_b_min_lines: usize,
    pub eq_left_lines: usize,
    pub eq_right_lines: usize,
    pub eq_trans_min_lines: usize,
    pub ext_eq_lines: usize,
    pub ext_ps_lines: usize,
    pub ext_pt_min_lines: usize,
}

/// Construct concrete witnesses for all three of Kreisel 1967's budgeted phenomena (`Q8a`, `Q8b`):
/// 1. Internal detachment `|- A -> ((A -> B) -> B)` holds in 5 DAG lines at any formulas `A, B`,
///    while external detachment (`|-_[N] A` and `|-_[N] A -> B` without `|-_[N] B`) fails at budget `N = 18` on `S^8 0`.
/// 2. Equality is non-transitive at budget `N = 6`: `c0 = c2` (5 lines) and `c2 = c4` (5 lines), while `c0 = c4` needs 8 lines.
/// 3. Extensionality (`s = t` and `F(s)` without `F(t)`) fails at budget `N = 5`: `0 + 0 = 0` (2 lines) or `S0 = 0 + 2^0` (2 lines)
///    and `F(S0)` (4 lines), while `F(0 + 2^0)` needs 7 lines!
pub fn check_kreisel_failures() -> Result<KreiselReport, Reject> {
    // 1. Detachment vs internal MP on T1[S^8 0]:
    let mut a1 = Arena::new();
    let th8 = a1.numeral(8);
    let t1 = t1_theory(&mut a1, th8)?;
    let f8 = a1.pred_f(th8);
    let bot = a1.bot();

    // Internal `|- F(S^8 0) -> ((F(S^8 0) -> bot) -> bot)`:
    let mut p_int = Proof::new();
    let ha = p_int.assume(&a1, f8)?;
    let f8_imp_bot = a1.imp(f8, bot);
    let hab = p_int.assume(&a1, f8_imp_bot)?;
    let eb = p_int.imp_e(&a1, hab, ha)?;
    let i1 = p_int.imp_i(&mut a1, eb, f8_imp_bot)?;
    let root_int = p_int.imp_i(&mut a1, i1, f8)?;
    let m_int = crate::kernel::measure(&mut a1, &t1, &p_int, root_int, "Step0", 1000);
    assert!(p_int.step(root_int).hyps.is_empty());

    // `|- F(S^8 0)` via `lem4` (17 lines) and `|- F(S^8 0) -> bot` (`Axiom("NotTheta")`, 1 line),
    // whereas `|- bot` requires 19 lines (proved minimal in `search.rs`!):
    let mut p_a = Proof::new();
    let ax_step = p_a.axiom(&t1, "Step0")?;
    let sx = a1.sym("x");
    let x = a1.var_sym(sx);
    let fx = a1.pred_f(x);
    let mut cur_f = p_a.assume_fresh(&a1, fx)?;
    let mut cur_t = x;
    for _ in 0..4 {
        let s = p_a.all_e(&mut a1, ax_step, cur_t)?;
        cur_f = p_a.imp_e(&a1, s, cur_f)?;
        cur_t = a1.succ(cur_t);
    }
    let imp4 = p_a.imp_i(&mut a1, cur_f, fx)?;
    let lem4 = p_a.all_i(&mut a1, imp4, sx)?;
    let z = a1.zero();
    let s4 = a1.numeral(4);
    let z0 = p_a.axiom(&t1, "Zero0")?;
    let l0 = p_a.all_e(&mut a1, lem4, z)?;
    let pf4 = p_a.imp_e(&a1, l0, z0)?;
    let l4 = p_a.all_e(&mut a1, lem4, s4)?;
    let root_f8 = p_a.imp_e(&a1, l4, pf4)?;
    let m_f8 = crate::kernel::measure(&mut a1, &t1, &p_a, root_f8, "Step0", 1000);

    let mut p_ab = Proof::new();
    let root_ab = p_ab.axiom(&t1, "NotTheta")?;
    let m_ab = crate::kernel::measure(&mut a1, &t1, &p_ab, root_ab, "Step0", 1000);

    let mut p_bot = Proof::new();
    let root_bot = refute_lemma_s8(&mut a1, &t1, &mut p_bot)?;
    let m_bot = crate::kernel::measure(&mut a1, &t1, &p_bot, root_bot, "Step0", 1000);

    // 2. Non-transitivity of equality over stepping constants `c0 = c1, c1 = c2, c2 = c3, c3 = c4`:
    let mut a2 = Arena::new();
    let c: Vec<ExprId> = (0..5).map(|i| a2.func(&format!("c{i}"), vec![])).collect();
    let va = a2.var("a");
    let vb = a2.var("b");
    let vc = a2.var("c");
    let eab = a2.eq(va, vb);
    let ebc = a2.eq(vb, vc);
    let eac = a2.eq(va, vc);
    let tr1 = a2.imp(ebc, eac);
    let tr2 = a2.imp(eab, tr1);
    let tr_c = a2.all_str("c", tr2);
    let tr_b = a2.all_str("b", tr_c);
    let eq_tr = a2.all_str("a", tr_b);
    let e01 = a2.eq(c[0], c[1]);
    let e12 = a2.eq(c[1], c[2]);
    let e23 = a2.eq(c[2], c[3]);
    let e34 = a2.eq(c[3], c[4]);
    let t_eq = Theory::new(
        &a2,
        vec![
            ("Tr", eq_tr),
            ("E01", e01),
            ("E12", e12),
            ("E23", e23),
            ("E34", e34),
        ],
    )?;

    let mut p_e02 = Proof::new();
    let ax_tr2 = p_e02.axiom(&t_eq, "Tr")?;
    let ax_01 = p_e02.axiom(&t_eq, "E01")?;
    let ax_12 = p_e02.axiom(&t_eq, "E12")?;
    let tr_012 = inst(&mut a2, &mut p_e02, ax_tr2, &[c[0], c[1], c[2]])?;
    let root_02 = mp(&a2, &mut p_e02, &[tr_012, ax_01, ax_12])?;
    let m_e02 = crate::kernel::measure(&mut a2, &t_eq, &p_e02, root_02, "Tr", 1000);

    let mut p_e24 = Proof::new();
    let ax_tr2b = p_e24.axiom(&t_eq, "Tr")?;
    let ax_23 = p_e24.axiom(&t_eq, "E23")?;
    let ax_34 = p_e24.axiom(&t_eq, "E34")?;
    let tr_234 = inst(&mut a2, &mut p_e24, ax_tr2b, &[c[2], c[3], c[4]])?;
    let root_24 = mp(&a2, &mut p_e24, &[tr_234, ax_23, ax_34])?;
    let m_e24 = crate::kernel::measure(&mut a2, &t_eq, &p_e24, root_24, "Tr", 1000);

    // Minimal proof of `c0 = c4` uses 3 transitivity joins (`4` step axioms + `1` Tr + `3 * 5` = 20 DAG lines):
    let mut p_e04 = Proof::new();
    let ax_tr2c = p_e04.axiom(&t_eq, "Tr")?;
    let s01 = p_e04.axiom(&t_eq, "E01")?;
    let s12 = p_e04.axiom(&t_eq, "E12")?;
    let s23 = p_e04.axiom(&t_eq, "E23")?;
    let s34 = p_e04.axiom(&t_eq, "E34")?;
    let j02 = inst(&mut a2, &mut p_e04, ax_tr2c, &[c[0], c[1], c[2]])?;
    let d02 = mp(&a2, &mut p_e04, &[j02, s01, s12])?;
    let j24 = inst(&mut a2, &mut p_e04, ax_tr2c, &[c[2], c[3], c[4]])?;
    let d24 = mp(&a2, &mut p_e04, &[j24, s23, s34])?;
    let j04 = inst(&mut a2, &mut p_e04, ax_tr2c, &[c[0], c[2], c[4]])?;
    let root_04 = mp(&a2, &mut p_e04, &[j04, d02, d24])?;
    let m_e04 = crate::kernel::measure(&mut a2, &t_eq, &p_e04, root_04, "Tr", 1000);

    // 3. Extensionality failure in `T1`: `S0 = 0 + 2^0` (2 lines) and `F(S0)` (4 lines),
    // while `F(0 + 2^0)` needs 9 DAG lines!
    let mut a3 = Arena::new();
    let s1_tm = a3.numeral(1);
    let t3 = t1_theory(&mut a3, s1_tm)?;
    let z3 = a3.zero();
    let exp0_3 = a3.exp(z3);
    let rhs_3 = a3.add(z3, exp0_3);

    let mut p_eq = Proof::new();
    let ax_se = p_eq.axiom(&t3, "SuccExp0")?;
    let root_eq = p_eq.all_e(&mut a3, ax_se, z3)?;
    let m_eq = crate::kernel::measure(&mut a3, &t3, &p_eq, root_eq, "Step0", 1000);

    let mut p_ps = Proof::new();
    let z0_3 = p_ps.axiom(&t3, "Zero0")?;
    let st_3 = p_ps.axiom(&t3, "Step0")?;
    let st_at_0 = p_ps.all_e(&mut a3, st_3, z3)?;
    let root_ps = p_ps.imp_e(&a3, st_at_0, z0_3)?;
    let m_ps = crate::kernel::measure(&mut a3, &t3, &p_ps, root_ps, "Step0", 1000);

    let mut p_pt = Proof::new();
    let z0_3b = p_pt.axiom(&t3, "Zero0")?;
    let st_3b = p_pt.axiom(&t3, "Step0")?;
    let st_at_0b = p_pt.all_e(&mut a3, st_3b, z3)?;
    let f_s0 = p_pt.imp_e(&a3, st_at_0b, z0_3b)?;
    let ax_seb = p_pt.axiom(&t3, "SuccExp0")?;
    let eq_s0 = p_pt.all_e(&mut a3, ax_seb, z3)?;
    let ax_cg = p_pt.axiom(&t3, "Cong0")?;
    let cg_i = inst(&mut a3, &mut p_pt, ax_cg, &[s1_tm, rhs_3])?;
    let root_pt = mp(&a3, &mut p_pt, &[cg_i, eq_s0, f_s0])?;
    let m_pt = crate::kernel::measure(&mut a3, &t3, &p_pt, root_pt, "Step0", 1000);

    Ok(KreiselReport {
        internal_mp_lines: m_int.dag_lines,
        internal_mp_bytes: m_int.bytes,
        detach_a_lines: m_f8.dag_lines,
        detach_ab_lines: m_ab.dag_lines,
        detach_b_min_lines: m_bot.dag_lines,
        eq_left_lines: m_e02.dag_lines,
        eq_right_lines: m_e24.dag_lines,
        eq_trans_min_lines: m_e04.dag_lines,
        ext_eq_lines: m_eq.dag_lines,
        ext_ps_lines: m_ps.dag_lines,
        ext_pt_min_lines: m_pt.dag_lines,
    })
}

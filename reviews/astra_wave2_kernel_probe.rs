use feasnum_kernel::arena::Arena;
use feasnum_kernel::kernel::{measure, Proof, Reject, Theory};
use feasnum_kernel::stream::{encode_stream, verify_stream};

fn main() -> Result<(), Reject> {
    let mut a = Arena::new();
    let t = Theory::new(&a, vec![])?;
    let mut p = Proof::new();
    let v = a.sym("x");
    let u = a.sym("y");
    let x = a.var_sym(v);
    let y = a.var_sym(u);
    let sx = a.succ(x);
    let fx = a.pred_f(x);
    let fsx = a.pred_f(sx);
    let fy = a.pred_f(y);
    let premise = p.assume(&a, fsx)?;
    let existential = p.ex_i(&mut a, premise, u, fy, sx)?;
    let conditional = p.imp_i(&mut a, existential, fsx)?;
    let closed = p.all_i(&mut a, conditional, v)?;
    let ex = measure(&mut a, &t, &p, closed, "unused", 10);
    println!("exists witness S(x), reported tree weight {:?}", ex.wdc_tree_depth_weight);

    // A = forall x F(x), D = forall x (F(Sx) -> F(x)).
    // Under D, build L : A -> A by instantiating A at S(x).
    // The input binder of L must sit one level above its output binder.
    let all = a.all(v, fx);
    let body = a.imp(fsx, fx);
    let downward = a.all(v, body);
    let h = p.assume(&a, all)?;
    let d = p.assume(&a, downward)?;
    let inst = p.all_e(&mut a, h, sx)?;
    let back = p.all_e(&mut a, d, x)?;
    let lowered = p.imp_e(&a, back, inst)?;
    let generalized = p.all_i(&mut a, lowered, v)?;
    let lemma = p.imp_i(&mut a, generalized, all)?;
    let pair = p.and_i(&mut a, lemma, d)?;
    let projected = p.and_el(&a, pair)?;

    for (label, proof_of_lemma) in [("direct", lemma), ("projected", projected)] {
        let first = p.imp_e(&a, proof_of_lemma, h)?;
        let second = p.imp_e(&a, proof_of_lemma, first)?;
        let result = p.imp_i(&mut a, second, all)?;
        let result = p.imp_i(&mut a, result, downward)?;
        let m = measure(&mut a, &t, &p, result, "unused", 10);
        let bytes = encode_stream(&a, &t, &p, result);
        let (b, _, replay, root) = verify_stream(&bytes, None, |arena| Theory::new(arena, vec![]))?;
        assert!(replay.step(root).hyps.is_empty());
        assert_eq!(b.fmt_expr(replay.step(root).concl), a.fmt_expr(p.step(result).concl));
        println!("{label}: wdc_dag={}, FNP1={} bytes, closed replay", m.wdc_dag, bytes.len());
    }
    Ok(())
}

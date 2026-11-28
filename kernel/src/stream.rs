//! Design 1 (`ZF_n`): flat Metamath/MM0-style binary proof stream and standalone
//! one-pass linear-time, recursion-free verifier.
//!
//! Stream format:
//! - Magic `b"FNP1"` (4 bytes)
//! - Symbol count `nsym` (LEB128), followed by `nsym` length-prefixed UTF-8 names
//!   (reserved indices `0..6` are fixed to `0, S, +, *, exp, log2`; extra symbols follow)
//! - Command stream until EOF:
//!   * `0x01..0x0C`: build an `ExprId` from previously built `ExprId`s / `SymId`s
//!   * `0x10..0x22`: check and append a `StepId` rule application
//!   The proof's root is the final `StepId` emitted before EOF.

use crate::arena::{Arena, ExprId, SymId, Tag};
use crate::kernel::{reachable_postorder, Proof, Reject, Rule, StepId, Theory};
use std::collections::HashMap;

const MAGIC: &[u8; 4] = b"FNP1";

fn write_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn read_u32(buf: &[u8], pos: &mut usize) -> Result<u32, Reject> {
    let mut result = 0u32;
    let mut shift = 0u32;
    loop {
        if *pos >= buf.len() {
            return Err(Reject("stream: unexpected EOF in varint".into()));
        }
        let byte = buf[*pos];
        *pos += 1;
        if shift >= 28 && (byte & 0xF0) != 0 {
            return Err(Reject("stream: varint overflow".into()));
        }
        result |= u32::from(byte & 0x7F) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
}

/// Encode only the reachable expression & proof DAG of `root` into a self-contained byte stream.
pub fn encode_stream(
    arena: &Arena,
    _theory: &Theory,
    proof: &Proof,
    root: StepId,
) -> Vec<u8> {
    let step_order = reachable_postorder(proof, root);

    // Collect all ExprIds referenced by reachable steps in post-order.
    let mut expr_roots: Vec<ExprId> = Vec::new();
    for &sid in &step_order {
        let st = proof.step(sid);
        expr_roots.push(st.concl);
        for &h in &st.hyps {
            expr_roots.push(h);
        }
        match st.rule {
            Rule::Assume(a) => expr_roots.push(a),
            Rule::ImpI { discharged, .. } => expr_roots.push(discharged),
            Rule::OrIL { right_fml, .. } => expr_roots.push(right_fml),
            Rule::OrIR { left_fml, .. } => expr_roots.push(left_fml),
            Rule::OrE {
                left_hyp,
                right_hyp,
                ..
            } => {
                expr_roots.push(left_hyp);
                expr_roots.push(right_hyp);
            }
            Rule::IffI {
                fwd_hyp, bwd_hyp, ..
            } => {
                expr_roots.push(fwd_hyp);
                expr_roots.push(bwd_hyp);
            }
            Rule::AllE { term, .. } => expr_roots.push(term),
            Rule::ExI {
                body_fml, witness, ..
            } => {
                expr_roots.push(body_fml);
                expr_roots.push(witness);
            }
            Rule::ExE { case_hyp, .. } => expr_roots.push(case_hyp),
            Rule::BotE { target, .. } | Rule::BotC { target, .. } => expr_roots.push(target),
            _ => {}
        }
    }

    let mut expr_order: Vec<ExprId> = Vec::new();
    let mut seen_expr: HashMap<ExprId, u32> = HashMap::new();
    let mut estack: Vec<(ExprId, bool)> = expr_roots.into_iter().rev().map(|e| (e, false)).collect();
    while let Some((cur, done)) = estack.pop() {
        if done {
            if !seen_expr.contains_key(&cur) {
                let idx = expr_order.len() as u32;
                seen_expr.insert(cur, idx);
                expr_order.push(cur);
            }
            continue;
        }
        if seen_expr.contains_key(&cur) {
            continue;
        }
        estack.push((cur, true));
        for &c in arena.node(cur).args.iter().rev() {
            if !seen_expr.contains_key(&c) {
                estack.push((c, false));
            }
        }
    }

    // Collect needed SymIds.
    let mut sym_remap: HashMap<SymId, u32> = HashMap::new();
    let mut sym_list: Vec<SymId> = Vec::new();
    let need_sym = |s: SymId, map: &mut HashMap<SymId, u32>, list: &mut Vec<SymId>| {
        map.entry(s).or_insert_with(|| {
            let id = list.len() as u32;
            list.push(s);
            id
        });
    };
    for &eid in &expr_order {
        match arena.node(eid).tag {
            Tag::Var(s) | Tag::Fn(s) | Tag::All(s) | Tag::Ex(s) => {
                need_sym(s, &mut sym_remap, &mut sym_list)
            }
            _ => {}
        }
    }
    for &sid in &step_order {
        match proof.step(sid).rule {
            Rule::AllI { var, .. }
            | Rule::ExI { var, .. }
            | Rule::ExE {
                witness_var: var, ..
            } => need_sym(var, &mut sym_remap, &mut sym_list),
            _ => {}
        }
    }

    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    write_u32(&mut out, sym_list.len() as u32);
    for &s in &sym_list {
        let bytes = arena.sym_name(s).as_bytes();
        write_u32(&mut out, bytes.len() as u32);
        out.extend_from_slice(bytes);
    }

    for &eid in &expr_order {
        let n = arena.node(eid);
        match n.tag {
            Tag::Var(s) => {
                out.push(0x01);
                write_u32(&mut out, sym_remap[&s]);
            }
            Tag::Fn(s) => {
                out.push(0x02);
                write_u32(&mut out, sym_remap[&s]);
                write_u32(&mut out, n.args.len() as u32);
                for &c in &n.args {
                    write_u32(&mut out, seen_expr[&c]);
                }
            }
            Tag::Bot => out.push(0x03),
            Tag::PredF => {
                out.push(0x04);
                write_u32(&mut out, seen_expr[&n.args[0]]);
            }
            Tag::Eq => {
                out.push(0x05);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::Le => {
                out.push(0x06);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::Imp => {
                out.push(0x07);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::And => {
                out.push(0x08);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::Or => {
                out.push(0x09);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::Iff => {
                out.push(0x0A);
                write_u32(&mut out, seen_expr[&n.args[0]]);
                write_u32(&mut out, seen_expr[&n.args[1]]);
            }
            Tag::All(s) => {
                out.push(0x0B);
                write_u32(&mut out, sym_remap[&s]);
                write_u32(&mut out, seen_expr[&n.args[0]]);
            }
            Tag::Ex(s) => {
                out.push(0x0C);
                write_u32(&mut out, sym_remap[&s]);
                write_u32(&mut out, seen_expr[&n.args[0]]);
            }
        }
    }

    let mut step_remap: HashMap<StepId, u32> = HashMap::new();
    for (new_idx, &sid) in step_order.iter().enumerate() {
        step_remap.insert(sid, new_idx as u32);
        match proof.step(sid).rule {
            Rule::Assume(a) => {
                out.push(0x10);
                write_u32(&mut out, seen_expr[&a]);
            }
            Rule::Axiom(ax_idx) => {
                out.push(0x11);
                write_u32(&mut out, u32::from(ax_idx));
            }
            Rule::ImpI { body, discharged } => {
                out.push(0x12);
                write_u32(&mut out, step_remap[&body]);
                write_u32(&mut out, seen_expr[&discharged]);
            }
            Rule::ImpE { major, minor } => {
                out.push(0x13);
                write_u32(&mut out, step_remap[&major]);
                write_u32(&mut out, step_remap[&minor]);
            }
            Rule::AndI { left, right } => {
                out.push(0x14);
                write_u32(&mut out, step_remap[&left]);
                write_u32(&mut out, step_remap[&right]);
            }
            Rule::AndEL { prem } => {
                out.push(0x15);
                write_u32(&mut out, step_remap[&prem]);
            }
            Rule::AndER { prem } => {
                out.push(0x16);
                write_u32(&mut out, step_remap[&prem]);
            }
            Rule::OrIL { left, right_fml } => {
                out.push(0x17);
                write_u32(&mut out, step_remap[&left]);
                write_u32(&mut out, seen_expr[&right_fml]);
            }
            Rule::OrIR { left_fml, right } => {
                out.push(0x18);
                write_u32(&mut out, seen_expr[&left_fml]);
                write_u32(&mut out, step_remap[&right]);
            }
            Rule::OrE {
                major,
                left_case,
                left_hyp,
                right_case,
                right_hyp,
            } => {
                out.push(0x19);
                write_u32(&mut out, step_remap[&major]);
                write_u32(&mut out, step_remap[&left_case]);
                write_u32(&mut out, seen_expr[&left_hyp]);
                write_u32(&mut out, step_remap[&right_case]);
                write_u32(&mut out, seen_expr[&right_hyp]);
            }
            Rule::IffI {
                fwd,
                fwd_hyp,
                bwd,
                bwd_hyp,
            } => {
                out.push(0x1A);
                write_u32(&mut out, step_remap[&fwd]);
                write_u32(&mut out, seen_expr[&fwd_hyp]);
                write_u32(&mut out, step_remap[&bwd]);
                write_u32(&mut out, seen_expr[&bwd_hyp]);
            }
            Rule::IffEL { iff, left } => {
                out.push(0x1B);
                write_u32(&mut out, step_remap[&iff]);
                write_u32(&mut out, step_remap[&left]);
            }
            Rule::IffER { iff, right } => {
                out.push(0x1C);
                write_u32(&mut out, step_remap[&iff]);
                write_u32(&mut out, step_remap[&right]);
            }
            Rule::AllI { body, var } => {
                out.push(0x1D);
                write_u32(&mut out, step_remap[&body]);
                write_u32(&mut out, sym_remap[&var]);
            }
            Rule::AllE { prem, term } => {
                out.push(0x1E);
                write_u32(&mut out, step_remap[&prem]);
                write_u32(&mut out, seen_expr[&term]);
            }
            Rule::ExI {
                prem,
                var,
                body_fml,
                witness,
            } => {
                out.push(0x1F);
                write_u32(&mut out, step_remap[&prem]);
                write_u32(&mut out, sym_remap[&var]);
                write_u32(&mut out, seen_expr[&body_fml]);
                write_u32(&mut out, seen_expr[&witness]);
            }
            Rule::ExE {
                major,
                case_step,
                witness_var,
                case_hyp,
            } => {
                out.push(0x20);
                write_u32(&mut out, step_remap[&major]);
                write_u32(&mut out, step_remap[&case_step]);
                write_u32(&mut out, sym_remap[&witness_var]);
                write_u32(&mut out, seen_expr[&case_hyp]);
            }
            Rule::BotE { prem, target } => {
                out.push(0x21);
                write_u32(&mut out, step_remap[&prem]);
                write_u32(&mut out, seen_expr[&target]);
            }
            Rule::BotC { body, target } => {
                out.push(0x22);
                write_u32(&mut out, step_remap[&body]);
                write_u32(&mut out, seen_expr[&target]);
            }
        }
    }
    out
}

/// Verify a Design 1 byte stream in one linear pass against `theory_builder` (which
/// constructs the theory's closed axioms in the fresh `Arena`).
pub fn verify_stream<F>(
    bytes: &[u8],
    max_bytes: Option<usize>,
    theory_builder: F,
) -> Result<(Arena, Theory, Proof, StepId), Reject>
where
    F: FnOnce(&mut Arena) -> Result<Theory, Reject>,
{
    if let Some(limit) = max_bytes {
        if bytes.len() > limit {
            return Err(Reject(format!(
                "stream length {} exceeds budget {}",
                bytes.len(),
                limit
            )));
        }
    }
    if bytes.len() < 4 || &bytes[..4] != MAGIC {
        return Err(Reject("stream: bad magic".into()));
    }
    let mut pos = 4usize;
    let mut arena = Arena::new();
    let nsym = read_u32(bytes, &mut pos)? as usize;
    let mut syms: Vec<SymId> = Vec::with_capacity(nsym);
    for _ in 0..nsym {
        let slen = read_u32(bytes, &mut pos)? as usize;
        if pos + slen > bytes.len() {
            return Err(Reject("stream: truncated symbol".into()));
        }
        let s = std::str::from_utf8(&bytes[pos..pos + slen])
            .map_err(|_| Reject("stream: invalid utf8 symbol".into()))?;
        pos += slen;
        syms.push(arena.sym(s));
    }

    let theory = theory_builder(&mut arena)?;
    let mut proof = Proof::new();
    let mut exprs: Vec<ExprId> = Vec::new();
    let mut steps: Vec<StepId> = Vec::new();

    let get_sym = |idx: u32, syms: &[SymId]| -> Result<SymId, Reject> {
        syms.get(idx as usize)
            .copied()
            .ok_or_else(|| Reject("stream: symbol index out of bounds".into()))
    };
    let get_expr = |idx: u32, exprs: &[ExprId]| -> Result<ExprId, Reject> {
        exprs
            .get(idx as usize)
            .copied()
            .ok_or_else(|| Reject("stream: expr index out of bounds".into()))
    };
    let get_step = |idx: u32, steps: &[StepId]| -> Result<StepId, Reject> {
        steps
            .get(idx as usize)
            .copied()
            .ok_or_else(|| Reject("stream: step index out of bounds".into()))
    };

    while pos < bytes.len() {
        let op = bytes[pos];
        pos += 1;
        match op {
            0x01 => {
                let s = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                exprs.push(arena.var_sym(s));
            }
            0x02 => {
                let s = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                let arity = read_u32(bytes, &mut pos)? as usize;
                let mut args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    let c = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                    if !arena.is_term(c) {
                        return Err(Reject("stream: Fn argument is not a term".into()));
                    }
                    args.push(c);
                }
                exprs.push(arena.mk(Tag::Fn(s), args));
            }
            0x03 => exprs.push(arena.bot()),
            0x04 => {
                let t = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                if !arena.is_term(t) {
                    return Err(Reject("stream: PredF arg is not a term".into()));
                }
                exprs.push(arena.pred_f(t));
            }
            0x05 | 0x06 => {
                let a = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let b = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                if !arena.is_term(a) || !arena.is_term(b) {
                    return Err(Reject("stream: Eq/Le arg is not a term".into()));
                }
                exprs.push(if op == 0x05 {
                    arena.eq(a, b)
                } else {
                    arena.le(a, b)
                });
            }
            0x07..=0x0A => {
                let a = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let b = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                if !arena.is_formula(a) || !arena.is_formula(b) {
                    return Err(Reject("stream: binary connective arg is not a formula".into()));
                }
                let e = match op {
                    0x07 => arena.imp(a, b),
                    0x08 => arena.and(a, b),
                    0x09 => arena.or(a, b),
                    _ => arena.iff(a, b),
                };
                exprs.push(e);
            }
            0x0B | 0x0C => {
                let s = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                let body = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                if !arena.is_formula(body) {
                    return Err(Reject("stream: quantifier body is not a formula".into()));
                }
                exprs.push(if op == 0x0B {
                    arena.all(s, body)
                } else {
                    arena.ex(s, body)
                });
            }
            0x10 => {
                let a = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.assume_fresh(&arena, a)?);
            }
            0x11 => {
                let idx = u16::try_from(read_u32(bytes, &mut pos)?)
                    .map_err(|_| Reject("stream: axiom idx overflow".into()))?;
                steps.push(proof.axiom_idx(&theory, idx)?);
            }
            0x12 => {
                let body = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let dis = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.imp_i(&mut arena, body, dis)?);
            }
            0x13 => {
                let maj = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let min = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.imp_e(&arena, maj, min)?);
            }
            0x14 => {
                let l = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let r = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.and_i(&mut arena, l, r)?);
            }
            0x15 => {
                let p = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.and_el(&arena, p)?);
            }
            0x16 => {
                let p = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.and_er(&arena, p)?);
            }
            0x17 => {
                let l = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let rf = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.or_il(&mut arena, l, rf)?);
            }
            0x18 => {
                let lf = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let r = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.or_ir(&mut arena, lf, r)?);
            }
            0x19 => {
                let maj = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let lc = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let lh = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let rc = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let rh = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.or_e(&arena, maj, lc, lh, rc, rh)?);
            }
            0x1A => {
                let fwd = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let fh = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let bwd = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let bh = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.iff_i(&mut arena, fwd, fh, bwd, bh)?);
            }
            0x1B => {
                let iff = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let l = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.iff_el(&arena, iff, l)?);
            }
            0x1C => {
                let iff = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let r = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                steps.push(proof.iff_er(&arena, iff, r)?);
            }
            0x1D => {
                let body = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let v = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                steps.push(proof.all_i(&mut arena, body, v)?);
            }
            0x1E => {
                let prem = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let t = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.all_e(&mut arena, prem, t)?);
            }
            0x1F => {
                let prem = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let v = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                let bf = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                let w = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.ex_i(&mut arena, prem, v, bf, w)?);
            }
            0x20 => {
                let maj = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let cs = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let wv = get_sym(read_u32(bytes, &mut pos)?, &syms)?;
                let ch = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.ex_e(&mut arena, maj, cs, wv, ch)?);
            }
            0x21 => {
                let p = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let t = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.bot_e(&arena, p, t)?);
            }
            0x22 => {
                let b = get_step(read_u32(bytes, &mut pos)?, &steps)?;
                let t = get_expr(read_u32(bytes, &mut pos)?, &exprs)?;
                steps.push(proof.bot_c(&mut arena, b, t)?);
            }
            _ => return Err(Reject(format!("stream: unknown opcode 0x{op:02x}"))),
        }
    }

    let root = *steps
        .last()
        .ok_or_else(|| Reject("stream: proof contains zero steps".into()))?;
    Ok((arena, theory, proof, root))
}

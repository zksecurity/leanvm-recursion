// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Diagnostic child of the unchanged pinned whir module.
use super::*;
use std::{fs, path::Path};
fn value(i: u64) -> F192 {
    F192::new(0x123456789abcdef0u64.wrapping_add(31 * i),
        0xfedcba9876543210u64.wrapping_add(i * i),
        0x8000000000000001u64.wrapping_add(17 * i))
}
fn push(out: &mut Vec<F192>, message: SumcheckMessage) {
    out.extend([message.u_0, message.u_2]);
}
fn induced(log_cols: usize, queries: &[usize], lambda: F192) -> Vec<F192> {
    let rows = vec![F192::ZERO; queries.len()];
    crate::whir_induce::induce_sumcheck_poly(log_cols,
        &eval_sk_at_vks(log_cols), &rows, &[], queries, &powers(lambda, queries.len())).0
}
pub fn run(output: &Path) {
    let mut out = Vec::new();
    let f: Vec<_> = (0..16).map(|i| F192::new(i, 0, 0)).collect();
    let b: Vec<_> = (0..16).map(value).collect();
    push(&mut out, round_msg_lsb::<false>(&f, &b).0);
    let (f, b, residual) = fold_and_msg_lsb(&f, &b, value(29));
    push(&mut out, residual);
    let ood = build_eq_table_ext(&(31..34).map(value).collect::<Vec<_>>());
    let (intro, answer) = round_msg_lsb::<true>(&f, &ood);
    out.push(answer);
    push(&mut out, intro);
    let lambda = value(3);
    let query = induced(3, &[0, 1, 0], lambda);
    push(&mut out, round_msg_lsb::<false>(&f, &query).0);
    let b: Vec<_> = b.iter().zip(&ood).zip(&query)
        .map(|((&r, &o), &q)| r + lambda * o + lambda * lambda * q).collect();
    let (f, b, residual) = fold_and_msg_lsb(&f, &b, value(7));
    push(&mut out, residual);
    out.extend_from_slice(&f);
    let lambda = value(13);
    let query = induced(2, &[0, 1, 2], lambda);
    push(&mut out, round_msg_lsb::<false>(&f, &query).0);
    let b: Vec<_> = b.iter().zip(&query).map(|(&r, &q)| r + lambda * q).collect();
    push(&mut out, fold_and_msg_lsb(&f, &b, value(17)).2);
    let bytes: Vec<_> = out.iter().flat_map(|x| [x.c0, x.c1, x.c2])
        .flat_map(u64::to_le_bytes).collect();
    fs::create_dir_all(output).unwrap();
    fs::write(output.join("whir-rounds.bin"), bytes).unwrap();
}

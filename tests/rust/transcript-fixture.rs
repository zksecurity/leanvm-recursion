// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Produce a one-step proof and verify it with the unmodified pinned crates.
use leanvm_core::cpu::{Op, Program, prove, public_input_bytes, scalar_proof, verify};
use primitives::field::F192;
use std::collections::HashMap;
fn main() {
    let out = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir_all(&out).unwrap();
    let program = Program::assemble(
        vec![
            Op::Set {
                o: 2,
                k: F192::new(7, 0, 0),
            },
            Op::Set {
                o: 3,
                k: F192::ZERO,
            },
        ],
        HashMap::new(),
        4,
    );
    let input = [F192::ZERO; 2];
    let (proof, stats) = prove(&program, input, 1).unwrap();
    let summary = verify(&program, &input, &proof).unwrap();
    let table = leanvm_core::cpu::layout::bytecode_table(&program.prog);
    let table_bytes: Vec<_> = table.iter().flat_map(|w| w.0.to_le_bytes()).collect();
    std::fs::write(out.join("bytecode.bin"), table_bytes).unwrap();
    std::fs::write(out.join("public_input.bin"), public_input_bytes(&input)).unwrap();
    let scalar = scalar_proof(&proof);
    let stream: Vec<_> = scalar
        .stream
        .iter()
        .flat_map(|w| [w.c0, w.c1, w.c2])
        .flat_map(u64::to_le_bytes)
        .collect();
    std::fs::write(out.join("stream.bin"), stream).unwrap();
    let mut openings = Vec::new();
    for path in &summary.merkle_paths {
        openings.extend(path.leaf.iter().flat_map(|word| word.to_bytes()));
        openings.extend(path.siblings.iter().flatten());
    }
    std::fs::write(out.join("merkle_openings.bin"), openings).unwrap();
    println!(
        "honest cycles={} setup_memory={} rows={:?} rate={} stream_scalars={} merkle_queries={}",
        stats.cycles,
        summary.log_memory,
        summary.table_rows,
        summary.log_inv_rate,
        proof.stream.len(),
        summary.merkle_paths.len()
    );
}

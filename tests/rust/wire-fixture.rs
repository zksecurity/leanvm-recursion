// Copyright (c) 2026 zkSecurity. Apache-2.0.
// The pinned prover and final verifier use the original crates, without source patches.
use bincode::Options;
use leanvm_core::cpu::{Op, Program, prove, public_input_bytes, scalar_proof, verify};
use primitives::field::F192;
use std::collections::HashMap;
fn main() {
    let out = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir_all(&out).unwrap();
    let program = Program::assemble(
        vec![Op::Set { o: 2, k: F192::new(7, 0, 0) }, Op::Set { o: 3, k: F192::ZERO }],
        HashMap::new(), 4,
    );
    let input = [F192::ZERO; 2];
    let (proof, _) = prove(&program, input, 1).unwrap();
    verify(&program, &input, &proof).unwrap();
    let table = leanvm_core::cpu::layout::bytecode_table(&program.prog);
    let table_words: Vec<_> = table.iter().map(|w| w.0).collect();
    let bytecode = verifier::Bytecode::new(&table_words);
    let public_input = public_input_bytes(&input);
    let wire = || bincode::DefaultOptions::new().with_fixint_encoding();
    let encoded = wire().serialize(&proof).unwrap();
    assert_eq!(wire().deserialize::<leanvm_core::cpu::Proof>(&encoded).unwrap(), proof);
    std::fs::write(out.join("proof.bin"), encoded).unwrap();
    std::fs::write(out.join("bytecode.bin"), table_words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    std::fs::write(out.join("public_input.bin"), public_input).unwrap();
    let cases: [(&str, usize, F192); 5] = [
        ("announcement-high-limb", 0, F192::new(16, 1, 0)),
        ("inverse-rate", 7, F192::ZERO),
        ("digest-high-limb", 8, F192::new(proof.stream[8].c0, proof.stream[8].c1, 1)),
        ("zero-count-root", 11, F192::ZERO),
        ("bus-child", 12, F192::new(proof.stream[12].c0 ^ 1, proof.stream[12].c1, proof.stream[12].c2)),
    ];
    for (name, position, value) in cases {
        let mut corrupted = proof.clone();
        corrupted.stream[position] = value;
        let error = verifier::verify_execution(&bytecode, &public_input, &scalar_proof(&corrupted)).unwrap_err();
        std::fs::write(out.join(format!("{name}.bin")), wire().serialize(&corrupted).unwrap()).unwrap();
        println!("{name}: {error:?}");
    }
    let mut corrupted = proof.clone();
    corrupted.merkle[0].sibling_hashes[0][0] ^= 1;
    let error = verifier::verify_execution(&bytecode, &public_input, &scalar_proof(&corrupted)).unwrap_err();
    std::fs::write(out.join("merkle-sibling.bin"), wire().serialize(&corrupted).unwrap()).unwrap();
    println!("merkle-sibling: {error:?}");
    println!("honest: scalars={} batches={}", proof.stream.len(), proof.merkle.len());
}

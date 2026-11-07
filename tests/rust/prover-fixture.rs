// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Diagnostic child of the original CPU module; production arithmetic is unchanged.
use super::*;
use bincode::Options;
use std::path::Path;

mod profile { include!(concat!(env!("PROVER_HARNESS_ROOT"), "/tests/rust/prover-profile.rs")); }

pub fn run() {
    let args: Vec<String> = std::env::args().collect();
    let destination = Path::new(&args[1]);
    let profile = profile::install(&args);
    crate::init_prover();
    for (name, program, input) in crate::witness_fixture::bus_programs() {
        if name == "fibonacci-50000" || (args.len() == 6 && args[2] != name) { continue; }
        let out = destination.join(&name);
        std::fs::create_dir_all(&out).unwrap();
        let (proof, _) = prove(&program, input, 1).unwrap();
        verify(&program, &input, &proof).unwrap();
        let bytes: Vec<_> = proof.stream.iter().flat_map(|x| [x.c0, x.c1, x.c2])
            .flat_map(u64::to_le_bytes).collect();
        std::fs::write(out.join("stream.bin"), bytes).unwrap();
        let wire = bincode::DefaultOptions::new().with_fixint_encoding().serialize(&proof).unwrap();
        std::fs::write(out.join("proof.bin"), wire).unwrap();
        for (level, opening) in proof.merkle.iter().enumerate() {
            std::fs::write(out.join(format!("merkle-{level}-rows.bin")), opening.leaf_data.iter()
                .flatten().flat_map(|w| w.0.to_le_bytes()).collect::<Vec<_>>()).unwrap();
            std::fs::write(out.join(format!("merkle-{level}-hashes.bin")), opening.sibling_hashes.iter()
                .flatten().copied().collect::<Vec<_>>()).unwrap();
        }
        println!("{name}: complete Rust proof accepted; scalars={} merkle_phases={}", proof.stream.len(), proof.merkle.len());
    }
    if let Some(report) = profile { report(); }
}

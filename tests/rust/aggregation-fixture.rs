// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Statement encoding follows leanEthereum/leanMultisig, copyright (c) 2026 leanEthereum (Apache-2.0).
// A diagnostic child of the pinned aggregation module; the prover is unmodified.
use super::*;
use std::path::{Path, PathBuf};
use std::time::Instant;

struct Timings(std::sync::Mutex<(u64, std::collections::HashMap<u64, (&'static str, Option<Instant>)>)>);

impl tracing::Subscriber for Timings {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool { true }
    fn new_span(&self, attrs: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        let mut state = self.0.lock().unwrap();
        state.0 += 1;
        let id = state.0;
        state.1.insert(id, (attrs.metadata().name(), None));
        tracing::span::Id::from_u64(id)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn event(&self, _: &tracing::Event<'_>) {}
    fn enter(&self, id: &tracing::span::Id) {
        let mut state = self.0.lock().unwrap();
        let (name, start) = state.1.get_mut(&id.into_u64()).unwrap();
        if ["Execute program", "Build witness", "Commit", "Prove bus", "Prove constraints", "Keccak reduction", "PCS open"].contains(name) {
            *start = Some(Instant::now());
        }
    }
    fn exit(&self, id: &tracing::span::Id) {
        let mut state = self.0.lock().unwrap();
        let (name, start) = state.1.get_mut(&id.into_u64()).unwrap();
        if let Some(start) = start.take() { println!("Rust {name}: {} ns", start.elapsed().as_nanos()); }
    }
}

fn output() -> PathBuf {
    PathBuf::from(std::env::var_os("AGGREGATION_OUTPUT").unwrap())
}

fn words(path: impl AsRef<Path>, values: impl IntoIterator<Item = u64>) {
    std::fs::write(path, values.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>()).unwrap();
}

pub(super) fn capture(program: &Program, input: [F192; 2]) {
    let start = Instant::now();
    let execution = program.execute(input).unwrap();
    assert!(execution.unconstrained_reads.is_empty());
    println!("capture execution: {} ns", start.elapsed().as_nanos());
    words(output().join("memory.bin"), (0..execution.mem.len()).flat_map(|i| {
        let w = execution.mem.word(i);
        [w.c0, w.c1, w.c2]
    }));
}

pub(super) fn capture_hints(hints: &Hints) {
    std::fs::write(output().join("inputs.bin"), wire().serialize(&hints.0).unwrap()).unwrap();
}

fn export(name: &str, children: &[EthereumProof], raw: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>) -> EthereumProof {
    let out = output().join(name);
    std::fs::create_dir_all(&out).unwrap();
    // The process is single-threaded at the API boundary, as aggregate requires.
    unsafe { std::env::set_var("AGGREGATION_OUTPUT", &out); }
    for (i, (pk, message, signature)) in raw.iter().enumerate() {
        lean_xmss::verify(pk, message, signature).unwrap();
        std::fs::write(out.join(format!("xmss-{i}.bin")),
            [pk.to_bytes().as_slice(), message, &signature.to_bytes()].concat()).unwrap();
    }
    let start = Instant::now();
    let (proof, stats) = aggregate_with_stats(children, raw, vec![], &[], None, 1).unwrap();
    println!("{name}: aggregate_ns={} cycles={} log_mem={} committed={} rows={:?}",
        start.elapsed().as_nanos(), stats.cycles, stats.log_mem, stats.committed, stats.rows);
    let start = Instant::now();
    proof.verify().unwrap();
    println!("{name}: verify_ns={}", start.elapsed().as_nanos());
    let pi = proof.statement(verifier::da::digest(proof.da_root));
    std::fs::write(out.join("public_input.bin"), public_input_bytes(&pi)).unwrap();
    std::fs::write(out.join("proof.bin"), wire().serialize(&proof.proof).unwrap()).unwrap();
    std::fs::write(out.join("aggregate.bin"), proof.to_bytes()).unwrap();
    std::fs::write(out.join("xmss-claims.bin"), proof.xmss_signers.iter().flat_map(|(pk, message)|
        [pk.to_bytes(), *message].concat()).collect::<Vec<_>>()).unwrap();
    std::fs::write(out.join("sphincs-claims.bin"), []).unwrap();
    words(out.join("carried.bin"), proof.defer.cells().iter().flat_map(|w| [w.c0, w.c1, w.c2]));
    let seed = leanvm_core::cpu::fs_seed(unified_guest());
    let header = [seed, claim_list_digest(proof.xmss_signers.iter().map(lean_xmss_claim_cells)),
        claim_list_digest(proof.lean_sphincs_signers.iter().map(lean_sphincs_claim_cells)),
        pack_hash_state(&verifier::da::digest(proof.da_root))].concat();
    let mut cells = proof.defer.cells();
    if cells.len() % 2 == 1 { cells.push(F192::ZERO); }
    words(out.join("statement.bin"), header.iter().flat_map(|w| [w.c0, w.c1])
        .chain(cells.iter().flat_map(|w| [w.c0, w.c1, w.c2])));
    words(out.join("layout.bin"), [stats.log_mem as u64].into_iter()
        .chain(stats.rows.map(|x| x as u64)).chain([1]));
    unsafe { std::env::set_var("AGGREGATION_OUTPUT", out.parent().unwrap()); }
    proof
}

pub fn run() {
    tracing::subscriber::set_global_default(Timings(std::sync::Mutex::new((0, std::collections::HashMap::new())))).unwrap();
    leanvm_core::init_prover();
    let guest = unified_guest();
    assert_eq!(guest.prog.len(), 1 << 19, "fixed-point kbc");
    println!("guest: instructions={} padded={}", guest.code_len(), guest.prog.len());
    words(output().join("bytecode.bin"), leanvm_core::cpu::layout::bytecode_table(&guest.prog).iter().map(|w| w.0));
    let start = Instant::now();
    // Full production trees, with one distinct one-time key per signed message.
    let (sk, pk) = lean_xmss::key_gen_from_seed([0x42; 32]);
    let raw: Vec<_> = (0..5).map(|i| {
        let message = [i as u8 + 1; 32];
        (pk, message, lean_xmss::sign(&sk, &message, i).unwrap())
    }).collect();
    println!("production key and five signatures: {} ns", start.elapsed().as_nanos());
    let left = export("left", &[], raw[..2].to_vec());
    let right = export("right", &[], raw[2..4].to_vec());
    export("parent", &[left, right], raw[4..].to_vec());
}

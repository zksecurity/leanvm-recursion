// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Diagnostic child of the original CPU module; production sources stay unchanged.
use super::*;
use std::{path::Path, time::Instant};

fn scalars(path: &Path, values: impl IntoIterator<Item = F192>) {
    crate::witness_fixture::export_words(path, values.into_iter().flat_map(|v| [v.c0, v.c1, v.c2]));
}

/// Export the component proof from its production statement and commitment prefix.
pub fn run() {
    let args: Vec<String> = std::env::args().collect();
    let destination = std::path::PathBuf::from(&args[1]);
    crate::init_prover();
    for (name, program, input) in crate::witness_fixture::bus_programs() {
        if args.len() >= 3 && args[2] != name { continue; }
        if args.len() == 2 && name == "fibonacci-50000" { continue; }
        let out = destination.join(&name);
        std::fs::create_dir_all(&out).unwrap();
        let (execution, blocks) = crate::keccak::while_executing(|step| program.execute_with(input, step));
        let execution = execution.unwrap();
        assert!(execution.unconstrained_reads.is_empty());
        let witness = program.build(&execution, blocks);
        let mut ps = ProverState::new(fiat_shamir::digest_words(&program.fiat_shamir_iv), digest_words(&input));
        announce_public(&mut ps, witness.log_mem, witness.layout.rows, 1);
        let committed = pcs::commit(&mut ps, &witness.q, witness.layout.shape, 1);
        let (owners, spans) = bus_wiring(&program, &witness.layout);
        let cols = witness.columns();
        crate::witness_fixture::export_mark(&args, &name, "bus", "enable");
        let start = Instant::now();
        let bus = leaf::prove_balance(&witness.layout.push, &witness.layout.pull, &witness.layout.count,
            &cols, &owners, &spans, &mut ps);
        let bus_ns = start.elapsed().as_nanos();
        crate::witness_fixture::export_mark(&args, &name, "bus", "disable");
        crate::witness_fixture::export_mark(&args, &name, "constraints", "enable");
        let start = Instant::now();
        let xi = ps.sample();
        let tables = constraints::prove(&airs(&witness.layout.taus, &bus, &cols, &spans, xi), &bus.point, &mut ps);
        let constraints_ns = start.elapsed().as_nanos();
        crate::witness_fixture::export_mark(&args, &name, "constraints", "disable");
        let proof = ps.into_proof();
        scalars(&out.join("prefix.bin"), proof.stream[..10].iter().copied());
        scalars(&out.join("stream.bin"), proof.stream[10..].iter().copied());
        scalars(&out.join("bus-point.bin"), bus.point.iter().copied());
        scalars(&out.join("xi.bin"), [xi]);
        scalars(&out.join("table-point.bin"), tables.iter().flat_map(|t| t.chi.iter().copied()));
        scalars(&out.join("table-values.bin"), tables.iter().flat_map(|t| t.evals.iter().copied()));
        scalars(&out.join("sigmas.bin"), bus.sigmas.iter().flatten().copied());
        // Replay the bus prefix to isolate the GKR without changing its challenges.
        let mut gps = ProverState::new(fiat_shamir::digest_words(&program.fiat_shamir_iv), digest_words(&input));
        gps.add_scalars(&proof.stream[..10]);
        let alphas = gps.sample_vec(4);
        let beta = gps.sample();
        let weights = leaf::fingerprint_weights(&alphas);
        let count_weights = leaf::fingerprint_weights(&[F192::ZERO; 4]);
        let push = leaf::layout(&witness.layout.push);
        let pull = leaf::layout(&witness.layout.pull);
        let mut count = leaf::layout(&witness.layout.count);
        count.mu = push.mu;
        let leaves = leaf::build_leaves([
            (&witness.layout.push, &push, &weights, beta),
            (&witness.layout.pull, &pull, &weights, beta),
            (&witness.layout.count, &count, &count_weights, F192::ZERO)], &cols);
        for (s, lane) in leaves.iter().enumerate() { scalars(&out.join(format!("leaves-{s}.bin")), lane.values.iter().copied()); }
        scalars(&out.join("alpha-beta.bin"), alphas.into_iter().chain([beta]));
        crate::witness_fixture::export_mark(&args, &name, "gkr", "enable");
        let start = Instant::now();
        let gkr = crate::gkr::prove_product_triple(leaves, &mut gps, crate::gkr::RootShape::FirstTwoShared);
        let gkr_ns = start.elapsed().as_nanos();
        crate::witness_fixture::export_mark(&args, &name, "gkr", "disable");
        assert_eq!(gkr.point, bus.point);
        let gproof = gps.into_proof();
        assert_eq!(gproof.stream, proof.stream[..gproof.stream.len()]);
        scalars(&out.join("gkr-values.bin"), gkr.values);
        scalars(&out.join("gkr-stream.bin"), gproof.stream[10..].iter().copied());
        // Replay every original message before its exact public-coin draw.
        let mut replay = ProverState::new(fiat_shamir::digest_words(&program.fiat_shamir_iv), digest_words(&input));
        replay.add_scalars(&proof.stream[..10]);
        let mut draws: Vec<F192> = (0..5).map(|_| replay.sample()).collect();
        let mut cursor = 10;
        replay.add_scalars(&proof.stream[cursor..cursor + 2]); cursor += 2;
        let mut layer = push.mu;
        while layer > 0 {
            draws.push(replay.sample());
            if layer % 2 == 1 {
                replay.add_scalars(&proof.stream[cursor..cursor + 6]); cursor += 6;
                draws.push(replay.sample()); layer -= 1;
            } else {
                for _ in 0..push.mu - layer {
                    replay.add_scalars(&proof.stream[cursor..cursor + 4]); cursor += 4;
                    draws.push(replay.sample());
                }
                replay.add_scalars(&proof.stream[cursor..cursor + 12]); cursor += 12;
                draws.push(replay.sample()); draws.push(replay.sample()); layer -= 2;
            }
        }
        assert_eq!(cursor, gproof.stream.len());
        replay.add_scalars(&proof.stream[cursor..cursor + 5]); cursor += 5;
        let replay_xi = replay.sample(); assert_eq!(replay_xi, xi); draws.push(replay_xi);
        let n = *witness.layout.taus.iter().max().unwrap();
        for m in (0..n).rev() {
            replay.add_scalars(&proof.stream[cursor..cursor + 3]); cursor += 3;
            let r = replay.sample(); draws.push(r);
            for table in &tables { if m < table.chi.len() { assert_eq!(r, table.chi[m]); } }
        }
        replay.add_scalars(&proof.stream[cursor..]);
        scalars(&out.join("challenges.bin"), draws);

        std::hint::black_box(committed);
        println!("{name}: cycles={} depth={} bus_ns={bus_ns} gkr_ns={gkr_ns} constraints_ns={constraints_ns}", execution.cycles, push.mu);
    }
}

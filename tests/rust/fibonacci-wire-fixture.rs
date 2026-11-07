// Copyright (c) 2026 zkSecurity. Apache-2.0.
// The pinned prover and final verifier use the original crates, without source patches.
use bincode::Options;
use leanvm_core::cpu::{prove, public_input_bytes, scalar_proof, verify};
use primitives::field::F192;
use primitives::field::{F64, g_pow};
fn fibonacci_program(fib_n: usize) -> (String, [F192; 2]) {
    const UNROLL: usize = 1000;
    assert!(
        fib_n >= UNROLL && fib_n.is_multiple_of(UNROLL),
        "fib_n must be a positive multiple of {UNROLL}"
    );
    let blocks = fib_n / UNROLL;

    let (mut previous, mut current) = (F64::ONE, g_pow(1));
    for _ in 1..=fib_n {
        let next = previous * current;
        previous = current;
        current = next;
    }
    let public_input = [F192::from(previous), F192::ZERO];

    // `K` blocks: each reads its boundary pair into locals, runs `UNROLL`
    // Fibonacci `MUL`s in registers, and writes the next pair (4 DEREFs per
    // block). The loop counter `x = gʲ` is the block index (×g each iteration);
    // block `j`'s boundary pair lives at cells `g^{2j}, g^{2j+1}`, so its base is
    // `b = x·x = g^{2j}`.
    let mut body = String::from("        b = x * x\n        f0 = buff[b]\n        f1 = buff[b * GEN]\n");
    for j in 2..=UNROLL + 1 {
        body.push_str(&format!("        f{j} = f{} * f{}\n", j - 2, j - 1));
    }
    body.push_str(&format!("        buff[b * GEN ** 2] = f{UNROLL}\n"));
    body.push_str(&format!("        buff[b * GEN ** 3] = f{}\n", UNROLL + 1));

    // Publish the result g^{F(N)} = buff[GEN ** {2K}] into cell m[0]: a pointer
    // whose value is g^0 (`p = 1`) addresses m[0] (`p[1] = m[1·g^0] = m[g^0]`),
    // and write-once forces m[0] to equal the seeded public input pi[0].
    let publish = format!("    p = 1\n    p[1] = buff[GEN ** {}]\n", 2 * blocks);

    let src = format!(
        "def main():\n\
        \x20   buff = HeapBuf({size})\n\
        \x20   buff[1] = 1\n\
        \x20   buff[GEN] = GEN\n\
        \x20   for x in mul_range(1, GEN ** {blocks}):\n\
        {body}\
        {publish}\
        \x20   return\n",
        size = 2 * blocks + 2,
    );
    (src, public_input)
}


pub fn run() {
    let out = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir_all(&out).unwrap();
    let (source, input) = fibonacci_program(1000);
    let program = crate::compile(&crate::parse(&source).unwrap());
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

// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Read-only adapter for the pinned portable Rust verifier and production bincode bytes.
use std::{fs, io::{BufRead, Write}, path::Path};
use verifier::{Bytecode, Proof, MerkleOpenings, PrunedMerklePaths, K, E};

fn word(bytes: &[u8], cursor: &mut usize) -> u64 {
    let value = u64::from_le_bytes(bytes[*cursor..*cursor + 8].try_into().unwrap());
    *cursor += 8;
    value
}

fn proof(bytes: &[u8]) -> Proof {
    let mut cursor = 0;
    let count = word(bytes, &mut cursor) as usize;
    let stream = (0..count).map(|_| {
        let value = E::from_bytes(&bytes[cursor..cursor + 24]).unwrap();
        cursor += 24;
        value
    }).collect();
    let count = word(bytes, &mut cursor) as usize;
    let merkle_openings = MerkleOpenings::Pruned((0..count).map(|_| {
        let count = word(bytes, &mut cursor) as usize;
        let leaf_data = (0..count).map(|_| {
            let width = word(bytes, &mut cursor) as usize;
            (0..width).map(|_| K(word(bytes, &mut cursor))).collect()
        }).collect();
        let count = word(bytes, &mut cursor) as usize;
        let sibling_hashes = (0..count).map(|_| {
            let digest = bytes[cursor..cursor + 32].try_into().unwrap();
            cursor += 32;
            digest
        }).collect();
        PrunedMerklePaths { leaf_data, sibling_hashes }
    }).collect());
    assert_eq!(cursor, bytes.len());
    Proof { stream, merkle_openings }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args[1], "gate");
    assert!(["verifier", "verifier-fibonacci"].contains(&args[2].as_str()));
    let dir = Path::new(&args[3]);
    let fixture = if args[2] == "verifier" { Path::new("tests/fixtures/wire") }
        else { Path::new("tests/fixtures/wire/fibonacci") };
    let words: Vec<_> = fs::read(fixture.join("bytecode.bin")).unwrap().chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
    let bytecode = Bytecode::new(&words);
    let input: [u8; 32] = fs::read(fixture.join("public_input.bin")).unwrap().try_into().unwrap();
    let mut ctl = fs::OpenOptions::new().write(true).open(dir.join("ctl")).unwrap();
    let mut ack = std::io::BufReader::new(fs::File::open(dir.join("ack")).unwrap());
    let mut mark = |s: &str| {
        writeln!(ctl, "{s}").unwrap(); ctl.flush().unwrap();
        let mut line = String::new(); ack.read_line(&mut line).unwrap();
        assert_eq!(line, "ok\n");
    };
    for name in ["proof", "merkle-sibling", "zero-count-root"] {
        let path = fixture.join(format!("{name}.bin"));
        let bytes = fs::read(path).unwrap();
        mark("begin");
        let proof = proof(&bytes);
        let result = std::hint::black_box(verifier::verify_execution(&bytecode, &input, &proof));
        mark(&format!("end {name}"));
        assert_eq!(result.is_ok(), name == "proof");
    }
    println!("all Rust verifier decisions matched");
}

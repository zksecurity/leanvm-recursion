//! Read-only native leanMultisig reference for the 64 MiB public bytecode image.
use primitives::{field::F192, hash};
use leanvm_core::cpu::{Op, layout::bytecode_table};
use std::{hint::black_box, io::{BufRead, BufReader, Write}};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let directory = args.last().unwrap();
    let mut ctl = std::fs::OpenOptions::new().write(true).open(format!("{directory}/ctl")).unwrap();
    let mut ack = BufReader::new(std::fs::File::open(format!("{directory}/ack")).unwrap());
    let mut mark = |message: &str| {
        writeln!(ctl, "{message}").unwrap(); ctl.flush().unwrap();
        let mut line = String::new(); ack.read_line(&mut line).unwrap();
    };
    let program = black_box(vec![Op::Set { o: 0, k: F192::ZERO }; 1 << 19]);
    mark("begin");
    let image = bytecode_table(black_box(&program));
    let image_bytes: &[u8] = unsafe {
        std::slice::from_raw_parts(image.as_ptr().cast(), std::mem::size_of_val(&image[..]))
    };
    black_box(image_bytes);
    mark("end load");
    mark("begin");
    let bytes = black_box(image_bytes).to_vec();
    black_box(&bytes);
    mark("end program");
    mark("begin");
    let mut input = Vec::with_capacity(8 + bytes.len());
    input.extend_from_slice(b"leanvm-v1"); input.extend_from_slice(&bytes);
    let digest = hash::hash(black_box(&input));
    mark("end hash");
    assert_eq!(digest, [151, 136, 114, 111, 153, 52, 224, 255, 56, 56, 46, 11, 192, 131, 186, 124, 216, 144, 59, 176, 98, 116, 1, 70, 87, 222, 200, 102, 35, 253, 157, 205]);
    println!("digest={digest:?}");
}

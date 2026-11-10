use leanvm_core::cpu::layout::bytecode_table;
fn main() {
    let guest = rec_aggregation::aggregation::unified_guest();
    let dest = std::env::args().nth(1).expect("output directory");
    for (name, entry, len) in &guest.fn_ranges {
        println!("FUNC\t{entry}\t{len}\t{name}");
    }
    for (pc, (op, line)) in guest.prog.iter().zip(&guest.src_lines).enumerate() {
        println!("OP\t{pc}\t{line}\t{op:?}");
    }
    let bytes: Vec<_> = bytecode_table(&guest.prog).iter().flat_map(|x| x.0.to_le_bytes()).collect();
    std::fs::write(format!("{dest}/bytecode.bin"), bytes).unwrap();
}

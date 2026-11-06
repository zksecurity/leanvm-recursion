// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Compiled alongside the pinned crate's original modules; arithmetic and execution sources are unchanged.
use crate::cpu::{Op, Program};
use primitives::field::{F64, F192, g_pow};
use std::{collections::HashMap, io::{BufRead, Write}, path::Path, time::Instant};

fn words(path: &Path, values: impl IntoIterator<Item = u64>) {
    std::fs::write(path, values.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>()).unwrap();
}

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

fn keccak_program(a: F192, b: F192, tail: [F192; 4], b8: F192) -> Program {
    let mut prog = vec![Op::Set { o: 2, k: a }, Op::Set { o: 3, k: b }];
    for (i, &t) in tail.iter().enumerate() {
        prog.push(Op::Set { o: 4 + i as u32, k: t });
    }
    prog.push(Op::Set { o: 8, k: b8 });
    for c in 0..4u32 {
        prog.push(Op::Set {
            o: 9 + c,
            k: F192::ZERO,
        });
    }
    prog.push(Op::Keccak {
        m: [2, 3, 2, 3],
        tail: 4,
        b8: 8,
        cap: 9,
        out: 13,
        in_odd: false,
        out_odd: true,
    });
    prog.push(Op::Keccak {
        m: [13, 14, 15, 16],
        tail: 17,
        b8: 21,
        cap: 22,
        out: 26,
        in_odd: true,
        out_odd: false,
    });
    for k in 0..2u32 {
        prog.push(Op::Set {
            o: 39 + k,
            k: F192::ONE,
        });
    }
    prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
    assert_eq!(prog.len(), 16);
    Program::assemble(prog, HashMap::new(), 64)
}

fn mark(args: &[String], name: &str, phase: &str, command: &str) {
    if args.len() != 6 || args[2] != name || args[3] != phase { return; }
    let mut control = std::fs::OpenOptions::new().write(true).open(&args[4]).unwrap();
    let mut ack = std::io::BufReader::new(std::fs::File::open(&args[5]).unwrap());
    writeln!(control, "{command}").unwrap();
    control.flush().unwrap();
    let mut response = String::new();
    ack.read_line(&mut response).unwrap();
    assert_eq!(response.trim(), "ack");
}

pub fn run() {
    let args: Vec<String> = std::env::args().collect();
    let destination = std::path::PathBuf::from(&args[1]);
    crate::init_prover();
    let set = Program::assemble(vec![Op::Set { o: 2, k: F192::new(7, 0, 0) },
        Op::Set { o: 3, k: F192::ZERO }], HashMap::new(), 4);
    for (name, program, input) in [("set", set, [F192::ZERO; 2]),
        ("keccak", keccak_program(F192::new(0x1234, 0x5678, 0), F192::new(3, 7, 0),
            [F192::ZERO; 4], F192::ZERO), [F192::ZERO; 2]), {
        let (source, input) = fibonacci_program(1000);
        let program = crate::compile(&crate::parse(&source).unwrap());
        ("fibonacci", program, input)
    }, {
        let (source, input) = fibonacci_program(50000);
        let program = crate::compile(&crate::parse(&source).unwrap());
        ("fibonacci-50000", program, input)
    }] {
        if args.len() >= 3 && args[2] != name { continue; }
        if args.len() == 2 && name == "fibonacci-50000" { continue; }
        let out = destination.join(name);
        std::fs::create_dir_all(&out).unwrap();
        words(&out.join("frame.bin"), [program.main_frame as u64]);
        let mut hints = Vec::new();
        for pc in 0..program.prog.len() {
            let hs = program.hints.get(&(pc as u32)).map_or(&[][..], Vec::as_slice);
            hints.push(hs.len() as u64);
            for hint in hs {
                use crate::cpu::hints::RHint;
                match *hint {
                    RHint::FrameAddress { offset } => hints.extend([0, offset as u64]),
                    RHint::Alloc { ptr, size } => hints.extend([1, ptr as u64, size as u64]),
                    RHint::AllocDyn { ptr, size } => hints.extend([2, ptr as u64, size as u64]),
                    RHint::AllocFrames { ptr, size, end, start_inverse, tail } =>
                        hints.extend([3, ptr as u64, size as u64, end as u64, start_inverse.0, tail as u64]),
                    _ => panic!("unsupported fixed fixture hint: {hint:?}"),
                }
            }
        }
        words(&out.join("hints.bin"), hints);
        mark(&args, name, "execute", "enable");
        let start = Instant::now();
        let (execution, blocks) = crate::keccak::while_executing(|step| program.execute_with(input, step));
        let execution = execution.unwrap();
        assert!(execution.unconstrained_reads.is_empty());
        let execute_ns = start.elapsed().as_nanos();
        mark(&args, name, "execute", "disable");
        mark(&args, name, "build", "enable");
        let start = Instant::now();
        let witness = program.build(&execution, blocks);
        let build_ns = start.elapsed().as_nanos();
        std::hint::black_box(&witness);
        mark(&args, name, "build", "disable");
        let columns = witness.columns();
        let schema = crate::cpu::layout::schema();
        for (t, table) in crate::tables::tables().iter().enumerate() {
            let width = table.n_committed_columns();
            let row_words = |rows| (0..rows).flat_map(|r| {
                let columns = &columns;
                (0..width).map(move |c| columns[schema.base[t] + c][r].0)
            });
            words(&out.join(format!("executed-{t}.bin")), row_words(witness.layout.rows[t]));
            words(&out.join(format!("padded-{t}.bin")), row_words(1 << witness.layout.taus[t]));
        }
        words(&out.join("bytecode.bin"), crate::cpu::layout::bytecode_table(&program.prog).iter().map(|w| w.0));
        words(&out.join("input.bin"), input.iter().flat_map(|w| [w.c0, w.c1, w.c2]));
        words(&out.join("memory.bin"), (0..execution.mem.len()).flat_map(|i| {
            let w = execution.mem.word(i); [w.c0, w.c1, w.c2]
        }));
        words(&out.join("counts.bin"), witness.layout.rows.map(|n| n as u64));
        words(&out.join("placements.bin"), witness.layout.placements.iter().filter(|p| !p.is_virtual())
            .flat_map(|p| [p.n_vars as u64, p.offset as u64]));
        words(&out.join("stack.bin"), witness.q.iter().map(|w| w.0));
        let placement = witness.layout.placements[crate::cpu::layout::QKECCAK];
        words(&out.join("q-keccak.bin"), witness.q[placement.offset..][..1 << placement.n_vars].iter().map(|w| w.0));
        println!("{name}: cycles={} execute_ns={execute_ns} build_ns={build_ns} mu={} lanes={} committed_words={}",
            execution.cycles, witness.layout.shape.mu, witness.layout.shape.n_lanes, witness.q.len());
    }
}

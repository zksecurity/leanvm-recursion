"""Read-only fixture hooks for a private copy of the pinned Rust prover sources."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
from pathlib import Path


def replace_once(path, old, new):
    text = path.read_text()
    assert text.count(old) == 1, (path, old)
    path.write_text(text.replace(old, new))


def instrument(source):
    merkle = source / 'crates/pcs/src/merkle.rs'
    replace_once(merkle, 'pub struct MerkleBuilder {', '''pub struct MerkleBuilder {
    export_rows: std::sync::Mutex<Vec<u8>>,
    export_leaf_bytes: usize,
    export_id: usize,''')
    replace_once(merkle, '''        Self {
            nodes: Nodes::new(num_leaves, cut),''', '''        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self {
            export_rows: std::sync::Mutex::new(vec![0; num_leaves * leaf_bytes]),
            export_leaf_bytes: leaf_bytes,
            export_id: NEXT.fetch_add(1, Ordering::SeqCst),
            nodes: Nodes::new(num_leaves, cut),''')
    replace_once(merkle, '        self.progress.claim(first_leaf, n);', '''        self.progress.claim(first_leaf, n);
        {
            let mut captured = self.export_rows.lock().unwrap();
            let width = self.export_leaf_bytes;
            let row_bytes = self.leaves.row_bytes();
            for (i, row) in rows.chunks_exact(row_bytes).enumerate() {
                let end = (first_leaf + i + 1) * width;
                captured[end - row_bytes..end].copy_from_slice(row);
            }
        }''')
    replace_once(merkle, '        CutTree { nodes, cut, num_leaves }', '''        let out = std::path::PathBuf::from(std::env::var_os("EXTRACTION_OUTPUT").unwrap());
        let mut bundle = Vec::new();
        for value in [num_leaves as u64, (self.export_leaf_bytes / 8) as u64] {
            bundle.extend_from_slice(&value.to_le_bytes());
        }
        bundle.extend_from_slice(&nodes.last().unwrap()[..]);
        bundle.extend_from_slice(&self.export_rows.into_inner().unwrap());
        std::fs::write(out.join(format!("tree-{}.bin", self.export_id)), bundle).unwrap();
        CutTree { nodes, cut, num_leaves }''')
    cpu = source / 'crates/leanvm_core/src/cpu/mod.rs'
    replace_once(cpu, '    let committed_size = w.committed_size();', '''    let committed_size = w.committed_size();
    {
        let out = std::path::PathBuf::from(std::env::var_os("EXTRACTION_OUTPUT").unwrap());
        std::fs::write(out.join("stack.bin"), w.q.iter().flat_map(|x| x.0.to_le_bytes()).collect::<Vec<_>>()).unwrap();
        let memory: Vec<u8> = (0..exec.mem.len()).flat_map(|i| {
            let x = exec.mem.word(i);
            [x.c0, x.c1, x.c2].into_iter().flat_map(u64::to_le_bytes)
        }).collect();
        std::fs::write(out.join("memory.bin"), memory).unwrap();
        std::fs::write(out.join("steps.bin"), (exec.cycles as u64).to_le_bytes()).unwrap();
    }''')
    execute = source / 'crates/leanvm_core/src/cpu/execute.rs'
    replace_once(execute, '''        loop {
            if pc >= ending_pc {''', '''        use std::io::Write;
        let out = std::path::PathBuf::from(std::env::var_os("EXTRACTION_OUTPUT").unwrap());
        let mut states = std::io::BufWriter::new(std::fs::File::create(out.join("states.bin")).unwrap());
        loop {
            states.write_all(&g.pow(pc as usize).0.to_le_bytes()).unwrap();
            states.write_all(&g.pow(fp as usize).0.to_le_bytes()).unwrap();
            if pc >= ending_pc {''')

// Copyright (c) 2026 zkSecurity. Apache-2.0.
//! Untrusted lowering events for source-to-bytecode translation certificates.
use super::*;
use std::cell::RefCell;
use std::fs::File;
use std::io::{BufWriter, Write as IoWrite};

thread_local! {
    static OUTPUT: RefCell<Option<BufWriter<File>>> = const { RefCell::new(None) };
}

/// Escape a string independently of Rust's debug representation.
fn string(value: &str) -> String {
    let mut out = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c < ' ' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Start a fresh export for each fixed-point compilation.
pub(crate) fn begin() {
    let path = std::env::var("GUEST_CERTIFICATE_EXPORT").unwrap();
    OUTPUT.with(|out| *out.borrow_mut() = Some(BufWriter::new(File::create(path).unwrap())));
    record("{\"kind\":\"compilation\",\"schema\":1}");
}

/// Append one deterministic, independently parseable certificate event.
fn record(row: &str) {
    OUTPUT.with(|out| writeln!(out.borrow_mut().as_mut().unwrap(), "{row}").unwrap());
}

/// Flush the final range and jump-table records before the compiler returns.
pub(crate) fn finish(lowered: &[Lowered], tables: &JumpTables, tables_base: u32) {
    let mut entry = 0usize;
    for f in lowered {
        record(&format!("{{\"kind\":\"range\",\"function\":{},\"entry\":{entry},\"size\":{},\"frame_size\":{}}}",
            string(&f.name), f.code.len(), f.frame_size));
        for (i, ins) in f.code.iter().enumerate() {
            // Targets here include all backpatches, unlike the event at initial emission.
            record(&format!("{{\"kind\":\"lowered\",\"function\":{},\"pc\":{i},\"instruction\":{},\"hints\":{}}}",
                string(&f.name), string(&format!("{:?}", ins.op)), string(&format!("{:?}", ins.hints))));
        }
        entry += f.code.len();
    }
    for (i, target) in tables.slots.iter().enumerate() {
        let (function, local_pc) = match target {
            KVal::Entry(f) => (f, 0),
            KVal::At(f, pc) => (f, *pc),
            _ => panic!("jump-table target is not a code address"),
        };
        record(&format!("{{\"kind\":\"jump_table\",\"offset\":{},\"function\":{},\"pc\":{local_pc}}}",
            tables_base as usize + i, string(function)));
    }
    record(&format!("{{\"kind\":\"complete\",\"instructions\":{entry},\"ranges\":{},\"slots\":{}}}",
        lowered.len(), tables.slots.len()));
    OUTPUT.with(|out| out.borrow_mut().take().unwrap().flush().unwrap());
}

/// Encode each symbolic frame binding without replacing an exponent by a physical pointer.
fn binding(b: &Bound) -> String {
    let integer = b.int.map_or("null".to_string(), |n| n.to_string());
    let value = match b.val {
        Binding::Scalar(offset) => format!("{{\"kind\":\"scalar\",\"offset\":{offset}}}"),
        Binding::Stack(offset, size) => format!("{{\"kind\":\"stack\",\"offset\":{offset},\"size\":{size}}}"),
        Binding::FConst(c) => format!("{{\"kind\":\"constant\",\"limbs\":[{},{},{}]}}", c.c0, c.c1, c.c2),
        Binding::Gaddr(a) => format!("{{\"kind\":\"address\",\"base\":{},\"exponent\":{},\"run\":{}}}",
            a.base.map_or("null".into(), |n| n.to_string()), a.exp,
            a.run.map_or("null".into(), |(offset, size)| format!("[{offset},{size}]"))),
    };
    format!("{{\"integer\":{integer},\"value\":{value}}}")
}

impl FnLower<'_> {
    /// Record frame-map deltas, source nesting, inline nesting and the exact local cutpoint.
    fn certificate_event(&mut self, kind: &str, fields: &str) {
        let names: std::collections::BTreeMap<_, _> = self.scope.names.iter()
            .map(|(name, b)| (name.clone(), binding(b))).collect();
        let mut changes = Vec::new();
        for (name, value) in &names {
            if self.certificate_names.get(name) != Some(value) {
                changes.push(format!("[{},{}]", string(name), value));
            }
        }
        let mut removed: Vec<_> = self.certificate_names.keys().filter(|name| !names.contains_key(*name)).collect();
        removed.sort();
        changes.extend(removed.into_iter().map(|name| format!("[{},null]", string(name))));
        self.certificate_names = names.into_iter().collect();
        record(&format!("{{\"kind\":{},\"function\":{},\"pc\":{},\"next\":{},\"parents\":{:?},\"inline\":[{}],\"bindings\":[{}]{fields}}}",
            string(kind), string(self.fn_name), self.code.len(), self.next, self.certificate_stack,
            self.inline_calls.iter().map(|s| string(s)).collect::<Vec<_>>().join(","), changes.join(",")));
    }

    /// Retain the specialized or generated function body and its initial ABI map.
    pub(super) fn certificate_function(&mut self, f: &Func) {
        let arguments = f.params.iter().enumerate().map(|(i, p)| format!("{{\"name\":{},\"offset\":{},\"cells\":{}}}",
            string(&p.name), Abi::arg(f.param_shapes(), i), p.shape().cells())).collect::<Vec<_>>().join(",");
        self.certificate_event("function", &format!(",\"source\":{},\"arguments\":[{arguments}],\"argument_cells\":{},\"return_cells\":{}",
            string(&crate::guest_source_export::function(f)), self.arg_cells,
            f.return_shapes.iter().map(|shape| shape.cells()).sum::<u32>()));
    }

    /// Lower a statement while retaining its source identity and both boundary maps.
    pub(super) fn stmt(&mut self, s: &Stmt) {
        let id = self.certificate_next;
        self.certificate_next += 1;
        self.certificate_event("enter", &format!(",\"id\":{id},\"source\":{}", string(&crate::guest_source_export::stmt(s))));
        self.certificate_stack.push(id);
        self.stmt_inner(s);
        assert_eq!(self.certificate_stack.pop(), Some(id));
        self.certificate_event("exit", &format!(",\"id\":{id}"));
    }

    /// Record the source-level Const tuple at every specialization call site.
    pub(super) fn certificate_specialization(&mut self, callee: &str, instance: &str, substs: &[(&str, Expr)]) {
        let substs = substs.iter().map(|(name, e)| format!("[{},{}]", string(name), string(&crate::guest_source_export::expr(e))))
            .collect::<Vec<_>>().join(",");
        self.certificate_event("specialization", &format!(",\"callee\":{},\"instance\":{},\"constants\":[{substs}]", string(callee), string(instance)));
    }

    /// Record inline parameter aliases, substitutions and destinations before the body executes.
    pub(super) fn certificate_inline(&mut self, substs: &[(&str, Expr)], dsts: &[Off]) -> u64 {
        let id = self.certificate_next;
        self.certificate_next += 1;
        let substs = substs.iter().map(|(name, e)| format!("[{},{}]", string(name), string(&crate::guest_source_export::expr(e))))
            .collect::<Vec<_>>().join(",");
        self.certificate_event("inline", &format!(",\"id\":{id},\"constants\":[{substs}],\"destinations\":{dsts:?}"));
        id
    }

    /// Delimit repeated inline calls within the same source statement.
    pub(super) fn certificate_inline_exit(&mut self, id: u64) {
        self.certificate_event("inline_exit", &format!(",\"id\":{id}"));
    }

    /// Bind a runtime-loop header to its generated helper and captured argument order.
    pub(super) fn certificate_loop(&mut self, name: &str, counter: &str, lo: u64, hi: &ForBound, captures: &[(String, Shape)]) {
        let captures = captures.iter().map(|(name, shape)| format!("[{},{}]", string(name), shape.cells())).collect::<Vec<_>>().join(",");
        let bound = match hi {
            ForBound::Const(n) => format!("{{\"kind\":\"constant\",\"exponent\":{n}}}"),
            ForBound::Runtime(e) => format!("{{\"kind\":\"runtime\",\"source\":{}}}", string(&crate::guest_source_export::expr(e))),
        };
        self.certificate_event("loop", &format!(",\"helper\":{},\"counter\":{},\"lo\":{lo},\"hi\":{bound},\"captures\":[{captures}]", string(name), string(counter)));
    }
}

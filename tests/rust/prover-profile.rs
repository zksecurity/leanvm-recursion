// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Observe production tracing spans without modifying prover arithmetic.
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use tracing::{span, Event, Metadata, Subscriber};

struct State {
    next: u64,
    spans: HashMap<u64, String>,
    inside_pcs: bool,
    sumchecks: usize,
    started: Option<Instant>,
    elapsed: u128,
    phase_starts: HashMap<u64, Instant>,
    phase_walls: HashMap<String, u128>,
}
struct Counters {
    selected: String,
    control: String,
    acknowledgment: String,
    state: Arc<Mutex<State>>,
}
impl Counters {
    fn mark(&self, command: &str) {
        let mut control = std::fs::OpenOptions::new().write(true).open(&self.control).unwrap();
        let mut acknowledgment = std::io::BufReader::new(std::fs::File::open(&self.acknowledgment).unwrap());
        writeln!(control, "{command}").unwrap();
        control.flush().unwrap();
        let mut response = String::new();
        acknowledgment.read_line(&mut response).unwrap();
        assert_eq!(response.trim(), "ack");
    }
}
impl Subscriber for Counters {
    fn enabled(&self, _: &Metadata<'_>) -> bool { true }
    fn new_span(&self, attributes: &span::Attributes<'_>) -> span::Id {
        let mut state = self.state.lock().unwrap();
        state.next += 1;
        let id = state.next;
        let name = attributes.metadata().name();
        let phase = if name == "PCS open" { "pcs" }
        else if !state.inside_pcs { match name {
            "Commit" => "initial-commit", "Prove bus" => "bus",
            "Prove constraints" => "tables", "Keccak reduction" => "keccak", _ => "",
        }}
        else { match name {
            "Ring switch" => "ring", "Basis" => "basis", "Commit" => "commit",
            "Open" => "open", "Induce" => "induce", "Introduce" => "introduce",
            "Final level" => "final",
            "Counter audit grind" => "grind", "Counter audit OOD" => "ood",
            "Sumcheck" => { let first = state.sumchecks == 0; state.sumchecks += 1; if first { "lanes" } else { "folds" } },
            _ => "",
        }};
        state.spans.insert(id, phase.into());
        span::Id::from_u64(id)
    }
    fn record(&self, _: &span::Id, _: &span::Record<'_>) {}
    fn record_follows_from(&self, _: &span::Id, _: &span::Id) {}
    fn event(&self, _: &Event<'_>) {}
    fn enter(&self, id: &span::Id) {
        let mut state = self.state.lock().unwrap();
        let phase = state.spans[&id.into_u64()].clone();
        if phase == "pcs" { state.inside_pcs = true; }
        if self.selected == "all" && !phase.is_empty() {
            self.mark(&format!("begin {phase}"));
            state.phase_starts.insert(id.into_u64(), Instant::now());
        } else if phase == self.selected {
            self.mark("enable");
            state.started = Some(Instant::now());
        }
    }
    fn exit(&self, id: &span::Id) {
        let mut state = self.state.lock().unwrap();
        let phase = state.spans[&id.into_u64()].clone();
        if self.selected == "all" && !phase.is_empty() {
            let elapsed = state.phase_starts.remove(&id.into_u64()).unwrap().elapsed().as_nanos();
            *state.phase_walls.entry(phase.clone()).or_insert(0) += elapsed;
            self.mark(&format!("end {phase}"));
        } else if phase == self.selected {
            state.elapsed += state.started.take().unwrap().elapsed().as_nanos();
            self.mark("disable");
        }
        if phase == "pcs" { state.inside_pcs = false; }
    }
}

pub fn install(args: &[String]) -> Option<impl FnOnce()> {
    if args.len() != 6 { return None; }
    parallel::init();
    let state = Arc::new(Mutex::new(State { next: 0, spans: HashMap::new(), inside_pcs: false,
        sumchecks: 0, started: None, elapsed: 0,
        phase_starts: HashMap::new(), phase_walls: HashMap::new() }));
    tracing::subscriber::set_global_default(Counters { selected: args[3].clone(), control: args[4].clone(),
        acknowledgment: args[5].clone(), state: state.clone() }).unwrap();
    Some(move || {
        let state = state.lock().unwrap();
        println!("phase_ns={}", state.elapsed);
        for (phase, elapsed) in &state.phase_walls {
            println!("phase_wall_ns {phase} {elapsed}");
        }
    })
}

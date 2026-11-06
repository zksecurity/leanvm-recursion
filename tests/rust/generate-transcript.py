#!/usr/bin/env python3
"""Trace a checked honest proof using temporary copies of pinned verifier sources."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
from pathlib import Path
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile

REVISION = '9d8bce818aa7c7e18e67026e522a9b1539d0a57d'
ROOT = Path(__file__).resolve().parents[2]
# Importing the schedule checker must not leave bytecode in the source tree.
sys.dont_write_bytecode = True


def replace_once(text, before, after):
    assert text.count(before) == 1, before
    return text.replace(before, after)


def main():
    source = Path(sys.argv[1]).resolve()
    assert subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() == REVISION
    with tempfile.TemporaryDirectory(prefix='transcript-', dir=Path(__file__).parent) as temp:
        temp = Path(temp)
        cargo = temp / 'prover'
        (cargo / 'src').mkdir(parents=True)
        deps = '\n'.join(f'{name} = {{ path = "{source}/crates/{name}" }}' for name in ['leanvm_core', 'primitives', 'verifier', 'fiat_shamir'])
        (cargo / 'Cargo.toml').write_text('[package]\nname = "wire-transcript-fixture"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\n' + deps + '\n')
        shutil.copyfile(Path(__file__).with_name('transcript-fixture.rs'), cargo / 'src/main.rs')
        (cargo / 'src/bin').mkdir()
        shutil.copyfile(Path(__file__).with_name('transcript-replay.rs'), cargo / 'src/bin/replay.rs')
        fixture = temp / 'fixture'
        run = subprocess.run(['cargo', 'run', '--release', '--manifest-path', str(cargo / 'Cargo.toml'), '--bin', 'wire-transcript-fixture', '--', str(fixture)], check=True, capture_output=True, text=True)
        print(run.stdout.strip(), file=sys.stderr)
        main_rs = r'''
fn main() {
    let directory = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    let bytes = std::fs::read(directory.join("bytecode.bin")).unwrap();
    let table:Vec<_> = bytes.chunks_exact(8).map(|b|u64::from_le_bytes(b.try_into().unwrap())).collect();
    let bytecode = Bytecode::new(&table);
    let public_input:[u8;32] = std::fs::read(directory.join("public_input.bin")).unwrap().try_into().unwrap();
    let stream = std::fs::read(directory.join("stream.bin")).unwrap();
    let openings = std::fs::read(directory.join("merkle_openings.bin")).unwrap();
    let proof = Proof::load(&stream,&openings).unwrap();
    let layout = layout::build_layout(&bytecode,proof.stream[0].c0,&proof.stream[1..7].iter().map(|e|e.c0).collect::<Vec<_>>()).unwrap();
    let sizes:Vec<_> = [0,layout.log_memory,layout.log_bytecode].into_iter().chain(layout.push.iter().map(|b|b.log_rows)).collect();
    let (_,bus_depth) = multilinear::stack_offsets(&sizes);
    println!("META {{\"memory_log\":{},\"table_rows\":{:?},\"table_heights\":{:?},\"widths\":{:?},\"stack_log\":{},\"placed\":{},\"bus_depth\":{},\"keccak_p\":{},\"rate\":{}}}", layout.log_memory,proof.stream[1..7].iter().map(|e|e.c0).collect::<Vec<_>>(),layout.table_log_heights,layout.tables.iter().map(|t|t.width()).collect::<Vec<_>>(),layout.stack_log,layout.placed,bus_depth,layout.table_log_heights[5]-4,proof.stream[7].c0);
    let summary = verify_execution(&bytecode,&public_input,&proof).unwrap();
    println!("OK {} {} {}",proof.stream.len(),summary.merkle_paths.len(),summary.log_inv_rate);
}
'''
        verifier = temp / 'verifier'
        shutil.copytree(source / 'crates/verifier/src', verifier)
        original = (verifier / 'lib.rs').read_text()
        (verifier / 'lib.rs').write_text(original + main_rs)
        args = ['rustc', '--edition=2024', '-Awarnings', '-O', str(verifier / 'lib.rs'), '-o', str(temp / 'verifier-run')]
        subprocess.run(args, check=True)
        baseline = subprocess.check_output([str(temp / 'verifier-run'), str(fixture)], text=True)
        text = (verifier / 'transcript.rs').read_text()
        text = replace_once(text, 'let mut state = [0u64; STATE_LANES];', 'println!("EVENT {{\\\"op\\\":\\\"seed\\\",\\\"iv\\\":{:?},\\\"public_input\\\":{:?}}}", fiat_shamir_iv.words(), public_input.words());\n        let mut state = [0u64; STATE_LANES];')
        text = replace_once(text, 'fn absorb(&mut self, value: E, tag: u64) {', 'fn absorb(&mut self, value: E, tag: u64) {\n        println!("EVENT {{\\\"op\\\":\\\"absorb\\\",\\\"tag\\\":{},\\\"value\\\":[{},{},{}]}}",tag,value.c0,value.c1,value.c2);')
        text = replace_once(text, 'E::new(self.state[0], self.state[1], self.state[2])', '{ let value = E::new(self.state[0], self.state[1], self.state[2]);\n        println!("EVENT {{\\\"op\\\":\\\"squeeze\\\",\\\"value\\\":[{},{},{}]}}",value.c0,value.c1,value.c2); value }')
        # A polynomial event records reconstructed data, without observing it.
        text = replace_once(text, 'return Ok([vec![constant, claim + E::sum(tail.iter().copied())], tail].concat());', 'let polynomial = [vec![constant, claim + E::sum(tail.iter().copied())], tail].concat();\n            trace_poly(&polynomial);\n            return Ok(polynomial);')
        text = replace_once(text, 'Ok([vec![claim + eq_factor * E::sum(tail.iter().copied())], tail].concat())', 'let polynomial = [vec![claim + eq_factor * E::sum(tail.iter().copied())], tail].concat();\n        trace_poly(&polynomial);\n        Ok(polynomial)')
        text += '\nfn trace_poly(polynomial:&[E]) { println!("POLY {:?}",polynomial.iter().map(|e|[e.c0,e.c1,e.c2]).collect::<Vec<_>>()); }\n'
        text = replace_once(text, 'let height = log2_strict(block_length)?;', 'println!("MERKLE {{\\\"op\\\":\\\"merkle\\\",\\\"height\\\":{},\\\"row_words\\\":{},\\\"leaf_words\\\":{},\\\"queries\\\":{:?}}}",log2_strict(block_length)?,row_words,leaf_words,queries);\n        let height = log2_strict(block_length)?;')
        (verifier / 'transcript.rs').write_text(text)
        whir = (verifier / 'whir.rs').read_text()
        whir = replace_once(whir, 'let levels = config.folds.len();', 'println!("CONFIG {{\\\"folds\\\":{:?},\\\"rates\\\":{:?},\\\"queries\\\":{:?}}}",config.folds,config.log_inv_rates,config.queries);\n    let levels = config.folds.len();')
        whir = replace_once(whir, 'let mut scalar = ONE;', 'let before = running_quad.clone();\n        let introductions:Vec<_> = pending.iter().map(|(p,_)|p.clone()).collect();\n        let mut scalar = ONE;')
        whir = replace_once(whir, 'if final_level {\n            // Finish', 'println!("BOUNDARY {{\\\"lambda\\\":[{},{},{}],\\\"residual\\\":{:?},\\\"introductions\\\":{:?},\\\"combined\\\":{:?}}}",lam.c0,lam.c1,lam.c2,before.iter().map(|e|[e.c0,e.c1,e.c2]).collect::<Vec<_>>(),introductions.iter().map(|p|p.iter().map(|e|[e.c0,e.c1,e.c2]).collect::<Vec<_>>()).collect::<Vec<_>>(),running_quad.iter().map(|e|[e.c0,e.c1,e.c2]).collect::<Vec<_>>());\n        if final_level {\n            // Finish')
        (verifier / 'whir.rs').write_text(whir)
        subprocess.run(args, check=True)
        traced = subprocess.check_output([str(temp / 'verifier-run'), str(fixture)], text=True)
        assert '\n'.join(line for line in traced.splitlines() if line.startswith(('META ', 'OK '))) + '\n' == baseline
        records = []
        metadata = {'boundary_combinations':[]}
        for line in traced.splitlines():
            if line.startswith('META '):
                metadata.update(json.loads(line[5:]))
            elif line.startswith('CONFIG '):
                metadata.update(json.loads(line[7:]))
            elif line.startswith('BOUNDARY '):
                metadata['boundary_combinations'].append(json.loads(line[9:]))
            elif line.startswith('EVENT '):
                records.append(json.loads(line[6:]))
            elif line.startswith('MERKLE '):
                records.append(json.loads(line[7:]))
            elif line.startswith('POLY '):
                records.append({'op':'polynomial', 'coefficients':json.loads(line[5:])})
        metadata['revision'] = REVISION
        metadata['fixture_sha256'] = {name:hashlib.sha256((fixture / name).read_bytes()).hexdigest() for name in ['bytecode.bin','public_input.bin','stream.bin','merkle_openings.bin']}
        spec = importlib.util.spec_from_file_location('schedule', Path(__file__).with_name('transcript-schedule.py'))
        schedule = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(schedule)
        rows, counts = schedule.compare(metadata, records)
        events_file = temp / 'events.csv'
        csv = []
        for event in records:
            if event['op'] == 'seed':
                csv.append(','.join(map(str, event['iv'] + event['public_input'])))
            elif event['op'] == 'absorb':
                csv.append(','.join(map(str, ['A', event['tag']] + event['value'])))
            elif event['op'] == 'squeeze':
                csv.append(','.join(map(str, ['S'] + event['value'])))
        events_file.write_text('\n'.join(csv) + '\n')
        with events_file.open('a') as events:
            for boundary in metadata['boundary_combinations']:
                values = [boundary['lambda']] + boundary['residual'] + [c for intro in boundary['introductions'] for c in intro] + boundary['combined']
                events.write('B,' + ','.join(str(limb) for value in values for limb in value) + '\n')
        replay = subprocess.run(['cargo', 'run', '--release', '--manifest-path', str(cargo / 'Cargo.toml'), '--bin', 'replay', '--', str(events_file)], check=True, capture_output=True, text=True)
        metadata['independent_replay'] = json.loads(replay.stdout)
        metadata['counts'] = counts
        production_fingerprint = [event['value'] for event in records if event['op'] == 'squeeze'][:5]
        assert production_fingerprint == metadata['independent_replay']['typed_first_fingerprint']
        metadata['first_mismatching_row'] = next((row['row'] for row in rows if row['typed'].startswith('different')), None)
        assert metadata['first_mismatching_row'] is None
        assert all(row['typed_count'] == row['count'] for row in rows if row['op'] in ['absorb', 'squeeze'])
        assert metadata['independent_replay']['checked_aligned_squeezes'] == counts['squeeze'] - len(metadata['folds'])
        assert metadata['independent_replay']['checked_boundary_combinations'] == len(metadata['folds'])
        for level, boundary in enumerate(metadata['boundary_combinations']):
            def recorded(row, op):
                return next(event for event in records if event['row'] == row and event['op'] == op)
            assert boundary['lambda'] == recorded(f'whir.level{level}.lambda', 'squeeze')['value']
            assert boundary['residual'] == recorded(f'whir.level{level}.after_fold{metadata["folds"][level]-1}.decoded', 'polynomial')['coefficients']
            intros = ([recorded(f'whir.level{level}.ood_intro.decoded', 'polynomial')['coefficients']] if level + 1 < len(metadata['folds']) else [])
            intros.append(recorded(f'whir.level{level}.query_intro.decoded', 'polynomial')['coefficients'])
            assert boundary['introductions'] == intros
        expected_hashes = {
            'bytecode.bin':'1a07fff1ea644776045601ccb1d8c5ff52d25385170166e8b8ec6327ec2bf190',
            'public_input.bin':'66687aadf862bd776c8fc18b8e9f8e20089714856ee233b3902a591d0d5f2925',
            'stream.bin':'9a38621d9f22b017986f0f0011fee3a61151905d1c6fae5e313e7e0b120658ae',
            'merkle_openings.bin':'1cbb4bf2b4217280b3d975feb194cc322fa83228af5fd79a0b50e90895ca0014',
        }
        assert metadata['fixture_sha256'] == expected_hashes, metadata['fixture_sha256']
        destination = ROOT / 'LeanVmSecurity/Wire/TRANSCRIPT.json'
        destination.write_text('{\n  \"metadata\": ' + json.dumps(metadata) + ',\n  \"rows\": [\n' + ',\n'.join('    ' + json.dumps(row) for row in rows) + '\n  ],\n  \"records\": [\n' + ',\n'.join('    ' + json.dumps(record) for record in records) + '\n  ]\n}\n')
        print(json.dumps(metadata, indent=2), file=sys.stderr)


if __name__ == '__main__':
    main()

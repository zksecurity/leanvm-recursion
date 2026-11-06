// Copyright (c) 2026 zkSecurity. Apache-2.0.
// Replay verifier events with the pinned prover's independent sponge implementation.
use fiat_shamir::FiatShamirState;
use primitives::field::{F64, F192};

fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut lines = text.lines();
    let seed: Vec<u64> = lines
        .next()
        .unwrap()
        .split(',')
        .map(|x| x.parse().unwrap())
        .collect();
    let iv = std::array::from_fn(|i| F64(seed[i]));
    let input = std::array::from_fn(|i| F64(seed[i + 4]));
    let mut sponge = FiatShamirState::new(iv, input);
    let mut typed_prefix = FiatShamirState::new(iv, input);
    let mut absorb_index = 0;
    let mut checked = 0;
    let mut discarded = 0;
    let mut after_nonce = false;
    for line in lines {
        let fields: Vec<_> = line.split(',').collect();
        let nums: Vec<u64> = fields[1..].iter().map(|x| x.parse().unwrap()).collect();
        match fields[0] {
            "A" => {
                let value = F192::new(nums[1], nums[2], nums[3]);
                if nums[0] == 1 {
                    sponge.observe(value);
                    if (8..10).contains(&absorb_index) {
                        typed_prefix.observe(value);
                    }
                } else {
                    assert_eq!(nums[0], 4);
                    let nonce = sponge.grind_pow(17);
                    assert_eq!(value, F192::new(nonce, 0, 0));
                    after_nonce = true;
                }
                absorb_index += 1;
            }
            "S" => {
                let value = F192::new(nums[0], nums[1], nums[2]);
                if after_nonce {
                    assert_eq!(value.c0 & ((1 << 17) - 1), 0);
                    after_nonce = false;
                    discarded += 1;
                } else {
                    assert_eq!(sponge.sample(), value, "squeeze {checked}");
                    checked += 1;
                }
            }
            other => panic!("unexpected event {other}"),
        }
    }
    let typed: Vec<_> = (0..5)
        .map(|_| {
            let x = typed_prefix.sample();
            [x.c0, x.c1, x.c2]
        })
        .collect();
    println!(
        "{{\"checked_squeezes\":{checked},\"discarded_grinding_squeezes\":{discarded},\"absorbed_scalars\":{absorb_index},\"typed_first_fingerprint\":{typed:?}}}"
    );
}

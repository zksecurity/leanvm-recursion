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
    let mut typed_active = true;
    let mut typed = Vec::new();
    let mut checked_aligned_squeezes = 0;
    let mut checked = 0;
    let mut discarded = 0;
    let mut after_nonce = false;
    let mut boundaries = 0;
    for line in lines {
        let fields: Vec<_> = line.split(',').collect();
        let nums: Vec<u64> = fields[1..].iter().map(|x| x.parse().unwrap()).collect();
        match fields[0] {
            "A" => {
                let value = F192::new(nums[1], nums[2], nums[3]);
                if nums[0] == 1 {
                    sponge.observe(value);
                    if typed_active {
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
                    if typed_active {
                        let actual = typed_prefix.sample();
                        assert_eq!(actual, value, "aligned typed squeeze {checked_aligned_squeezes}");
                        if typed.len() < 5 {
                            typed.push([actual.c0, actual.c1, actual.c2]);
                        }
                        checked_aligned_squeezes += 1;
                    }
                    checked += 1;
                }
            }
            "M" => typed_active = false,
            "B" => {
                let value = |i: usize| F192::new(nums[3*i], nums[3*i+1], nums[3*i+2]);
                let lam = value(0);
                let count = (nums.len() / 3 - 7) / 3;
                assert!(count == 1 || count == 2);
                for coefficient in 0..3 {
                    let mut combined = value(1 + coefficient);
                    let mut power = lam;
                    for intro in 0..count {
                        combined += power * value(4 + 3*intro + coefficient);
                        power *= lam;
                    }
                    assert_eq!(combined, value(4 + 3*count + coefficient));
                }
                // Reconstruct c1 from each Boolean sum after combining just (c0,c2).
                let mut target = value(2) + value(3);
                let mut power = lam;
                for intro in 0..count {
                    let base = 4 + 3*intro;
                    target += power * (value(base+1) + value(base+2));
                    power *= lam;
                }
                let base = 4 + 3*count;
                assert_eq!(target + value(base+2), value(base+1));
                boundaries += 1;
            }
            other => panic!("unexpected event {other}"),
        }
    }
    println!(
        "{{\"checked_squeezes\":{checked},\"discarded_grinding_squeezes\":{discarded},\"absorbed_scalars\":{absorb_index},\"typed_first_fingerprint\":{typed:?},\"checked_boundary_combinations\":{boundaries},\"checked_aligned_squeezes\":{checked_aligned_squeezes}}}"
    );
}

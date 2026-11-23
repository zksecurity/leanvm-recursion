/-
  Recursion.KeccakPrice.Program

  Keccak-f[1600] as a program of leanVM's cost machine, written for its price.
-/

module

public import Statement.CostMachine

/-!
# Keccak-f[1600] on the cost machine

**The prices** (`Statement/CostMachine.lean`). A run's price is the sum of its steps' prices. A
position and a literal cost `1`, whatever the literal's size. A primitive costs its argument terms
and its own price; a `let` its two terms and `1`; a call its argument terms, the body and `1`, so a
call binds any number of values at `1`; a constructor its field terms, `1` per field and `1`; a
`case` its term, the alternative, `1` per field it binds and `1`; a closure its terms, `1` per
captured value and `1`, and its application the closure, the arguments, the body, `1` per captured
value and `1`. A natural number is held in limbs of `64` bits: `and`, `or`, `xor`, the shifts, `+`
and `−` cost the larger limb count of their operands and result, `·`, `/`, `%` and the carry-less
product the product of their operands' limb counts, at least the result's. On one-limb operands
every operation costs `1`; no operation is cheaper per limb on larger numbers, so a lane costs the
same alone or packed with others, and packing saves only the positions and literals of the terms.
An array's entry is read at `1`, whatever the entry; an update copies the array, `n + 1` for `n`
entries; an array of `n` entries is built from a list at `n + 1`, and a list's cell is a
constructor of two fields, `3`. There is no complement: `~x` is `x ^^^ (2^64 - 1)`, `2` with its
literal.

**The program** (`keccakFProgram`, `49` bodies). The entry (body `0`) reads the `25` lanes of its
array and calls round `1` on them, the lanes of the complement pattern `complementPattern 0`
complemented. Round `k` (`0 ≤ k < 24`) is two bodies:

* `θ` (body `2k + 1`, `thetaBody`) binds the five column parities `C x` and the five values
  `D x = C (x - 1) ^^^ rot (C (x + 1)) 1` by `let`, and calls `χ` on the `25` lanes `B j` of `ρ`
  and `π`, `B (π i) = rot (a i ^^^ D (i mod 5)) (ρ i)`, as its argument terms. The rotation of a
  lane `v` by `r > 0` is `((v · (2^64 + 1)) >>> (64 - r)) &&& (2^64 - 1)` (`rotT`): the product
  holds `v` twice, side by side, and the shift reads the rotated word off it. Its operations cost
  `2`, `2` and at most `2`, on two limbs, and the term reads `v` once, so with `v = a ^^^ D` it
  costs at most `12`. The rotation by one in `D` is `(c >>> 63) ||| ((c &&& (2^63 - 1)) <<< 1)`
  (`rotOneT`), `9` on a position.
* `χ` (body `2k + 2`, `chiBody`) computes the `25` output lanes as the argument terms of its call
  of round `k + 1`, or, in the last round, of a list made an array. A lane is
  `(b₀ ^^^ k) ^^^ (b₁' ∘ b₂')`, `∘` an `and` or an `or`, `b₁'` and `b₂'` the lanes or their
  complements, and the literal `k` the complement and, at lane `0`, `ι`'s round constant
  (`chiLane`, `chiLaneT`): `5` and `2` for each complement or constant.

**Lane complementing.** A lane of `χ`, `b₀ ^^^ (~b₁ &&& b₂)`, costs `7`: `5` and a complement. The
program instead keeps the state with some lanes complemented, round `k`'s input by the pattern
`complementPattern k` (bit `i` for lane `i`). `θ`, `ρ` and `π` are linear and map a lane of all
zeros or all ones to one, so `χ`'s inputs carry the pattern `bMask` of the round's input pattern
and its outputs the next round's pattern. With its inputs `b₀, b₁, b₂` complemented by
`c₀, c₁, c₂` and its output by `c`, a lane needs one complement when `c₁ = c₂`
(`~t₁ &&& t₂` of the stored `b₁, b₂` is `b₁ &&& b₂`, `~(b₁ ||| b₂)`, `~b₁ &&& b₂` or `b₁ &&& ~b₂`,
and the outer complement goes into `k` or turns `and` into `or`) and none otherwise (`chiLane`).
The patterns are a shortest path through the `2^25` patterns of each round, the complements of the
input and output and lane `0`'s constant counted: `161` literals, against `624` without
complementing and `175` with the best pattern held in every round but the first and the last.

**The price** (`Recursion/KeccakPrice/Price.lean`): at most `13196` on every state, below
`13196` exactly when a lane entering a rotation by `r > 0` is below `2^(64 - r)`. A round is
`θ`'s `110` for `C` and `D`, `3` for lane `0` and at most `12` for each of the other `24` lanes, the
call, and `χ`'s `125` with `2` for each literal and the call: at most about `402 + 140`.
-/

namespace Recursion.KeccakPrice

open LeanVM.Cost LeanVM.Parameters

@[expose] public section

/-! ## Terms -/

/-- `2^64 - 1`, a lane of ones. -/
def wordMask : ℕ := 18446744073709551615

/-- A natural-number literal. -/
def litT (n : ℕ) : Term := .literal (.nat n)

/-- `t ^^^ u`. -/
def xorT (t u : Term) : Term := .primitive .bitwiseXor [t, u]

/-- `t &&& u`. -/
def andT (t u : Term) : Term := .primitive .bitwiseAnd [t, u]

/-- `t ||| u`. -/
def orT (t u : Term) : Term := .primitive .bitwiseOr [t, u]

/-- `t >>> u`. -/
def shrT (t u : Term) : Term := .primitive .shiftRight [t, u]

/-- `t <<< u`. -/
def shlT (t u : Term) : Term := .primitive .shiftLeft [t, u]

/-- `t · u`. -/
def mulT (t u : Term) : Term := .primitive .multiply [t, u]

/-- `t`, complemented if `b`. -/
def notIfT (b : Bool) (t : Term) : Term := if b then xorT t (litT wordMask) else t

/-- A lane rotated by one: `(c >>> 63) ||| ((c &&& (2^63 - 1)) <<< 1)`. -/
def rotOneT (t : Term) : Term :=
  orT (shrT t (litT 63)) (shlT (andT t (litT 9223372036854775807)) (litT 1))

/-- A lane rotated by `r < 64`: itself at `0`, otherwise `((v · (2^64 + 1)) >>> (64 - r)) &&&
(2^64 - 1)`. -/
def rotT (t : Term) (r : ℕ) : Term :=
  if r = 0 then t else
    andT (shrT (mulT t (litT 18446744073709551617)) (litT (64 - r))) (litT wordMask)

/-- The list of the values of the terms. -/
def listT : List Term → Term
  | [] => .constructor 0 []
  | t :: ts => .constructor 1 [t, listT ts]

/-! ## The complement patterns -/

/-- **The complement patterns**: round `k`'s input has lane `i` complemented if bit `i` of entry
`k` is set; entry `24` is the output's. -/
def complementPatterns : List ℕ :=
  [0x0400000, 0x06cb351, 0x1061184, 0x0262918, 0x100e090, 0x080c431, 0x026e059, 0x1188518,
    0x111ab11, 0x0128d99, 0x0380424, 0x0189060, 0x0609086, 0x0424182, 0x0426184, 0x0441a0a,
    0x181e04d, 0x0830484, 0x0380862, 0x0c0d991, 0x100e090, 0x080c431, 0x026e078, 0x0114501,
    0x0000000]

/-- Round `k`'s input pattern. -/
def complementPattern (k : ℕ) : ℕ := complementPatterns.getD k 0

/-- Lane `i` of the pattern `p`. -/
def complemented (p i : ℕ) : Bool := p.testBit i

/-- The parity of column `x` of the pattern `p`. -/
def columnParity (p x : ℕ) : Bool :=
  complemented p x ^^ complemented p (x + 5) ^^ complemented p (x + 10) ^^
    complemented p (x + 15) ^^ complemented p (x + 20)

/-- `π`'s inverse: the lane that `ρ` and `π` move to lane `j`. -/
def piInv (j : ℕ) : ℕ :=
  [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21].getD j 0

/-- **The pattern of `χ`'s inputs**: lane `j` after `θ`, `ρ` and `π` of a state complemented by
`p`. -/
def bMask (p j : ℕ) : Bool :=
  complemented p (piInv j) ^^ (columnParity p ((piInv j + 4) % 5) ^^
    columnParity p ((piInv j + 1) % 5))

/-! ## χ -/

/-- A lane of `χ`: `(b₀ ^^^ k) ^^^ (b₁' ∘ b₂')`, `b₁'` and `b₂'` complemented if `notY` and
`notZ`, `∘` an `and` if `isAnd` and an `or` otherwise, `k` holding a complement if `notX`. -/
structure ChiLane where
  /-- The complement in `b₀`'s literal. -/
  notX : Bool
  /-- `b₁` complemented. -/
  notY : Bool
  /-- `b₂` complemented. -/
  notZ : Bool
  /-- An `and` (otherwise an `or`). -/
  isAnd : Bool

/-- **The lane of `χ`** for inputs complemented by `c₀, c₁, c₂` and the output by `c`. -/
def chiLane (c₀ c₁ c₂ c : Bool) : ChiLane :=
  if c₁ = c₂ then
    if c₀ = c then ⟨false, !c₁, c₁, true⟩ else ⟨false, c₁, !c₁, false⟩
  else ⟨c₀ ^^ c ^^ !c₁, false, false, c₁⟩

/-- The lane of `χ` at lane `i = x + 5y` between the patterns `p` (the round's input) and `q`
(its output): inputs `x`, `x + 1` and `x + 2` of row `y`. -/
def chiLaneAt (p q i : ℕ) : ChiLane :=
  chiLane (bMask p i) (bMask p (i - i % 5 + (i + 1) % 5)) (bMask p (i - i % 5 + (i + 2) % 5))
    (complemented q i)

/-- The literal of `b₀` at lane `i` with the round constant `rc`: the complement, and `rc` at
lane `0`. -/
def chiConst (f : ChiLane) (rc i : ℕ) : ℕ :=
  (if f.notX then wordMask else 0) ^^^ (if i = 0 then rc else 0)

/-- **A lane of `χ`** on the lanes at positions `i₀, i₁, i₂` with the literal `k`, `b₀` alone if
`k = 0`. -/
def chiLaneT (f : ChiLane) (k i₀ i₁ i₂ : ℕ) : Term :=
  xorT (if k = 0 then .position i₀ else xorT (.position i₀) (litT k))
    ((if f.isAnd then andT else orT) (notIfT f.notY (.position i₁)) (notIfT f.notZ (.position i₂)))

/-- Round `k`'s constant. -/
def roundConstant (k : ℕ) : ℕ := (keccakRC.getD k 0).toNat

/-- Lane `i` of round `k`'s `χ` and `ι`, on `χ`'s arguments. -/
def chiOutT (k i : ℕ) : Term :=
  let f := chiLaneAt (complementPattern k) (complementPattern (k + 1)) i
  chiLaneT f (chiConst f (roundConstant k) i) i (i - i % 5 + (i + 1) % 5) (i - i % 5 + (i + 2) % 5)

/-- **`χ` and `ι` of round `k`** on `B` (positions `0` to `24`): the call of the next round's `θ`
on the `25` lanes, after the last round the array of the lanes. -/
def chiBody (k : ℕ) : Term :=
  if k = 23 then .primitive .arrayOfList [listT (List.ofFn fun i : Fin 25 ↦ chiOutT k i)]
  else .call (2 * k + 3) (List.ofFn fun i : Fin 25 ↦ chiOutT k i)

/-! ## θ, ρ, π -/

/-- Column `x`'s parity, below `x` earlier `let`s: lanes `x + 5y` at positions `x + (x + 5y)`. -/
def columnT (x : ℕ) : Term :=
  xorT (xorT (xorT (xorT (.position (x + x)) (.position (x + x + 5))) (.position (x + x + 10)))
    (.position (x + x + 15))) (.position (x + x + 20))

/-- `D x`, below the five parities and `x` earlier `D`s: `C (x - 1) ^^^ rot (C (x + 1)) 1`,
`C j` at position `x + 4 - j`. -/
def dT (x : ℕ) : Term :=
  xorT (.position (x + 4 - (x + 4) % 5)) (rotOneT (.position (x + 4 - (x + 1) % 5)))

/-- `ρ`'s rotation of the lane `π` moves to lane `j`. -/
def rhoAt (j : ℕ) : ℕ := keccakRho.getD (piInv j) 0

/-- Lane `j` of `B`, below the `10` `let`s: `rot (a i ^^^ D (i mod 5)) (ρ i)` for `i = piInv j`,
`a i` at position `10 + i` and `D x` at `4 - x`. -/
def bT (j : ℕ) : Term :=
  rotT (xorT (.position (10 + piInv j)) (.position (4 - piInv j % 5))) (rhoAt j)

/-- **`θ`, `ρ` and `π`** on the lanes (positions `0` to `24`): the parities and `D` by `let`, then
the call of `χ` (body `chi`) on `B`. -/
def thetaBody (chi : ℕ) : Term :=
  .letIn (columnT 0) <| .letIn (columnT 1) <| .letIn (columnT 2) <| .letIn (columnT 3) <|
    .letIn (columnT 4) <| .letIn (dT 0) <| .letIn (dT 1) <| .letIn (dT 2) <| .letIn (dT 3) <|
      .letIn (dT 4) <| .call chi (List.ofFn fun j : Fin 25 ↦ bT j)

/-! ## The program -/

/-- **The entry**, on the state's array: the call of round `0`'s `θ` on its lanes, complemented by
`complementPattern 0`. -/
def entryBody : Term :=
  .call 1 (List.ofFn fun i : Fin 25 ↦
    notIfT (complemented (complementPattern 0) i)
      (.primitive .arrayGet [.position 0, litT i, litT 0]))

/-- Body `n`: the entry, then round `k`'s `θ` at `2k + 1` and `χ` at `2k + 2`. -/
def keccakFBody (n : ℕ) : Term :=
  if n = 0 then entryBody else if n % 2 = 1 then thetaBody (n + 1) else chiBody ((n - 2) / 2)

/-- **Keccak-f[1600] on the cost machine**: function `0` on a state's encoding, the array of its
`25` lanes, returns the permuted state's. -/
def keccakFProgram : MachineProgram := Array.ofFn fun n : Fin 49 ↦ keccakFBody n

end

end Recursion.KeccakPrice

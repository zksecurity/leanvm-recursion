/-
  RecursionStatement.Count.Check

  The escape checker, counted, at Keccak-256's and Keccak-f[1600]'s answers, for a counted doom.
-/

module

public import RecursionStatement.Count
public import RecursionStatement.Check
public import RecursionStatement.Cost
public import RecursionStatement.Fresh
public import RecursionStatement.Count.Verifier.Whir

/-!
# The escape checker, counted

Each definition counts the function of `RecursionStatement/Check.lean` of the same name, at
Keccak-256's answers (`keccakAnswers`) and Keccak-f[1600]'s (`keccakPermAnswers`), for a counted
doom `d`. The prices of the parts it does not count step by step:

* **Keccak**: Keccak-256 of `n` bytes at `keccak256Price n`, `⌊n/136⌋ + 1` blocks at the block
  price of the tree extractor's compiled Keccak-256 (`keccakBlockBudget`); Keccak-f[1600] at
  `keccakFPrice`, the price of leanVM's compiled permutation. A lookup in the list (`listedTable`) is
  the membership test, at most `n + 1` steps per listed input, and Keccak-256 (`lookupPrice`).
* **The sponge**: an absorption or a squeeze at `spongePrice`, one permutation and `64` steps for
  its input's `25` lanes, the queue of at most `4` scalars and the challenge's three limbs.
* **An opening** (`openPhaseWithHash`) at `openPrice`: the shape test (a step per word of every
  leaf and per sibling), the positions, and per opening its leaf's bytes, their hash, and per
  sibling the `64` bytes of a node and their hash.
* **A committed word** (`listedWordC`) is tabulated when it is committed, at `wordPrice`: the
  answered pairs of the listed inputs once, and the descent from the root at each of the `2^height`
  positions (`descendPrice`: per level a pass over the pairs, comparing digests and lengths). Every
  later read of the word is one step.
* **The verifier's program**: the counted copy of leanVM's verifier program (`programC`,
  `RecursionStatement/Count/Verifier/Whir.lean`), its computation between two events counted at its
  operation count (its `tick`s); building the program or the seeding, which read the program's
  bytecode, at `bytecodePrice` (two steps per bytecode word), and the bytes of the IV input at a
  step each.

The events of a history are appended one at a time, a step per event of the history so far, as
the run builds it.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## Prices -/

/-- **Keccak-256 of `n` bytes**: `⌊n/136⌋ + 1` blocks, each at `keccakBlockBudget`. -/
def keccak256Price (n : ℕ) : ℕ := (n / 136 + 1) * keccakBlockBudget

/-- **A lookup of `n` bytes in the list `keys`**: the membership test, at most `n + 1` steps per
key, and Keccak-256 of the input. -/
def lookupPrice (keys : List Bytes) (n : ℕ) : ℕ := keys.length * (n + 1) + 1 + keccak256Price n

/-- **An absorption or a squeeze**: one Keccak-f[1600] and `64` steps. -/
def spongePrice : ℕ := Recursion.keccakFPrice + 64

/-- **A phase of openings**, for a hash of price `hp n` on `n` bytes: the shape test, and per
opening its leaf's bytes and their hash, and per sibling a node's `64` bytes and their hash. -/
def phasePrice (hp : ℕ → ℕ) (phase : List Opening) : ℕ :=
  (phase.map fun o ↦
      10 * o.leaf.length + hp (8 * o.leaf.length) + o.path.length * (66 + hp 64) + 8).sum +
    phase.length + 2

/-- **An opening of a phase at the positions `ps`**: the phase and the positions compared. -/
def openPrice (hp : ℕ → ℕ) (ps : List ℕ) (phase : List Opening) : ℕ :=
  phasePrice hp phase + ps.length

/-- **The phases of a proof's openings.** -/
def openingsPrice (hp : ℕ → ℕ) (os : List (List Opening)) : ℕ := (os.map (phasePrice hp)).sum

/-- The total length of a list of byte strings. -/
def bytesSize (keys : List Bytes) : ℕ := (keys.map List.length).sum

/-- **The descent from a root of height `ht`** among the answered pairs of `keys`: per level, a
pass over the pairs comparing digests and lengths, and the leaf's words. -/
def descendPrice (keys : List Bytes) (ht : ℕ) : ℕ :=
  (ht + 1) * (2 * bytesSize keys + 16 * keys.length + 8)

/-- **The answered pairs of `keys`**: a lookup of each key. -/
def pairsPrice (keys : List Bytes) : ℕ :=
  (keys.map fun x ↦ lookupPrice keys x.length + 1).sum + 1

/-- **A committed word of height `ht`, tabulated**: the answered pairs once, and the descent at
each position. -/
def wordPrice (keys : List Bytes) (ht : ℕ) : ℕ := pairsPrice keys + 2 ^ ht * (descendPrice keys ht + 1)

/-- **The program's bytecode**: two steps per word. -/
def bytecodePrice (prog : LeanIsaProgram) : ℕ := 2 * (bytecodeWords prog).length + 2

/-- **An event of a run**: the history and the roots of at most `T` and `R` entries, the run of at
most `n` quarters, `m` phases of openings left, a committed word at most `Wp`. -/
def runEventPrice (T R n m Wp : ℕ) : ℕ := 2 * spongePrice + T + R + 2 * n + 2 * m + Wp + 16

/-! ## The run -/

section Run

variable (H : Bytes → Option Digest) (hp : ℕ → ℕ)

/-- An absorption. -/
def absorbS (sp : Sponge) (x : E) (tag : ℕ) : Counted (Option Sponge) :=
  priced spongePrice (absorb (m := Option) keccakPermAnswers sp x tag)

/-- A squeeze. -/
def squeezeS (sp : Sponge) : Counted (Option (E × Sponge)) :=
  priced spongePrice (squeeze (m := Option) keccakPermAnswers sp)

/-- An opening of a phase. -/
def openS (root : Digest) (height width : ℕ) (ps : List ℕ) (phase : List Opening) :
    Counted (Option (Option (List (List K)))) :=
  priced (openPrice hp ps phase) (openPhaseWithHash (m := Option) H root height width ps phase)

/-- **`xrunW`, counted**, for counted words `W`. -/
def xrunW (W : Digest → ℕ → ℕ → Counted Word) {α : Type} : CProgram α →
    VerifierProgramState → List Ev → Counted (Option (α × VerifierProgramState × List Ev))
  | .tick n k, s, h => do
    tick n
    xrunW W k s h
  | .ret a, s, h => step (some (a, s, h))
  | .fail, _, _ => step none
  | .read k, s, h => match s.stream with
    | [] => step none
    | x :: xs => do
      let sp ← absorbS s.sponge x dsObserve
      match sp with
      | none => step none
      | some sp => do
        let h' ← Counted.append h [Ev.read x]
        tick 1
        xrunW W (k x) { s with sponge := sp, stream := xs } h'
  | .sample k, s, h => do
    let r ← squeezeS s.sponge
    match r with
    | none => step none
    | some r => do
      let h' ← Counted.append h [Ev.sample r.1]
      tick 1
      xrunW W (k r.1) { s with sponge := r.2 } h'
  | .grind bits k, s, h => match s.stream with
    | [] => step none
    | n :: xs => do
      let sp ← absorbS s.sponge n dsPowNonce
      match sp with
      | none => step none
      | some sp => do
        let r ← squeezeS sp
        match r with
        | none => step none
        | some r => do
          tick 1
          if powOk bits r.1 then do
            let h' ← Counted.append h [Ev.grind bits]
            tick 1
            xrunW W k { s with sponge := r.2, stream := xs } h'
          else step none
  | .commit height width k, s, h => match s.stream with
    | x0 :: x1 :: xs => do
      let sp0 ← absorbS s.sponge x0 dsObserve
      match sp0 with
      | none => step none
      | some sp0 => do
        let sp1 ← absorbS sp0 x1 dsObserve
        match sp1 with
        | none => step none
        | some sp1 => do
          tick 1
          match digestFromHalves (x0, x1) with
          | some root => do
            let roots ← Counted.append s.roots [(root, height, width)]
            let word ← W root height width
            let h' ← Counted.append h [Ev.commit height width word]
            tick 1
            xrunW W k { s with sponge := sp1, stream := xs, roots := roots } h'
          | none => step none
    | _ => step none
  | .query i ps k, s, h => do
    tick (min i s.roots.length + 1)
    match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      let r ← openS H hp root height width ps phase
      match r with
      | some (some rows) => do
        let h' ← Counted.append h [Ev.query rows]
        tick 1
        xrunW W (k rows) { s with openings := rest } h'
      | _ => step none
    | _, _ => step none

/-- **`runWithHash`, counted**, in `Option`: `none` where an answer is missing, `some none` on
rejection. -/
def run {α : Type} : CProgram α → VerifierProgramState →
    Counted (Option (Option (α × VerifierProgramState)))
  | .tick n k, s => do
    tick n
    run k s
  | .ret a, s => step (some (some (a, s)))
  | .fail, _ => step (some none)
  | .read k, s => match s.stream with
    | [] => step (some none)
    | x :: xs => do
      let sp ← absorbS s.sponge x dsObserve
      match sp with
      | none => step none
      | some sp => do
        tick 1
        run (k x) { s with sponge := sp, stream := xs }
  | .sample k, s => do
    let r ← squeezeS s.sponge
    match r with
    | none => step none
    | some r => do
      tick 1
      run (k r.1) { s with sponge := r.2 }
  | .grind bits k, s => match s.stream with
    | [] => step (some none)
    | n :: xs => do
      let sp ← absorbS s.sponge n dsPowNonce
      match sp with
      | none => step none
      | some sp => do
        let r ← squeezeS sp
        match r with
        | none => step none
        | some r => do
          tick 1
          if powOk bits r.1 then do
            tick 1
            run k { s with sponge := r.2, stream := xs }
          else step (some none)
  | .commit height width k, s => match s.stream with
    | x0 :: x1 :: xs => do
      let sp0 ← absorbS s.sponge x0 dsObserve
      match sp0 with
      | none => step none
      | some sp0 => do
        let sp1 ← absorbS sp0 x1 dsObserve
        match sp1 with
        | none => step none
        | some sp1 => do
          tick 1
          match digestFromHalves (x0, x1) with
          | some root => do
            let roots ← Counted.append s.roots [(root, height, width)]
            tick 1
            run k { s with sponge := sp1, stream := xs, roots := roots }
          | none => step (some none)
    | _ => step (some none)
  | .query i ps k, s => do
    tick (min i s.roots.length + 1)
    match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      let r ← openS H hp root height width ps phase
      match r with
      | some (some rows) => do
        tick 1
        run (k rows) { s with openings := rest }
      | some none => step (some none)
      | none => step none
    | _, _ => step (some none)

/-- **The seeding's hash steps, counted**: each input built, a step per byte, and hashed. -/
def hsRun : List (List Digest → Bytes) → List Digest → Counted (Option (List Digest))
  | [], ds => step (some ds)
  | f :: fs, ds => do
    tick ((f ds).length + 1)
    let d ← priced (hp (f ds).length) (H (f ds))
    match d with
    | none => step none
    | some d => do
      let ds' ← Counted.append ds [d]
      hsRun fs ds'

/-- **The seeding, counted**: the hash steps, then the permutation of the final input. -/
def seedRun (σ : Seed) : Counted (Option KeccakState) := do
  let ds ← hsRun H hp σ.hs []
  match ds with
  | none => step none
  | some ds => priced spongePrice (keccakPermAnswers (σ.fin ds))

/-- **`Rom.verify`, counted**: the seeding, the run, and the stream and openings consumed. -/
def verify (σ : Seed) (P : CProgram Bool) (π : Proof) : Counted (Option Bool) := do
  let seed ← seedRun H hp σ
  match seed with
  | none => step none
  | some seed => do
    let r ← run H hp P ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
    match r with
    | some (some (true, s)) => step (some (s.stream.isEmpty && s.openings.isEmpty))
    | some _ => step (some false)
    | none => step none

end Run

/-- **`VerifierProgram.after`, counted**: a step per event, the verifier's computation between
them, and the residual program once its next event or return is reached. -/
def after {α : Type} : CProgram α → List Ev → Counted (Option (VerifierProgram α))
  | .tick n k, es => do tick n; after k es
  | p, [] => step (some p.erase)
  | .read k, Ev.read x :: es => do tick 1; after (k x) es
  | .sample k, Ev.sample c :: es => do tick 1; after (k c) es
  | .grind b k, Ev.grind b' :: es => do tick 1; if b = b' then after k es else step none
  | .commit h w k, Ev.commit h' w' _ :: es => do
    tick 1
    if h = h' ∧ w = w' then after k es else step none
  | .query _ _ k, Ev.query rows :: es => do tick 1; after (k rows) es
  | _, _ :: _ => step none

/-! ## The listed run -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The verifier's program, counted.** -/
abbrev programC : CProgram Bool :=
  CV.leanVmVerifierProgramC (bytecodeWords prog) (publicInputDigest input)

/-- The listed inputs, the IV input first. -/
abbrev keysOf (L : List Bytes) : List Bytes := ivInput prog :: L

/-- **The IV input and the program, built**: the bytecode three times (the IV input's bytes, the
seeding's and the program's bytecode), and the IV input's bytes. -/
def setupPrice : ℕ := 3 * bytecodePrice prog + 2 * (ivInput prog).length + 4

/-- **A committed word, tabulated**, from the listed answers. -/
def word (L : List Bytes) (root : Digest) (height width : ℕ) : Counted Word :=
  priced (wordPrice (keysOf prog L) height)
    (listedWordC (listedTable prog keccakAnswers L) (keysOf prog L) root height width)

/-- **`historyC`, counted.** -/
def historyC (L : List Bytes) (π : Proof) : Counted (List Ev) := do
  tick (setupPrice prog)
  let seed ← seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)
  match seed with
  | some seed => do
    let r ← Steps.xrunW (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L)) (word prog L)
      (programC prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []
    match r with
    | some (_, _, hist) => step hist
    | none => step []
  | none => step []

/-- **`listedRoots`, counted.** -/
def listedRoots (L : List Bytes) (π : Proof) : Counted (List (Digest × ℕ × ℕ)) := do
  tick (setupPrice prog)
  let seed ← seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)
  match seed with
  | some seed => do
    let r ← run (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (programC prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
    match r with
    | some (some (_, s)) => step s.roots
    | _ => step []
  | none => step []

/-- **The verifier's run with Keccak-256's answers, counted.** -/
def accepts (π : Proof) : Counted Bool := do
  tick (setupPrice prog)
  let v ← verify keccakAnswers keccak256Price (seedOf prog input) (programC prog input) π
  step (decide (v = some true))

/-! ## The checks -/

/-- **`boundaryB`, counted**: the last event found. -/
def boundaryB (h : List Ev) : Counted Bool :=
  match h with
  | [] => step true
  | _ => do
    let e ← Counted.getLast? h
    step (match e with
      | some (Ev.read _) => true
      | some (Ev.grind _) => true
      | some (Ev.commit _ _ _) => true
      | _ => false)

/-- No boundary at the prefix of `h_e` of length `n`, if it is past `h`, counted. -/
def noBoundaryAt (h h_e : List Ev) (n : ℕ) : Counted Bool := do
  tick (h.length + 1)
  if h.length < n then do
    let t ← Counted.take n h_e
    let b ← Steps.boundaryB t
    step (!b)
  else step true

/-- **`groupEndB`, counted**: the boundaries past `h` up to `h_e`, and the program after `h_e`. -/
def groupEndB (P : CProgram Bool) (h h_e : List Ev) : Counted Bool := do
  let ns ← Counted.range (h_e.length + 1)
  tick (h_e.length + 1)
  let ok ← Counted.all ns (noBoundaryAt h h_e)
  if ok then do
    let p ← after P h_e
    step (match p with
      | some p => moveB p
      | none => false)
  else step false

/-- The descent at position `v`, priced. -/
def descendS (keys : List Bytes) (pairs : List (Bytes × Digest)) (r : Digest × ℕ × ℕ) (v : ℕ) :
    Counted Bool :=
  priced (descendPrice keys r.2.1) (Extraction.MerkleProofs.descend pairs r.2.2 r.2.1 r.1 v).isSome

/-- **`completeB`, counted**: the descent at every position. -/
def completeB (keys : List Bytes) (pairs : List (Bytes × Digest)) (r : Digest × ℕ × ℕ) :
    Counted Bool := do
  let vs ← Counted.range (2 ^ r.2.1)
  Counted.all vs (descendS keys pairs r)

/-- An opening event, counted. -/
def isQueryS (e : Ev) : Counted Bool := step (match e with
  | Ev.query _ => true
  | _ => false)

/-- **`opensB`, counted.** -/
def opensB (h h_e : List Ev) : Counted Bool := do
  tick (h.length + 1)
  let rest ← Counted.drop h.length h_e
  Counted.any rest isQueryS

/-- Two inputs, compared and, when they differ, hashed. -/
def sameDigestS (x y : Bytes) : Counted Bool := do
  let ne ← priced (min x.length y.length + 1) (decide (x ≠ y))
  if ne then
    priced (keccak256Price x.length + keccak256Price y.length + 5) (sameDigestB keccakAnswers x y)
  else step false

/-- An input against every listed input. -/
def collidesWithS (L : List Bytes) (x : Bytes) : Counted Bool := do
  tick (setupPrice prog)
  Counted.any (keysOf prog L) (sameDigestS x)

/-- **`collisionB`, counted**, at Keccak-256's answers: per pair, the inputs compared and, when
they differ, both hashed. -/
def collisionB (L : List Bytes) : Counted Bool := do
  tick (setupPrice prog)
  Counted.any (keysOf prog L) (collidesWithS prog L)

/-- The group from the boundary at `n` ends at `e`, counted. -/
def groupEndTest (P : CProgram Bool) (hist : List Ev) (n e : ℕ) : Counted Bool := do
  let hn ← Counted.take n hist
  let he ← Counted.take e hist
  Steps.groupEndB P hn he

/-- **`groupEndAt`, counted.** -/
def groupEndAt (P : CProgram Bool) (hist : List Ev) (n : ℕ) : Counted (Option ℕ) := do
  tick (hist.length + 1)
  let es ← Counted.range (hist.length + 1)
  let es' ← Counted.filter (fun e ↦ step (decide (n ≤ e))) es
  Counted.find? es' (groupEndTest P hist n)

/-- **The answered pairs of the listed inputs, counted.** -/
def pairs (L : List Bytes) : Counted (List (Bytes × Digest)) := do
  tick (setupPrice prog)
  priced (pairsPrice (keysOf prog L))
    (Extraction.answerPairs (listedTable prog keccakAnswers L) (keysOf prog L))

/-- **The commitments of a history, counted**: a pass over it and over its commitments. -/
def commitCount (h : List Ev) : Counted ℕ := priced (2 * h.length + 2) (commits h).length

/-- **An escape from the prefix of length `n`**, counted: the boundary, the doom, the group's end,
the doom there, and where the group opens columns the completeness of the committed words. -/
def escapeAt (d : List Ev → Counted Bool) (L : List Bytes) (π : Proof) (hist : List Ev) (n : ℕ) :
    Counted Bool := do
  let hn ← Counted.take n hist
  let b ← Steps.boundaryB hn
  if !b then step false else do
  let dn ← d hn
  if !dn then step false else do
  tick 1
  let ge ← Steps.groupEndAt (programC prog input) hist n
  match ge with
  | some e => do
    let he ← Counted.take e hist
    let de ← d he
    if de then step false else do
    let o ← Steps.opensB hn he
    if !o then step true else do
    let roots ← Steps.listedRoots prog input L π
    let nc ← commitCount hn
    let rs ← Counted.take nc roots
    let ps ← pairs prog L
    Counted.all rs (Steps.completeB (keysOf prog L) ps)
  | none => step false

/-- **The escape checker, counted**, at Keccak-256's and Keccak-f[1600]'s answers, for the counted
doom `d`: the listed history once, the collision test, the run, then at each prefix the boundary,
the doom, the group's end, the doom there, and where the group opens columns the completeness of
the committed words. -/
def escapeCheck (d : List Ev → Counted Bool) (L : List Bytes) (π : Proof) : Counted Bool := do
  let hist ← Steps.historyC prog input L π
  let c ← Steps.collisionB prog L
  if c then step false else do
  let a ← accepts prog input π
  if !a then step false else do
  tick (hist.length + 1)
  tick 1
  let ns ← Counted.range (hist.length + 1)
  Counted.any ns (escapeAt prog input d L π hist)

/-! ## The checker's budget -/

/-- **The events of a run on `π`**: at most `leanVmCost` quarters of reads, challenges, proofs of
work and commitments (each at least one, `costLE_leanVmProgram`), and one opening per phase of
`π`'s openings. -/
def eventsBound (π : Proof) : ℕ := leanVmCost + π.openings.length

/-- **The weighted length of a history on `π`**: `gapMax + 1` per event of at most `eventsBound π`,
and `gapMax`, the bound on a history's events at which the doom's walks are paced. -/
def histBound (π : Proof) : ℕ := (gapMax + 1) * eventsBound π + gapMax

/-- **The seeding**, at a hash of price `hp`: the IV input's bytes and their hash, and the
permutation. -/
def seedPrice (hp : ℕ → ℕ) : ℕ := (ivInput prog).length + hp (ivInput prog).length + spongePrice + 4

/-- **A run of the verifier on `π`**, at a hash of price `hp` and words of price `Wp`: at most
`eventsBound π + 1` events, the phases of `π`'s openings, and the verifier's computation between
the events, its lead and at most `gapMax` per event. -/
def runPrice (hp : ℕ → ℕ) (π : Proof) (Wp : ℕ) : ℕ :=
  (eventsBound π + 1) * runEventPrice 0 0 leanVmCost π.openings.length Wp +
    openingsPrice hp π.openings + CV.verifierLead + gapMax * eventsBound π

/-- **The listed run**, with the setup, the seeding and the run at the listed lookups. -/
def listedRunPrice (L : List Bytes) (π : Proof) (Wp : ℕ) : ℕ :=
  setupPrice prog + seedPrice prog (lookupPrice (keysOf prog L)) +
    runPrice (lookupPrice (keysOf prog L)) π Wp + 2

/-- **The verifier's run** with Keccak-256's answers. -/
def acceptsPrice (π : Proof) : ℕ :=
  setupPrice prog + seedPrice prog keccak256Price + runPrice keccak256Price π 0 + 3

/-- **The collision test**: per pair of listed inputs, the inputs compared and hashed. -/
def collisionPrice (L : List Bytes) : ℕ :=
  setupPrice prog + (keysOf prog L).length * (setupPrice prog + (keysOf prog L).length *
    (bytesSize (keysOf prog L) + 2 * keccak256Price (bytesSize (keysOf prog L)) + 8) + 2) + 1

/-- **The group's end from a boundary**, in a history of at most `ℓ` events: the boundaries past it
and the program after each candidate end, its computation the verifier's lead and at most `gapMax`
per event. -/
def groupEndPrice (ℓ : ℕ) : ℕ :=
  2 * (ℓ + 1) + (ℓ + 1) * (3 * ℓ + 7) + 2 * ℓ + 4 + CV.verifierLead + gapMax * ℓ

/-- **The search for the group's end**: the candidates, and the test at each. -/
def groupEndAtPrice (ℓ : ℕ) : ℕ :=
  5 * (ℓ + 1) + 2 + (ℓ + 1) * (2 * (ℓ + 1) + groupEndPrice ℓ + 1)

/-- **The completeness of a word** of height at most `costHeight`: the descent at every position. -/
def completePrice (keys : List Bytes) : ℕ :=
  2 ^ costHeight + 2 + 2 ^ costHeight * (descendPrice keys costHeight + 1)

/-- **A prefix of the listed history**, at most `ℓ` events, a doom of at most `Bd` steps: the
prefix, the boundary, the doom twice, the group's end, the openings and, where the group opens
columns, the listed run and the completeness of at most `leanVmCost` committed words. -/
def prefixPrice (L : List Bytes) (π : Proof) (ℓ Bd : ℕ) : ℕ :=
  2 * Bd + 10 * ℓ + 20 + groupEndAtPrice ℓ + listedRunPrice prog L π 0 + leanVmCost +
    setupPrice prog + pairsPrice (keysOf prog L) + leanVmCost * (completePrice (keysOf prog L) + 1)

/-- **The escape checker's budget** at the list `L` and the proof `π`, a doom of at most `Bd`
steps at every prefix of the listed history: the listed history, the collision test, the run, and
at most `eventsBound π + 1` prefixes. -/
def checkerBudget (L : List Bytes) (π : Proof) (Bd : ℕ) : ℕ :=
  listedRunPrice prog L π (wordPrice (keysOf prog L) costHeight) + collisionPrice prog L +
    acceptsPrice prog π + 3 * (eventsBound π + 1) + 4 +
    (eventsBound π + 1) * (prefixPrice prog L π (eventsBound π) Bd + 1)

end
end Recursion.Steps

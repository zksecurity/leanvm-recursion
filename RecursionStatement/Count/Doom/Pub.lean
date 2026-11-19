/-
  RecursionStatement.Count.Doom.Pub

  The doom of the stack's root and of leanVM's public-input phase, counted.
-/

module

public import RecursionStatement.Count.Doom.Bus
public import RecursionStatement.Doom.Pub
public import LeanVM.Cost.Bounds.PMLane.ShapeDefs
public import RecursionStatement.Count.Rel.Pub
public import RecursionStatement.Count.Rel.Encode

/-!
# The stack's root and the public input, counted

Each definition counts the function of `RecursionStatement/Doom/Commit.lean` and
`RecursionStatement/Doom/Pub.lean` of the same name.

**The stack's candidates** (`candList`). The list decoder `decodeStacks` is priced at
`decodePrice`, the worst-case price of leanVM's compiled decoder on `pmSolver`
(`decodeStacksPMC_cost_worst`, `(BW + 12·Lw)·2^28 + pmDecoderBudget μ` at an admissible shape,
which `decodeStacksDistinctPM_eq_decodeStacks` shows computes `decodeStacks` there), for a word
read at `64` steps a column (`BW`, the word tabulated) with rows of at most `Lw` words, the
word's longest row. Each decoded stack's agreement with the word is counted (`agreementC`,
`RecursionStatement/Count/Rel/Encode.lean`: per column and lane the word against the stack's
encoding in the novel basis); its listed columns are filtered at a step a column. `M3Holds` asked
of a candidate is counted (`m3HoldsLeanIsaC`, `RecursionStatement/Count/Rel/LeanIsa.lean`), and so
are the
public-input phase's (`RecursionStatement/Count/Rel/Pub.lean`): the program's claims, the public
lines, the Keccak predicate along the point. The point read off the claims (`vecOf` at `τmax`,
at most `30` coordinates, each a lookup in the claim's point) is priced by its own cost.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## The stack's root -/

/-- **The stack decoder's price** at `μ` variables, rows of at most `Lw` words: leanVM's compiled
decoder's worst case, the word read at `64` steps. -/
def decodePrice (μ Lw : ℕ) : ℕ :=
  (64 + 12 * Lw) * 2 ^ 28 + LeanVM.Cost.Bounds.PMLane.pmDecoderBudget μ

/-- **The stack's candidates' price** for rows of at most `Lw` words: the decoder at `2^30`
cells, and the listed agreement of each of at most `2^12` decoded stacks of `2^30` cells on at
most `2^28` columns. -/
def stackCandPrice (Lw : ℕ) : ℕ :=
  decodePrice 30 Lw + 2 ^ 12 * (agreementPrice 24 28 Lw + 2 * 2 ^ 28 + 5) + 2 ^ 12 + 3

/-- **The longest of the first `n` rows of a word.** -/
def rowMax (W : Word) (n : ℕ) : ℕ := ((List.range n).map fun v ↦ (W v).length).foldl max 0

/-- **`listedAgreement`, counted**: the agreement (`agreementC`), its columns filtered. -/
def listedAgreement {μ : ℕ} (R : ℕ) (W : Word) (q : Vector K (2 ^ μ)) : Counted (Finset ℕ) := do
  let A ← agreementC R W q
  priced (A.card + 1) (A.filter fun v ↦ (W v).length = 2 ^ laneBits)

/-- **`candList`, counted**: the decoder at the word's longest row, and each decoded stack's
listed agreement against the threshold. -/
def candList (μ R : ℕ) (W : Word) : Counted (List (Column μ)) := do
  let qs ← priced (decodePrice μ (rowMax W (2 ^ (μ - laneBits + R))))
    (Extraction.decodeStacks μ R W)
  let qs' ← Counted.filter (fun q ↦ do
    let A ← Steps.listedAgreement R W q
    priced (A.card + 2) (decide (Extraction.johnsonThreshold μ R ≤ A.card))) qs
  priced (qs'.length + 1) (qs'.map fun q ↦ ⟨q⟩)

/-- A source of counted candidates for every sizes and rate. -/
abbrev CandSource (prog : LeanIsaProgram) : Type :=
  (s : Sizes) → ℕ → Word → Counted (List (Column (verifierLayout prog s).stackLog))

/-- **`stackCands`, counted**: the layout, then `candList`. -/
def stackCands (prog : LeanIsaProgram) : CandSource prog := fun s ρ W ↦ do
  tick 1
  Steps.candList (verifierLayout prog s).stackLog ρ W

/-- **`firstCandsWith`, counted.** -/
def firstCandsWith {C : Type} (cl : Word → Counted (List C)) (h : List Ev) : Counted (List C) := do
  let w ← Steps.firstWord h
  match w with
  | some W => cl W
  | none => step []

/-- **`commitDoomB`, counted.** -/
def commitDoomB (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) (h : List Ev) : Counted Bool := do
  tick 1
  match sizesOf a.1 with
  | some s => do
    let w ← Steps.firstWord h
    Steps.andThen 1 w.isSome (do
      let qs ← Steps.firstCandsWith (cands s a.2) h
      Counted.all qs fun q ↦ Steps.notC (m3HoldsLeanIsaC prog s input (toI prog s q)))
  | none => step false

/-- **`stackShapeB`, counted**: the commitments of the history. -/
def stackShapeB (μ R : ℕ) (h : List Ev) : Counted Bool :=
  priced (h.length + 3) (Doom.stackShapeB μ R h)

/-- **`commitPostB`, counted.** -/
def commitPostB (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) (h : List Ev) : Counted Bool :=
  Steps.andC (Steps.commitDoomB prog input cands a h) (Steps.stackShapeB a.1.stackLog a.2 h)

/-- **`commitB`, counted.** -/
def commitB (prog : LeanIsaProgram) (input : PublicInput) (cands : CandSource prog)
    (a : Verifier.Layout × ℕ) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CProgram.liftOption (Whir.ladder a.1.stackLog a.2)) Steps.noneB fun config ↦
    match config with
    | [] => Steps.noneB
    | _ :: _ => Steps.oneB (Steps.commitPostB prog input cands a)

/-! ## The public input -/

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))

/-- **`outLanesB`, counted**: the point's low coordinates taken, and per output lane a pass over
the claims, comparing a column and a point of at most `τ_KECCAK` coordinates each. -/
def outLanesB (cl : List Verifier.ColumnClaim) (p : List E) : Counted Bool := do
  let pt ← Counted.take (s.τ 5) p
  Counted.all (List.finRange 25) fun l ↦ Counted.any cl fun c ↦
    priced (s.τ 5 + 3) (decide (c.column = 113 + l.val) && decide (c.point = pt))

/-- **`pubPreB`, counted**: the stack order once, and per candidate the claims, the public lines
and the Keccak predicate (`claimsHoldC`, `pubLinesC`, `auxLeanIsaC`). -/
def pubPreB (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E) (h : List Ev) :
    Counted Bool := do
  let qs ← cs h
  let so ← stackOrderC prog s
  Counted.all qs fun q ↦ Steps.notC (Steps.andC (Steps.andC (claimsHoldC prog s so cl q)
    (pubLinesC prog s so input q)) (auxLeanIsaC prog s so p q))

/-- **`pubPostB`, counted.** -/
def pubPostB (cl pc : List Verifier.ColumnClaim) (p : List E) (h : List Ev) : Counted Bool := do
  let qs ← cs h
  let so ← stackOrderC prog s
  let cl' ← Counted.append cl pc
  Counted.all qs fun q ↦ Steps.notC (Steps.andC (claimsHoldC prog s so cl' q)
    (auxLeanIsaC prog s so p q))

/-- **`pubPhaseB`, counted**, at the claims `pubClaims layout publicInput r`, the value the walk of
the public-input phase returns at its challenge `r` (`Recursion.Steps.publicInputPhaseC_retSplit`).
-/
def pubPhaseB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB CProgram.sampleChallenge
    (Steps.sampleB fun r h ↦ Steps.pubPostB prog s cs cl
      (pubClaims (verifierLayout prog s) (publicInputDigest input) r) p h) fun _ ↦ Steps.noneB

/-- **`pubPartB`, counted.** -/
def pubPartB (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool :=
  Steps.iteB (Steps.outLanesB s cl p)
    (Steps.bindB (CV.publicInputPhaseC (verifierLayout prog s) (publicInputDigest input))
      (Steps.frameB (Steps.stackShapeB (verifierLayout prog s).stackLog ρ)
        (Steps.pubPhaseB prog s cs input cl p))
      fun pc ↦ Steps.iteD (lenTest pc 3) (pc.length ≤ 3) fun h₁ l₁ ↦ do
        let cl' ← Counted.append cl pc
        dK cl' h₁ l₁)

/-- **`pubPointOf`, counted**: a pass over the claims to the first on column `113`. -/
def pubPointOf (cl : List Verifier.ColumnClaim) : Counted (Option (List E)) := do
  let c ← Counted.find? cl fun c ↦ step (decide (c.column = 113))
  step (c.map (·.point))

/-- **`restPubB`, counted.** -/
def restPubB (input : PublicInput) (cl : List Verifier.ColumnClaim)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool) :
    List Ev → List Ev → Counted Bool := fun h₀ l ↦ do
  let pt ← Steps.pubPointOf cl
  match pt with
  | some p₀ => do
    let p ← priced (30 * 31 + s.τ 5 + 60)
      ((vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5))
    Steps.andC (Steps.andC (Steps.andC (Steps.outLanesB s cl p)
        (Steps.pubPreB prog s cs cl input p h₀))
      (Steps.stackShapeB (verifierLayout prog s).stackLog ρ h₀))
      (Steps.pubPartB prog s ρ cs input cl p dK h₀ l)
  | none => step false

end
end Recursion.Steps

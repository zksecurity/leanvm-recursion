/-
  RecursionStatement.Split

  The split-permutation experiment: two independent uniform permutations `U`, `V` of the Keccak
  state, the transcript's permutation and Keccak-256 built from `V ∘ U`, and a bound on group
  escapes for tests that read both halves.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.Errors

/-!
# Group escapes with two ideal halves

Keccak-f[1600] is the composition of two twelve-round halves. This file models the two halves as
independent uniform permutations `U` and `V` of the state (`Tables`), queried forward and inverse
(`HalfQuery`). The transcript's permutation is `V ∘ U` (`Tables.perm`), and so is every block of
Keccak-256. The adversary (`SplitAdversary`) flips coins and makes half queries, each recorded with
its answer (`loggedSplit`), and outputs a public input and a proof (`splitExperiment`).

**The listing.** Whole edges of `V ∘ U` are read off the adversary's half queries
(`projectLog`): an edge `x ↦ V (U x)` is emitted once, when both halves are first known, forward if
`U x` was first learned by a forward query and `V (U x)` by a forward query after it, inverse
otherwise. The listed inputs (`splitListed`) are the Keccak-256 evaluations leanVM's extractor reads
off that whole-edge transcript (`keccakEvaluationsOfTranscript`), and the listed history is
`listedHistory` on them.

**The tests.** A group test (`GroupTest`) for a verifier program is a doom predicate on histories
that may read both tables. At a boundary `h` it reads them through one batch `keys h` of at most `w`
half queries, fixed by the history: along the group from `h`, doom depends on the tables only
through the answers at `keys h` (`reads`). Its groups are sparse at every pair of tables: from a
doomed reachable boundary, the escape probability over uniform challenges (`esc`), discounted by
the proof of work before it, is at most `δ` (`sparse`).

**The event and the bound.** `SplitEscape`: the verifier over `V ∘ U` accepts the proof, and a group
of the listed history leaves the test's doom. `SplitGroupEscape`: for a program fixed before the
tables, a test family over the public inputs, and an adversary of at most `Q` half queries, its
probability is at most

  `t δ + eOrd n + t · eCouple g M`,

capped at one, with `t = Q + v` trials, `n = Q + 2k + 2v` half queries of the adversary and the
referee, `g = v + 1` states per group and `M = n + w + 2g + 2` entries per private trial, where
`v = verifierQueries` and `k = ivBlocks prog` is the number of blocks of the program's IV input.
`eOrd n` is the probability that the half queries meet in the middle, that a capacity repeats, or
that a digest is predicted; `eCouple g M` the cost of comparing one group on the tables with
independent uniform states.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The two halves -/

/-- One of the two halves: `U`, applied first, or `V`. -/
inductive Half where
  | u
  | v
  deriving DecidableEq

/-- A query to one half, forward or inverse. -/
inductive HalfQuery where
  /-- The forward query at `x`. -/
  | fwd (i : Half) (x : KeccakState)
  /-- The inverse query at `y`. -/
  | inv (i : Half) (y : KeccakState)
  deriving DecidableEq

/-- The oracles of the split model: coins, and the four half interfaces. -/
abbrev SplitOracles := unifSpec + (HalfQuery →ₒ KeccakState)

/-- A pair of tables: the halves `U` and `V`. -/
abbrev Tables : Type := Equiv.Perm KeccakState × Equiv.Perm KeccakState

/-- The answer of the tables at a half query. -/
def Tables.ans (T : Tables) : HalfQuery → KeccakState
  | .fwd .u x => T.1 x
  | .fwd .v x => T.2 x
  | .inv .u y => T.1.symm y
  | .inv .v y => T.2.symm y

/-- The transcript's permutation, `V ∘ U`. -/
def Tables.perm (T : Tables) : KeccakState → KeccakState := fun s ↦ T.2 (T.1 s)

/-- Half queries with their answers, in order. -/
abbrev SplitLog : Type := List (HalfQuery × KeccakState)

/-- The tables' answers, each half query recorded with its answer. -/
def loggedSplit (T : Tables) : QueryImpl SplitOracles (StateT SplitLog ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun ℓ ↦ pure (T.ans q, ℓ ++ [(q, T.ans q)])

/-- The cost that counts half queries: one each, a coin nothing. -/
def halfCost : SplitOracles.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- An adversary: coins and half queries, then a public input and a proof. -/
abbrev SplitAdversary : Type := OracleComp SplitOracles (PublicInput × Proof)

/-- Two independent uniform permutations of the state. -/
noncomputable def uniformTables : ProbComp Tables :=
  letI := SampleableType.ofFintype (Equiv.Perm KeccakState)
  do
    let U ← $ᵗ Equiv.Perm KeccakState
    let V ← $ᵗ Equiv.Perm KeccakState
    pure (U, V)

/-- **The split experiment**: draw the tables, run the adversary against them recording its half
queries. The tables, the adversary's output and its log. -/
noncomputable def splitExperiment (A : SplitAdversary) :
    ProbComp (Tables × (PublicInput × Proof) × SplitLog) := do
  let T ← uniformTables
  let (z, ℓ) ← (simulateQ (loggedSplit T) A).run []
  pure (T, z, ℓ)

/-! ## The listing -/

/-- The projection's state: the `U` edges `(x, U x, first learned forward)` and the `V` edges
`(m, V m, first learned forward)` known so far, newest first, and the whole edges emitted, oldest
first. -/
structure ProjState where
  /-- The known `U` edges. -/
  us : List (KeccakState × KeccakState × Bool)
  /-- The known `V` edges. -/
  vs : List (KeccakState × KeccakState × Bool)
  /-- The whole edges emitted. -/
  out : PermutationTranscript

/-- The projection before any query. -/
def ProjState.init : ProjState := ⟨[], [], []⟩

/-- A `U` edge `x ↦ m`, learned forward or not. If it is new and `V m` is known, the whole edge
completes now, and is inverse: its `V` half came first. -/
def ProjState.addU (σ : ProjState) (x m : KeccakState) (fw : Bool) : ProjState :=
  if σ.us.any (fun e ↦ e.1 = x ∨ e.2.1 = m) then σ else
  match σ.vs.find? (·.1 = m) with
  | some (_, y, _) => ⟨(x, m, fw) :: σ.us, σ.vs, σ.out ++ [(.inverse y, x)]⟩
  | none => ⟨(x, m, fw) :: σ.us, σ.vs, σ.out⟩

/-- A `V` edge `m ↦ y`, learned forward or not. If it is new and `U x = m` is known, the whole edge
`x ↦ y` completes now, forward if both halves were first learned forward. -/
def ProjState.addV (σ : ProjState) (m y : KeccakState) (fw : Bool) : ProjState :=
  if σ.vs.any (fun e ↦ e.1 = m ∨ e.2.1 = y) then σ else
  match σ.us.find? (·.2.1 = m) with
  | some (x, _, fu) =>
    ⟨σ.us, (m, y, fw) :: σ.vs, σ.out ++ [if fu && fw then (.forward x, y) else (.inverse y, x)]⟩
  | none => ⟨σ.us, (m, y, fw) :: σ.vs, σ.out⟩

/-- The projection after one half query and its answer. -/
def ProjState.step (σ : ProjState) : HalfQuery × KeccakState → ProjState
  | (.fwd .u x, m) => σ.addU x m true
  | (.inv .u m, x) => σ.addU x m false
  | (.fwd .v m, y) => σ.addV m y true
  | (.inv .v y, m) => σ.addV m y false

/-- **The whole-edge transcript of a split log**: each edge `x ↦ V (U x)` once, when both halves
are first known; forward iff `U x` was first learned forward and `V (U x)` forward after it. -/
def projectLog (ℓ : SplitLog) : PermutationTranscript :=
  (ℓ.foldl ProjState.step ProjState.init).out

/-- **The listed inputs**: the Keccak-256 evaluations leanVM's extractor reads off the whole-edge
transcript. -/
def splitListed (ℓ : SplitLog) : List Bytes :=
  (keccakEvaluationsOfTranscript (projectLog ℓ)).map (·.1)

/-! ## Group tests -/

/-- **A group test** for the verifier program `P`, reading at most `w` table entries per group and
escaping with probability at most `δ`: a doom predicate on histories at the tables, which along the
group from a reachable boundary `h` reads the tables only at the batch `keys h`, and whose groups
from a doomed reachable boundary leave doom, at every pair of tables, with probability at most `δ`
after the discount of the proof of work before them. -/
structure GroupTest (P : VerifierProgram Bool) (w : ℕ) (δ : ℝ≥0∞) where
  /-- Doom at the tables. -/
  D : Tables → List Ev → Prop
  /-- The half queries the group from a boundary reads. -/
  keys : List Ev → Finset HalfQuery
  /-- At most `w` of them. -/
  card_keys : ∀ h, P.Reachable h → Boundary h → (keys h).card ≤ w
  /-- Along the group from a reachable boundary `h`, doom reads the tables only at `keys h`. -/
  reads : ∀ h, P.Reachable h → Boundary h → ∀ T T' : Tables, (∀ q ∈ keys h, T.ans q = T'.ans q) →
    ∀ h', h <+: h' → NoBnd h h' → (D T h' ↔ D T' h')
  /-- From a doomed reachable boundary, the group escapes with probability at most `δ`, after the
  proof of work's discount, at every pair of tables. -/
  sparse : ∀ (T : Tables) {h : List Ev} {p : VerifierProgram Bool}, P.Reachable h → Boundary h →
    P.after h = some p → D T h → (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (D T) h p ≤ δ

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **A group leaves the doom `D`** on the listed history, from the boundary `h` to its end
`h_e`. -/
def LeavesDoomWith (D : List Ev → Prop) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) (h h_e : List Ev) :
    Prop :=
  h_e <+: listedHistory (seededLeanVm prog input) hash perm L π ∧ Boundary h ∧
    GroupEnd (programOf prog input) h h_e ∧ D h ∧ ¬ D h_e

/-- Keccak-256 over the transcript's permutation, every input answered. -/
def splitHash (T : Tables) : Bytes → Option Digest :=
  fun x ↦ some (Id.run (keccak256With (fun s ↦ pure (T.perm s)) x))

/-- The transcript's permutation, every state answered. -/
def splitPerm (T : Tables) : KeccakState → Option KeccakState := fun s ↦ some (T.perm s)

/-- **A split escape**: the verifier over `V ∘ U` accepts the proof, and a group of the listed
history of the adversary's log leaves the test's doom at the tables. -/
def SplitEscape {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest (programOf prog input) w δ) (T : Tables)
    (ℓ : SplitLog) (π : Proof) : Prop :=
  Accepted (seededLeanVm prog input) (splitHash T) (splitPerm T) π ∧ ∃ h h_e,
    LeavesDoomWith prog input (G.D T) (splitHash T) (splitPerm T) (splitListed ℓ) π h h_e

/-! ## The bound -/

/-- The blocks of a program's IV input. -/
def ivBlocks : ℕ := (ivInput prog).length / 136 + 1

/-- The probability that the half queries meet in the middle, repeat a capacity or predict a
digest, for `n` half queries. -/
noncomputable def eOrd (n : ℕ) : ℝ≥0∞ :=
  2 * n ^ 2 / (2 ^ 1600 - n) +
    2 ^ 1600 / (2 ^ 1600 - n) * ((3 * n ^ 2 + 2 * n) / 2 ^ 512 + (8 * n ^ 2 + n) / 2 ^ 256)

/-- The cost of comparing a group of at most `g` states on tables of at most `M` entries with
independent uniform states. -/
noncomputable def eCouple (g M : ℕ) : ℝ≥0∞ := g * (2 * M / (2 ^ 1600 - M) + M / 2 ^ 576)

/-- **The split-permutation bound on group escapes.** For a program, a test family over the
public inputs reading at most `w` entries and escaping with probability at most `δ`, and an
adversary of at most `Q` half queries, a split escape has probability at most
`min 1 (t δ + eOrd n + t eCouple g M)`. -/
def SplitGroupEscape : Prop :=
  ∀ (prog : LeanIsaProgram) (w : ℕ) (δ : ℝ≥0∞) (A : SplitAdversary) (Q : ℕ),
    Common.QueryCostAtMost A halfCost Q →
    ∀ G : (input : PublicInput) → GroupTest (programOf prog input) w δ,
    Pr{let r ← splitExperiment A}[SplitEscape prog r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      min 1 ((Q + verifierQueries : ℕ) * δ +
        eOrd (Q + 2 * ivBlocks prog + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 2 * ivBlocks prog + 2 * verifierQueries + w + 2 * (verifierQueries + 1) + 2))

/-- **The split-permutation bound for leanVM's doom**: in the split experiment, an accepted
proof whose listed history has a group leaving leanVM's doom. -/
def CertSplitGroupEscape : Prop :=
  ∀ (prog : LeanIsaProgram) (A : SplitAdversary) (Q : ℕ), Common.QueryCostAtMost A halfCost Q →
    Pr{let r ← splitExperiment A}[
        Accepted (seededLeanVm prog r.2.1.1) (splitHash r.1) (splitPerm r.1) r.2.1.2 ∧
        ∃ h h_e, LeavesDoom (seededLeanVm prog r.2.1.1) (splitHash r.1) (splitPerm r.1)
          (splitListed r.2.2) r.2.1.2 h h_e] ≤
      min 1 ((Q + verifierQueries : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        eOrd (Q + 2 * ivBlocks prog + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 2 * ivBlocks prog + 2 * verifierQueries + 2 * (verifierQueries + 1) + 2))

/-- **The witness escape in the split experiment**, at the split hash and permutation with the
listing read off the half queries: the same bound. -/
def WitnessEscapeSplit : Prop :=
  ∀ (prog : LeanIsaProgram) (A : SplitAdversary) (Q : ℕ), Common.QueryCostAtMost A halfCost Q →
    Pr{let r ← splitExperiment A}[WitnessEscape (seededLeanVm prog r.2.1.1) (splitHash r.1)
        (splitPerm r.1) (splitListed r.2.2) r.2.1.2] ≤
      min 1 ((Q + verifierQueries : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        eOrd (Q + 2 * ivBlocks prog + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 2 * ivBlocks prog + 2 * verifierQueries + 2 * (verifierQueries + 1) + 2))

end
end Recursion.Split

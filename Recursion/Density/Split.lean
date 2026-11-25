/-
  Recursion.Density.Split

  Where a run of a seeded verifier sits for a doom computed from a source of candidates and a
  tail, and what a computed doom of the verifier is.
-/

module

public import Recursion.Density.Nest
public import Recursion.Seg.GroupSpec

/-!
# Where a history sits

A doom computed by `dm` from a source of candidates `cands` of the stack's word and a doom `tail`
after the stacked opening's batching challenge places every history of a run in one of two parts:

* **`FrontAtD`**: at the history and at every history alike up to the committed words (`SameH`), the
  doom with any source and tail is `false`; or the history has a first word and the doom is a
  conjunction `b && (cands s ρ W).all f` over the candidates of the first word `W` at one sizes
  and rate, admissible on a run.
* **`TailAtD`**: the history has passed the stacked opening's batching challenge `ρ'` at event `k`,
  after the stack's root, and the opening's first event (a read) is event `k`. On every history
  whose first `k` events are alike, the doom is such a conjunction and the tail on the rest
  (where the program follows the history), the program is the opening's after its own events, and
  a run is a run of the opening.

**`ComputedDoom V dm`**: `dm` is a computed doom of the seeded verifier `V`, the form in which the
density of its bad challenges reads it (`Recursion.Density`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa Recursion.Doom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The front of a run of the program `P`** for the doom computed by `dm` from a source of
candidates and a tail: at `h` and at every history alike up to the words, the doom with any source
and any tail is `false`, or `h` has a first word and the doom is a conjunction over the candidates
of the first word at one sizes and rate. -/
def FrontAtD (prog : LeanIsaProgram) (P : VerifierProgram Bool)
    (dm : CandSource prog → DoomTail prog → List Ev → Bool) (h : List Ev) : Prop :=
  (∀ (cands : CandSource prog) (tail : DoomTail prog) h', SameH h h' → dm cands tail h' = false) ∨
  ∃ (s : Sizes) (ρ : ℕ) (b : Bool) (f : Column (verifierLayout prog s).stackLog → Bool),
    (firstWord h).isSome ∧
    (P.Reachable h → Whir.Admissible (verifierLayout prog s).stackLog ρ) ∧
    ∀ (cands : CandSource prog) (tail : DoomTail prog) h' W, SameH h h' → firstWord h' = some W →
      dm cands tail h' = (b && (cands s ρ W).all f)

/-- **The opening of a run of the program `P`** for the doom computed by `dm`: `h` has passed the
stacked opening's batching challenge `ρ'` after the stack's root, the event `k` is the opening's
first (a read), and on every history whose first `k` events are alike up to the words the doom is
a conjunction over the candidates and the tail where the program follows the history, the program
is the opening's after its own events, and a reachable one is a run of the opening. -/
def TailAtD (prog : LeanIsaProgram) (P : VerifierProgram Bool)
    (dm : CandSource prog → DoomTail prog → List Ev → Bool) (h : List Ev) : Prop :=
  ∃ (s : Sizes) (ρ : ℕ) (cl : List ColumnClaim) (y : E × (List E → E)) (ρ' : E) (k : ℕ) (b : Bool)
    (f : Column (verifierLayout prog s).stackLog → Bool),
    k < h.length ∧ (firstWord (h.take k)).isSome ∧ (∃ x, h[k]? = some (Ev.read x)) ∧
    (P.Reachable h → Whir.Admissible (verifierLayout prog s).stackLog ρ ∧
      ∀ c ∈ stackClaims prog s cl y,
        Whir.Sound.IsMultiaffine (verifierLayout prog s).stackLog c.1) ∧
    ∀ h', SameH (h.take k) (h'.take k) → k < h'.length →
      (P.after h' ≠ none →
        ∀ (cands : CandSource prog) (tail : DoomTail prog) W, firstWord h' = some W →
          dm cands tail h' =
            ((b && (cands s ρ W).all f) && tail s ρ cl y ρ' (h'.take k) (h'.drop k))) ∧
      P.after h' =
        ((verifyWhirT (verifierLayout prog s).stackLog ρ (batchedT (stackClaims prog s cl y) ρ')
          (batchedW (stackClaims prog s cl y) ρ')).after (h'.drop k)).map
            (·.bind fun _ ↦ .ret true) ∧
      (P.Reachable h' →
        (verifyWhirT (verifierLayout prog s).stackLog ρ (batchedT (stackClaims prog s cl y) ρ')
          (batchedW (stackClaims prog s cl y) ρ')).Reach (h'.take k) (h'.drop k) ∧
        ShapedHist (h'.take k))

/-! ## The doom after the verifier's run -/

theorem isSome_firstWord_iff {h : List Ev} : (firstWord h).isSome ↔ commits h ≠ [] := by
  unfold firstWord
  cases commits h <;> simp

theorem isSome_firstWord_append_left (h₁ : List Ev) {h₂ : List Ev}
    (h : (firstWord h₂).isSome) : (firstWord (h₁ ++ h₂)).isSome := by
  rw [isSome_firstWord_iff, commits_append_hist] at *
  simp [h]

/-- **The head of the WHIR opening is a read** at an admissible shape. -/
theorem verifyWhirT_read {μ R : ℕ} (hw : Whir.Admissible μ R) (t : E) (w : List E → E) :
    ∃ k, verifyWhirT μ R t w = VerifierProgram.read k := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hw
  unfold verifyWhirT
  rw [hc]
  exact ⟨_, rfl⟩

/-! ## The computed doom of a seeded verifier -/

/-- **`dm` is a computed doom of the seeded verifier `V`**, as the density of its bad challenges
reads it: `dm` computes a doom from a source of candidates and a tail; at the decoder's candidates
(`stackCands`) and the WHIR opening as the tail it is the verifier's doom on reachable histories;
the doom does not hold at the empty history; the proofs of work of a reachable history have at
most `64` bits; at every source given by a list of at most `listMax`
stacks per sizes and rate, and the tail `true`, `dm` decides a specification of the program whose
groups escape with at most `2^-128`, a group specification (`GroupSpec`); and every reachable history is in the front or in the opening
for `dm`. -/
structure ComputedDoom (V : SeededVerifier)
    (dm : CandSource V.prog → DoomTail V.prog → List Ev → Bool) : Prop where
  /-- At the decoder's candidates and the WHIR opening, the verifier's doom. -/
  dm_iff : ∀ h, V.program.Reachable h →
    (dm (stackCands V.prog) (whirTail V.prog) h = true ↔ V.doom h)
  /-- No doom at the empty history. -/
  doom_nil : ¬ V.doom []
  /-- A reachable history's proofs of work have at most `64` bits. -/
  grind_le : ∀ h, V.program.Reachable h → grindBits h ≤ 64
  /-- At a constant source and the tail `true`, the computed doom decides a group
  specification. -/
  front : ∀ (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout V.prog s).stackLog)),
    (∀ s ρ, Whir.Admissible (verifierLayout V.prog s).stackLog ρ →
      {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout V.prog s).stackLog ρ).listMax) →
    ∃ S : GroupSpec V.program (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0,
      Decides (· = []) (fun _ l ↦ dm (fun s ρ _ ↦ Cl s ρ) (fun _ _ _ _ _ _ _ ↦ true) l) V.program
        S.D
  /-- Every reachable history is in the front or in the opening. -/
  split : ∀ h, V.program.Reachable h →
    FrontAtD V.prog V.program dm h ∨ TailAtD V.prog V.program dm h

end
end Recursion.Density

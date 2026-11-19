/-
  RecursionStatement.BadChallenges

  The challenges at which a reading of a transcript with fewer listed columns leaves doom: a set
  that the transcript read on a collision-free list fixes, which contains every escape at a group
  without openings read on a smaller list; and the bound on its share of the group's challenges.
-/

module

public import RecursionStatement.Events

/-!
# Bad challenges, fixed by the transcript before them

An escape (`LeavesDoom`) is read on the adversary's list `L`: doom reads each committed word on the
columns the list explains. The witness game needs the escape's challenges to lie in a set that the
transcript before them fixes, relative to every collision-free list containing the adversary's. This file defines that set and states its two
properties.

**Readings with fewer listed columns.** A history `h₀` *reads fewer columns* than `h`
(`ReadsFewer h₀ h`) when the two have the same events, except that each committed word of `h₀`
leaves empty some columns of the word of `h`, and holds `h`'s leaf at every other column.

**The bad challenges on `h`** (`BadChallenges h h_e`): the challenges from the boundary `h` to the
group's end `h_e` open no column, and a reachable history that reads fewer columns than `h` is
doomed and is not doomed after the same challenges. The set is a function of `h`: the roots, the
statements absorbed before the group, and the words as `h` lists them. Doom is leanVM's
(`leanVmCert`); it reads the candidates of the committed words on their listed columns, so a
reading with fewer columns is doomed for a subset of the candidates of `h`.

**The share of bad challenges** at a boundary `h` (`badShare h p`): the probability, over the
group's challenges drawn uniformly as the program asks for them, that they are bad on `h`.

**The statements.**

* `EscapeInBadChallenges`: for lists `L ⊆ L'` with no collision among the inputs of `L'` (the IV
  input included), a group of the history read on `L` that leaves doom and opens no column is, read
  on `L'`, a group of the history at a reachable boundary, with the same challenges, among the bad
  challenges on that boundary. The set does not refer to `L`.
* `BadChallengesDensity`: at every reachable boundary, the share of bad challenges, discounted by
  the proof of work before the group, is at most `2^-128`, leanVM's bound for a doomed boundary
  (`leanVmCert_bound`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-! ## Readings with fewer listed columns -/

/-- **`W` lists fewer columns than `W'`**: every column of `W` is empty or holds `W'`'s leaf. -/
def ListsFewer (W W' : Word) : Prop := ∀ p, W p = [] ∨ W p = W' p

/-- **The event `e` lists fewer columns than `e'`**: the same event, or commitments of one shape
whose word of `e` lists fewer columns than that of `e'`. -/
def EvListsFewer (e e' : Ev) : Prop :=
  e = e' ∨ ∃ ht w W W', e = Ev.commit ht w W ∧ e' = Ev.commit ht w W' ∧ ListsFewer W W'

/-- **`h₀` reads fewer columns than `h`**: event by event, `h₀` lists fewer columns. -/
def ReadsFewer (h₀ h : List Ev) : Prop := List.Forall₂ EvListsFewer h₀ h

/-! ## Bad challenges -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The challenges from `h` to `h_e` are bad on `h`**: they open no column, and a reachable
history that reads fewer columns than `h` is doomed and is not doomed after the same challenges. -/
def BadChallenges (h h_e : List Ev) : Prop :=
  h <+: h_e ∧ ¬ OpensColumns h h_e ∧
    ∃ h₀, ReadsFewer h₀ h ∧ (programOf prog input).Reachable h₀ ∧
      (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h₀ ∧
      ¬ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D (h₀ ++ h_e.drop h.length)

/-- **The share of bad challenges** of the group from the boundary `h`, at the program `p`: the
probability over the group's uniform challenges that they are bad on `h`. -/
noncomputable def badShare (h : List Ev) (p : VerifierProgram Bool) : ℝ≥0∞ :=
  esc (fun h_e ↦ ¬ BadChallenges prog input h h_e) h p

/-! ## The statements -/

/-- **An escape on a smaller list is a bad challenge of the larger one**: for lists `L ⊆ L'` with
no collision among the inputs of `L'`, a group of the history read on `L` that leaves doom and
opens no column is, read on `L'`, a group from a boundary `h'` of a reachable history, with the
same events up to the words, among the bad challenges on `h'`. -/
def EscapeInBadChallenges : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L L' : List Bytes)
    (π : Proof) (h h_e : List Ev), L ⊆ L' → ¬ Collision prog hash L' →
    LeavesDoom prog input hash perm L π h h_e → ¬ OpensColumns h h_e →
    ∃ h' h'_e, h'_e <+: listedHistory prog input hash perm L' π ∧ ReadsFewer h_e h'_e ∧
      h'.length = h.length ∧ h' <+: h'_e ∧ Boundary h' ∧
      GroupEnd (programOf prog input) h' h'_e ∧ (programOf prog input).Reachable h'_e ∧
      BadChallenges prog input h' h'_e

/-- **The bad challenges are rare**: at every reachable boundary `h`, the share of bad challenges
of the group, discounted by the proof of work before it, is at most `2^-128`. -/
def BadChallengesDensity : Prop :=
  ∀ (h : List Ev) (p : VerifierProgram Bool), (programOf prog input).Reachable h → Boundary h →
    (programOf prog input).after h = some p →
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare prog input h p ≤ (2 : ℝ≥0∞)⁻¹ ^ 128

end
end Recursion

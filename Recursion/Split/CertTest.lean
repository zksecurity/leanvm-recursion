/-
  Recursion.Split.CertTest

  leanVM's doom as a group test that reads no table, and the split-permutation bound for it.
-/

import Recursion.Split.Theorem

/-!
# leanVM's doom as a test

`certTest` is the group test of a statement whose doom is leanVM's certificate's
(`leanVmCert`), the same at every pair of tables. It reads no half query (`w = 0`), and its
sparsity is leanVM's: a doomed boundary's group escapes with probability at most the
certificate's bound (`esc_le_eps`), which the proof of work discounts to `2^-128`
(`leanVmCert_bound`). With it, `SplitGroupEscape` bounds an accepted proof whose listed history
has a group leaving leanVM's doom, in the split experiment (`certSplitGroupEscape`), and so the
witness escape at the split hash and permutation with the listing read off the half queries
(`witnessEscape_split`). This file is not a `module`: it imports `Recursion.Split.Theorem`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **leanVM's doom as a group test**: the certificate's doom at every pair of tables, reading
no half query. -/
noncomputable def certTest (prog : LeanIsaProgram) (input : PublicInput) :
    GroupTest (programOf prog input) 0 ((2 : ℝ≥0∞)⁻¹ ^ 128) where
  D _ := (leanVmCert prog input).D
  keys _ := ∅
  card_keys _ _ _ := le_rfl
  reads _ _ _ _ _ _ _ _ _ := Iff.rfl
  sparse _ h _ hr hb ha hD := by
    refine le_trans ?_ (leanVmCert_bound prog input h)
    gcongr
    exact esc_le_eps (leanVmCert prog input) hr hb ha hD

/-- **The split-permutation bound for leanVM's doom**: in the split experiment, an accepted
proof whose listed history has a group leaving leanVM's doom. -/
theorem certSplitGroupEscape (prog : LeanIsaProgram) (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q) :
    Pr{let r ← splitExperiment A}[Accepted (seededLeanVm prog r.2.1.1) (splitHash r.1) (splitPerm r.1) r.2.1.2 ∧
        ∃ h h_e, LeavesDoom (seededLeanVm prog r.2.1.1) (splitHash r.1) (splitPerm r.1) (splitListed r.2.2)
          r.2.1.2 h h_e] ≤
      min 1 ((Q + verifierQueries : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        eOrd (Q + 2 * ivBlocks prog + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 2 * ivBlocks prog + 2 * verifierQueries + 2 * (verifierQueries + 1) + 2)) :=
  splitGroupEscape prog 0 _ A Q hA (certTest prog)

/-- **The witness escape in the split experiment**, at the split hash and permutation with the
listing read off the half queries: the same bound. -/
theorem witnessEscape_split (prog : LeanIsaProgram) (A : SplitAdversary) (Q : ℕ)
    (hA : Common.QueryCostAtMost A halfCost Q) :
    Pr{let r ← splitExperiment A}[WitnessEscape (seededLeanVm prog r.2.1.1) (splitHash r.1) (splitPerm r.1)
        (splitListed r.2.2) r.2.1.2] ≤
      min 1 ((Q + verifierQueries : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        eOrd (Q + 2 * ivBlocks prog + 2 * verifierQueries) +
        (Q + verifierQueries : ℕ) * eCouple (verifierQueries + 1)
          (Q + 2 * ivBlocks prog + 2 * verifierQueries + 2 * (verifierQueries + 1) + 2)) :=
  (prEvent_mono _ _ _ fun _ ⟨hacc, h, h_e, hl, _⟩ ↦ ⟨hacc, h, h_e, hl⟩).trans
    (certSplitGroupEscape prog A Q hA)

end Recursion.Split

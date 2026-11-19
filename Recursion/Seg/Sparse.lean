/-
  Recursion.Seg.Sparse

  The groups of leanVM's doom at two segment functions are sparse, and the doom at the two halves
  of the split experiment is a group test.
-/

module

public import Recursion.Seg.Decide
public import Recursion.Seg.Test
public import Recursion.Density.Front

/-!
# The groups of the doom at two segment functions

`doomAt_esc_le`: from a reachable history, the escape probability of the group of the doom at
segment functions `σ` (`doomAt σ`) is at most the potential of leanVM's verifier at `σ` as a
group specification (`Seg.leanVmSpec σ`), whose doom it decides (`doomAt_iff`): the potential is
built from leanVM's phase specifications at leanVM's phase errors. `doomAt_sparse`: at a doomed
reachable boundary that potential, discounted by the proof of work before the group, is at most
`2^-128` (`GroupSpec.bound`). This holds at every `σ`, bijective or not.

`splitDoomSparse`: the bound at the halves of a pair of tables (`SplitDoomSparse`), and
`leanVmSplitTest`: leanVM's doom at the two halves as a group test of the split experiment,
reading at most `2^37` half queries per group.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound Recursion.Split
open scoped ENNReal

@[expose] public section

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)

/-- **The escape of a group of the doom at `σ` is at most the potential** of `leanVmSpec σ`. -/
theorem doomAt_esc_le {h : List Ev} {p : VerifierProgram Bool}
    (hr : (programOf prog input).Reachable h) (ha : (programOf prog input).after h = some p) :
    esc (fun h ↦ doomAt σ prog input h = true) h p ≤ (leanVmSpec σ prog input).V [] h := by
  have hle := Density.esc_le_esc (P := programOf prog input) (h := h)
    (D := fun h ↦ doomAt σ prog input h = true) (D' := (leanVmSpec σ prog input).D [])
    (fun l hl _ hD ↦ (doomAt_iff σ hl).2 hD) p [] (by simpa using hr) (by simpa using ha)
    (fun _ he ↦ by simp at he)
  simp only [List.append_nil] at hle
  exact hle.trans (GroupSpec.esc_le_V _ p hr ha)

/-- **The groups of leanVM's doom at two segment functions are sparse.** -/
theorem doomAt_sparse : SegmentDoomSparse := by
  intro σ prog input h p hr hb ha hD
  have hne : h ≠ [] := by
    rintro rfl
    exact absurd hD (by rw [doomAt, Doom.leanVmWith, doomFrom_nil]; exact Bool.false_ne_true)
  rw [min_eq_left (grindBits_le_of_reachable _ _ hr)]
  calc (2⁻¹ : ℝ≥0∞) ^ grindBits h * esc (fun h ↦ doomAt σ prog input h = true) h p
      ≤ (2⁻¹ : ℝ≥0∞) ^ grindBits h * (leanVmSpec σ prog input).V [] h := by
        gcongr
        exact doomAt_esc_le σ prog input hr ha
    _ ≤ 2⁻¹ ^ 128 :=
        (leanVmSpec σ prog input).bound (VerifierProgram.reach_nil_iff.2 hr) hne
          ((endsMove_iff_boundary hne).2 hb) ((doomAt_iff σ hr).1 hD)

/-- **The groups of leanVM's doom at the two halves are sparse.** -/
theorem splitDoomSparse : SplitDoomSparse prog input :=
  fun T _ _ hr hb ha hD ↦ doomAt_sparse (tableSegments T) prog input hr hb ha hD

/-- **leanVM's doom at the two halves as a group test** of the split experiment: at most `2^37`
half queries per group, escapes at most `2^-128`. -/
def leanVmSplitTest :
    ∀ input, GroupTest (programOf prog input) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) :=
  fun input ↦ splitTest prog input (splitDoomSparse prog input)

end
end Recursion.Seg

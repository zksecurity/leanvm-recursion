/-
  Recursion.Extractor.Shape

  The shape of an accepted run: the extractor's walk of the WHIR opening succeeds along every run
  of the verifier that accepts.
-/

module

public import Recursion.Extractor.LevelDoom

/-!
# The shape of an accepted run

Along a history at which the verifier's program accepts, `openingFront` returns, and the WHIR
opening at the batched claim runs to its end (`verifyExecutionClaims_eq_front`). The opening is a
round polynomial and the levels; a level with a next commitment is its fold rounds, `midStep`
and the next level (`midTail_eq`), and the last level is its fold rounds, `finStep` and the rest
(`finTail_eq`). So the walk of the levels (`walkOpening`) finds every level's values
(`walkOpening_of_after`), and the values of the run's opening (`openingRun`) exist, with one
entry for every level with a next commitment (`openingRun_of_accepts`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-- **The walk of the levels succeeds along a run of the levels to their end.** -/
theorem walkOpening_of_after (μ ℓ₀ : ℕ) (w : List E → E) :
    ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT) (l : List Ev),
      (whirLevelsT μ ℓ₀ w i levels s).after l = some (.ret ()) →
      ∃ ms f, walkOpening μ i levels s l = some (ms, f) ∧ ms.length + 1 = levels.length
  | [], _, _, l, h => by
    rcases l with _ | ⟨e, _⟩
    · simp [whirLevelsT, after] at h
    · cases e <;> simp [whirLevelsT, after] at h
  | [level], i, s, l, h => by
    rw [whirLevels_fin] at h
    obtain ⟨r, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret _ _ _ h
    rw [finTail_eq] at h2
    obtain ⟨f, l₂, n₂, rfl, h3, -⟩ := after_bind_eq_ret _ _ _ h2
    refine ⟨[], (r, f), ?_, rfl⟩
    simp only [walkOpening, retSplit_of_after _ _ _ h1, retSplit_of_after _ _ _ h3]
  | level :: next :: rest, i, s, l, h => by
    rw [whirLevels_mid] at h
    obtain ⟨r, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret _ _ _ h
    rw [midTail_eq] at h2
    obtain ⟨m, l₂, n₂, rfl, h3, h4⟩ := after_bind_eq_ret _ _ _ h2
    obtain ⟨ms, f, hw, hl⟩ := walkOpening_of_after μ ℓ₀ w (next :: rest) (i + 1) _ n₂ h4
    refine ⟨(r, m) :: ms, f, ?_, by simpa using hl⟩
    simp only [walkOpening, retSplit_of_after _ _ _ h1, retSplit_of_after _ _ _ h3, hw,
      Option.map_some]

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The values of the opening exist along every run that accepts**, with one level with a next
commitment fewer than the announced shape's levels. -/
theorem openingRun_of_accepts {h : List Ev}
    (hacc : (programOf prog input).after h = some (.ret true)) :
    ∃ o, openingRun (seededLeanVm prog input) h = some o ∧ o.mids.length + 1 = o.levels.length ∧
      Whir.ladder o.layout.stackLog o.rate = some o.levels := by
  rw [programOf, leanVmProgram_eq] at hacc
  obtain ⟨_, l, n, rfl, hv, hn⟩ := after_bind_eq_ret _ _ _ hacc
  obtain ⟨rfl, -⟩ := ret_after_ret hn
  rw [verifyExecutionClaims_eq_front] at hv
  obtain ⟨⟨⟨layout, R⟩, claims, ρ⟩, l₁, l₂, rfl, hf, hw⟩ := after_bind_eq_ret _ _ _ hv
  simp only [verifyWhirT, bind_eq] at hw
  obtain ⟨levels, hlad⟩ : ∃ levels, Whir.ladder layout.stackLog R = some levels := by
    rcases hl : Whir.ladder layout.stackLog R with _ | levels
    · rw [hl] at hw
      rcases l₂ with _ | ⟨e, _⟩
      · simp [Verifier.liftOption, after] at hw
      · cases e <;> simp [Verifier.liftOption, after] at hw
    · exact ⟨levels, rfl⟩
  rw [hlad] at hw
  simp only [Verifier.liftOption, ret_bind] at hw
  obtain ⟨quad, l₅, l₆, rfl, hq, hw⟩ := after_bind_eq_ret _ _ _ hw
  obtain ⟨ms, f, hwalk, hlen⟩ := walkOpening_of_after _ _ _ levels 0 _ l₆ hw
  refine ⟨⟨layout, R, claims, ρ, quad, levels, ms, f⟩, ?_, hlen, hlad⟩
  simp only [openingRun, List.append_nil]
  rw [retSplit_of_after _ _ _ hf]
  simp only [hlad, retSplit_of_after _ _ _ hq, hwalk, Option.map_some]

end
end Recursion

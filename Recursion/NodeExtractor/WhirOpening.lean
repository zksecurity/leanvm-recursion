/-
  Recursion.NodeExtractor.WhirOpening

  What the extractor reads of the WHIR opening along the run's history is what the state-passing
  levels return.
-/

module

public import Recursion.NodeExtractor.Whir

/-!
# The opening's values along the history

The extractor reads the WHIR opening off the replay's history (`walkOpening`,
`RecursionStatement/Extractor.lean`): for every level the fold challenges at the end of its fold
rounds, and for the last level the residual. **`walkOpening_of_xrunWith`**: along the events a run
of the levels records, followed by anything, `walkOpening` finds the levels, and their fold
challenges and the residual are what the state-passing levels return (`levelsS`).

`xrunWith_bind_some` splits a run of a sequence; `vrun_of_xrunWith` is the run without its
history.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

section Runs

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)
  (word : Digest → ℕ → ℕ → Word)

/-- **A run of a sequence** is a run of the first program and a run of the continuation from its
state and history. -/
theorem xrunWith_bind_some {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s : VerifierProgramState} {h : List Ev} {b : β} {s' : VerifierProgramState} {h' : List Ev}
    (hr : xrunWith H F word (p.bind f) s h = some (b, s', h')) :
    ∃ a s₁ h₁, xrunWith H F word p s h = some (a, s₁, h₁) ∧
      xrunWith H F word (f a) s₁ h₁ = some (b, s', h') := by
  rw [xrunWith_bind] at hr
  obtain ⟨⟨a, s₁, h₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hr
  exact ⟨a, s₁, h₁, h1, h2⟩

/-- **A run's value and state** are the run's without history. -/
theorem vrun_of_xrunWith {α : Type} {p : VerifierProgram α} {s : VerifierProgramState} {h : List Ev}
    {a : α} {s' : VerifierProgramState} {h' : List Ev}
    (hr : xrunWith H F word p s h = some (a, s', h')) : vrun H F p s = some (a, s') := by
  rw [← xrunWith_map H F word p s h, hr]
  rfl

/-- **A run's events**: its history extends the one it starts from. -/
theorem xrunWith_extends {α : Type} {p : VerifierProgram α} {s : VerifierProgramState}
    {h : List Ev} {a : α} {s' : VerifierProgramState} {h' : List Ev}
    (hr : xrunWith H F word p s h = some (a, s', h')) : ∃ l, h' = h ++ l := by
  obtain ⟨l, -, he, -⟩ := xrunWith_records H F word p s h hr
  exact ⟨l, he⟩

end Runs

variable (H : Bytes → Option Digest) (word : Digest → ℕ → ℕ → Word)

/-- **The opening's values along a run of its levels**: along the events `l` a run of the levels
from level `i` records, followed by any events, `walkOpening` finds every level; the levels'
fold challenges and the residual are the state-passing levels'. -/
theorem walkOpening_of_xrunWith (μ ℓ₀ : ℕ) (cs : List StackD) (ρ : E) :
    ∀ (i : ℕ) (levels : List Whir.Level) (d : WhirD) (s : VerifierProgramState) (h : List Ev)
      {s' : VerifierProgramState} {l : List Ev},
      xrunWith H keccakPermAnswers word
          (whirLevelsT μ ℓ₀ (Doom.batchedW (cs.map StackD.toT) ρ) i levels d.toT) s h =
        some ((), s', h ++ l) →
      ∃ out, levelsS H μ ℓ₀ cs ρ i levels d s = some (out, s') ∧ ∀ rest : List Ev,
        ∃ mids last, walkOpening μ i levels d.toT (l ++ rest) = some (mids, last) ∧
          mids.map (·.1.2) ++ [last.1.2] = out.folds ∧ last.2.residual = out.residual
  | _, [], _, _, _, _, _, hr => by simp [whirLevelsT, xrunWith] at hr
  | i, [level], d, s, h, s', l, hr => by
    rw [whirLevels_fin, finProg] at hr
    obtain ⟨r, s₁, h₁, h1, h2⟩ := xrunWith_bind_some H _ word hr
    have v1 := vrun_of_xrunWith H _ word h1
    rw [vrun_foldRoundsT] at v1
    obtain ⟨⟨⟨d1, lf⟩, s₁'⟩, hf, he1⟩ := Option.map_eq_some_iff.1 v1
    simp only [Prod.mk.injEq] at he1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he1
    have hf' := Recursion.finTail_eq μ ℓ₀ (Doom.batchedW (cs.map StackD.toT) ρ) i level (d1.toT, lf)
    rw [hf'] at h2
    obtain ⟨f, s₂, h₂, h3, h4⟩ := xrunWith_bind_some H _ word h2
    have v3 := vrun_of_xrunWith H _ word h3
    rw [vrun_finStep] at v3
    have v4 := vrun_of_xrunWith H _ word h4
    rw [vrun_finFinish] at v4
    obtain ⟨s₃, hfin, he4⟩ := Option.map_eq_some_iff.1 v4
    simp only [Prod.mk.injEq, true_and] at he4
    subst he4
    refine ⟨⟨[lf], f.residual⟩, ?_, ?_⟩
    · simp only [levelsS, levelFinS, hf, v3, hfin, Option.map_some]
    · intro rest
      obtain ⟨l₁, rfl⟩ := xrunWith_extends H _ word h1
      obtain ⟨l₂, rfl⟩ := xrunWith_extends H _ word h3
      obtain ⟨l₃, hl⟩ := xrunWith_extends H _ word h4
      rw [List.append_assoc, List.append_assoc] at hl
      obtain rfl := List.append_cancel_left hl
      refine ⟨[], ((d1.toT, lf), f), ?_, rfl, rfl⟩
      have r1 := retSplit_of_xrunWith H _ word h1 (l₂ ++ l₃ ++ rest)
      have r2 := retSplit_of_xrunWith H _ word h3 (l₃ ++ rest)
      simp only [List.append_assoc] at r1 r2 ⊢
      simp only [walkOpening, r1, r2]
  | i, level :: next :: rest, d, s, h, s', l, hr => by
    rw [whirLevels_mid, midProg] at hr
    obtain ⟨r, s₁, h₁, h1, h2⟩ := xrunWith_bind_some H _ word hr
    have v1 := vrun_of_xrunWith H _ word h1
    rw [vrun_foldRoundsT] at v1
    obtain ⟨⟨⟨d1, lf⟩, s₁'⟩, hf, he1⟩ := Option.map_eq_some_iff.1 v1
    simp only [Prod.mk.injEq] at he1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he1
    rw [Recursion.midTail_eq] at h2
    obtain ⟨m, s₂, h₂, h3, h4⟩ := xrunWith_bind_some H _ word h2
    have v3 := vrun_of_xrunWith H _ word h3
    rw [vrun_midStep] at v3
    rw [glueMidD_eq] at h4
    obtain ⟨l₁, rfl⟩ := xrunWith_extends H _ word h1
    obtain ⟨l₂, rfl⟩ := xrunWith_extends H _ word h3
    obtain ⟨l₃, hl⟩ := xrunWith_extends H _ word h4
    rw [List.append_assoc, List.append_assoc] at hl
    obtain rfl := List.append_cancel_left hl
    rw [← List.append_assoc] at h4
    obtain ⟨out, hout, hwalk⟩ :=
      walkOpening_of_xrunWith μ ℓ₀ cs ρ (i + 1) (next :: rest) (glueMidD μ i d1 lf m) s₂
        (h ++ l₁ ++ l₂) (l := l₃) (by rw [List.append_assoc (h ++ l₁) l₂ l₃]; exact h4)
    refine ⟨⟨lf :: out.folds, out.residual⟩, ?_, ?_⟩
    · simp only [levelsS, levelMidS, hf, v3, hout, Option.map_some]
    · intro rest'
      obtain ⟨mids, last, hw, hm, hres⟩ := hwalk rest'
      refine ⟨((d1.toT, lf), m) :: mids, last, ?_, ?_, hres⟩
      · have r1 := retSplit_of_xrunWith H _ word h1 (l₂ ++ l₃ ++ rest')
        have r2 := retSplit_of_xrunWith H _ word h3 (l₃ ++ rest')
        simp only [List.append_assoc] at r1 r2 ⊢
        simp only [walkOpening, r1, r2]
        rw [glueMidD_eq, hw]
        rfl
      · simp only [List.map_cons, List.cons_append, hm]

end
end Recursion.NodeExtractor

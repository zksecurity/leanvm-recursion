/-
  Recursion.Seg.Guard

  After the first product read, the doom at two segment functions is the guard of the public input
  and leanVM's doom.
-/

module

public import RecursionStatement.Seg.Guard
public import Recursion.Doom

/-!
# After the first product read

`gkrKB_pastCommitted`: past `committed`, the reduction's doom is the same at any two segment
functions, since `bindB` reads a part only up to its return and, from `committed` on, both are
`Doom.midKB`.
`keccakPartB_pastCommitted` lifts this to the Keccak phase (its requirement reads nothing), and
`restPubB_afterProduct` to the public input, where the guard of its start stays.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom (bindB noneB frameB outLanesB pubPartB pubGuardB restPubB gkrKB keccakPhaseKB
  keccakPartB)

@[expose] public section

/-! ## `bindB` at a split -/

section BindB

variable {α : Type} {p : VerifierProgram α} {dS : List Ev → List Ev → Bool}
  {dF : α → List Ev → List Ev → Bool} {h₀ l : List Ev}

theorem bindB_none (hs : p.retSplit l = none) : bindB p dS dF h₀ l = dS h₀ l := by
  simp only [bindB, hs]

theorem bindB_nil {a : α} {l₁ : List Ev} (hs : p.retSplit l = some (a, l₁, [])) :
    bindB p dS dF h₀ l = dS h₀ l₁ := by
  simp only [bindB, hs, List.isEmpty_nil, ↓reduceIte]

theorem bindB_cons {a : α} {l₁ l₂ : List Ev} (hs : p.retSplit l = some (a, l₁, l₂)) (h : l₂ ≠ []) :
    bindB p dS dF h₀ l = dF a (h₀ ++ l₁) l₂ := by
  have : l₂.isEmpty = false := by simpa using h
  simp only [bindB, hs, this, Bool.false_eq_true, ↓reduceIte]

theorem retSplit_fail (l : List Ev) : (VerifierProgram.fail : VerifierProgram α).retSplit l = none := by
  rcases h : (VerifierProgram.fail : VerifierProgram α).retSplit l with _ | ⟨a, l₁, l₂⟩
  · rfl
  · obtain ⟨-, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 h
    cases l₁ <;> simp [VerifierProgram.after] at ha

end BindB

/-- The parts of a run past `committed`. -/
theorem pastCommitted_split {l : List Ev} (hl : PastCommitted l) :
    ∃ seg lanes c a₁ a₂ a₃ l₂, l = a₁ ++ (a₂ ++ (a₃ ++ l₂)) ∧
      (VerifierProgram.sampleChallenges 1).after a₁ = some (.ret seg) ∧
      (VerifierProgram.sampleChallenges keccakLaneBits).after a₂ = some (.ret lanes) ∧
      VerifierProgram.readScalar.after a₃ = some (.ret c) ∧ l₂ ≠ [] := by
  obtain ⟨x, l₁, l₂, rfl, h1, h2⟩ := hl
  obtain ⟨seg, a₁, b₁, rfl, ha₁, hb₁⟩ := Sound.after_bind_ret h1
  obtain ⟨lanes, a₂, b₂, rfl, ha₂, hb₂⟩ := Sound.after_bind_ret hb₁
  obtain ⟨c, a₃, b₃, rfl, ha₃, hb₃⟩ := Sound.after_bind_ret hb₂
  have : b₃ = [] := by
    rcases b₃ with _ | ⟨e, b₃⟩
    · rfl
    · simp [VerifierProgram.after] at hb₃
  subst this
  exact ⟨seg, lanes, c, a₁, a₂, a₃, l₂, by simp, ha₁, ha₂, ha₃, h2⟩

/-- **Past `committed`, the reduction's doom does not depend on the segment functions.** -/
theorem gkrKB_pastCommitted (σ σ' : Segments) {β : Type} (cl : List Ev → List β) (r : β → Bool)
    (qk : β → ℕ → K) (P : ℕ) (inst output : List E) (h₀ : List Ev) {l : List Ev}
    (hl : PastCommitted l) :
    gkrKB σ cl r qk P inst output h₀ l = gkrKB σ' cl r qk P inst output h₀ l := by
  obtain ⟨seg, lanes, c, a₁, a₂, a₃, l₂, rfl, h1, h2, h3, hne⟩ := pastCommitted_split hl
  have s1 := VerifierProgram.retSplit_of_after _ a₁ (a₂ ++ (a₃ ++ l₂)) h1
  have s2 := VerifierProgram.retSplit_of_after _ a₂ (a₃ ++ l₂) h2
  have s3 := VerifierProgram.retSplit_of_after _ a₃ l₂ h3
  have e1 : (a₂ ++ (a₃ ++ l₂)).isEmpty = false := by simp [hne]
  have e2 : (a₃ ++ l₂).isEmpty = false := by simp [hne]
  have e3 : l₂.isEmpty = false := by simpa using hne
  unfold gkrKB
  simp only [bindB, s1, e1, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · simp only [bindB, s2, e2, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simp only [bindB, s3, e3, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

theorem PastCommitted.ne_nil {l : List Ev} (hl : PastCommitted l) : l ≠ [] := by
  obtain ⟨-, -, l', rfl, -, h⟩ := hl
  exact fun h' ↦ h (List.append_eq_nil_iff.1 h').2

theorem keccakPhaseKB_pastCommitted (σ σ' : Segments) (prog : LeanIsaProgram) (s : Sizes)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog)) (claims : List ColumnClaim)
    (h₀ : List Ev) {l : List Ev} (hl : PastCommitted l) :
    keccakPhaseKB σ prog s cs claims h₀ l = keccakPhaseKB σ' prog s cs claims h₀ l := by
  unfold keccakPhaseKB
  by_cases hc : LanesOk claims
  · have hreq : VerifierProgram.require (LanesOk claims) = .ret () := by
      unfold VerifierProgram.require
      exact ite_eq_left hc
    have hs : (VerifierProgram.ret () : VerifierProgram Unit).retSplit l = some ((), [], l) :=
      VerifierProgram.retSplit_of_after _ [] l rfl
    rw [hreq, bindB_cons hs hl.ne_nil, bindB_cons hs hl.ne_nil, List.append_nil]
    split_ifs
    · rcases hk : (verifyKeccak (s.τ 5 - 4 + 4) ((lanesOf claims).headD default).point
          ((lanesOf claims).map (·.value))).retSplit l with _ | ⟨v, k₁, k₂⟩
      · rw [bindB_none hk, bindB_none hk, gkrKB_pastCommitted σ σ' _ _ _ _ _ _ _ hl]
      · obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hk
        by_cases hk₂ : k₂ = []
        · subst hk₂
          simp only [List.append_nil] at hl hk ⊢
          rw [bindB_nil hk, bindB_nil hk, gkrKB_pastCommitted σ σ' _ _ _ _ _ _ _ hl]
        · rw [bindB_cons hk hk₂, bindB_cons hk hk₂]
    all_goals rfl
  · have hreq : VerifierProgram.require (LanesOk claims) = .fail := by
      unfold VerifierProgram.require
      exact ite_eq_right hc
    rw [hreq, bindB_none (retSplit_fail l), bindB_none (retSplit_fail l)]

/-- **Past `committed`, the Keccak phase's doom does not depend on the segment functions.** -/
theorem keccakPartB_pastCommitted (σ σ' : Segments) (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
    (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool) (cl : List ColumnClaim)
    (h₀ : List Ev) {l : List Ev} (hl : PastCommitted l) :
    keccakPartB σ prog s ρ cs dS cl h₀ l = keccakPartB σ' prog s ρ cs dS cl h₀ l := by
  unfold keccakPartB
  rcases hk : (keccakPhaseClaims (verifierLayout prog s) cl).retSplit l with _ | ⟨v, k₁, k₂⟩
  · simp only [bindB, hk, frameB, keccakPhaseKB_pastCommitted σ σ' prog s cs cl h₀ hl]
  · obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hk
    by_cases hk₂ : k₂ = []
    · subst hk₂
      simp only [List.append_nil] at hl
      simp only [bindB, hk, List.isEmpty_nil, ↓reduceIte, frameB,
        keccakPhaseKB_pastCommitted σ σ' prog s cs cl h₀ hl]
    · have e' : k₂.isEmpty = false := by simpa using hk₂
      simp only [bindB, hk, e', Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 8000 in
/-- **After the first product read, the doom at two segment functions is the guard of the public
input and leanVM's doom.** -/
theorem restPubB_afterProduct : SegmentDoomAfterProduct := by
  intro prog s ρ cs input cl dS p₀ pc h₀ l₁ l₂ σ hp h1 hl
  dsimp only
  have s1 := VerifierProgram.retSplit_of_after _ l₁ l₂ h1
  unfold restPubB
  rw [hp]
  refine congrArg (fun b ↦ pubGuardB σ prog s ρ cs input cl _ h₀ && b) ?_
  unfold pubPartB
  split_ifs
  · rw [bindB_cons s1 hl.ne_nil, bindB_cons s1 hl.ne_nil]
    split_ifs
    · exact keccakPartB_pastCommitted σ deployedSegments prog s ρ cs dS _ _ hl
    · rfl
  · rfl

end
end Recursion.Seg

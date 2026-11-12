/-
  Recursion.Doom.Keccak

  The executable doom of leanVM's Keccak reduction decides theirs.
-/

module

public import RecursionStatement.Doom.Keccak
public import Recursion.Doom.KeccakFam
public import Recursion.Doom.Pub

/-!
# The Keccak reduction

`doomedB_iff`: over a list holding exactly the candidates, `doomedB` is `Doomed`. Then, spec by
spec, the Keccak reduction's executable dooms decide leanVM's, from any history.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa

@[expose] public section

/-- The list `cl h` holds exactly the candidates `C h`. -/
def ListsC {β : Type} (cl : List Ev → List β) (C : List Ev → Set β) : Prop :=
  ∀ h q, q ∈ cl h ↔ q ∈ C h

section Generic

variable {β : Type} {cl : List Ev → List β} {C : List Ev → Set β} (hcl : ListsC cl C)
  {Dom : List Ev → Prop} {εmax T : ENNReal}

include hcl

/-- **`Doomed`, decided.** -/
theorem doomedB_iff {a : β → Bool} {A : β → Prop} (ha : ∀ q, a q = true ↔ A q) (h : List Ev) :
    doomedB cl a h = true ↔ Doomed C A h := by
  simp only [doomedB, List.all_eq_true, Bool.not_eq_true', Doomed]
  refine ⟨fun H q hq hA ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H q ((hcl h q).2 hq)
    rw [(ha q).2 hA] at this
    cases this
  · exact Bool.eq_false_iff.2 fun h' ↦ H q ((hcl h q).1 hq) ((ha q).1 h')

theorem decides_doomRead (hst : Stable C) {a : β → Bool} {A : β → Prop}
    (ha : ∀ q, a q = true ↔ A q) (hT : T ≤ εmax) :
    Decides Dom (readB fun _ h ↦ doomedB cl a h) VerifierProgram.readScalar
      (doomRead hst A hT).D :=
  decides_readE fun _ _ _ ↦ doomedB_iff hcl ha _

/-- **`doomReadN`, decided.** -/
theorem decides_doomReadN (hst : Stable C) {a : β → Bool} {A : β → Prop}
    (ha : ∀ q, a q = true ↔ A q) (hT : T ≤ εmax) :
    ∀ (n : ℕ) {Dom : List Ev → Prop},
      Decides Dom (doomReadNB cl a n) (VerifierProgram.readScalars (n + 1))
        (doomReadN hst A hT n).D
  | 0, _ => decides_bind' (decides_doomRead hcl hst ha hT) fun _ ↦
      decides_noEvents (noEvents_bind (noEvents_ret _) fun _ ↦ noEvents_ret _)
  | n + 1, _ => decides_bind' (decides_mono (decides_doomRead hcl hst ha _)) fun _ ↦
      decides_bind' (decides_doomReadN hst ha hT n) fun _ ↦ decides_ret

/-- **The reduction's `readNSpec`, decided.** -/
theorem decides_kReadN (hst : Stable C) {a : β → Bool} {A : β → Prop}
    (ha : ∀ q, a q = true ↔ A q) (hT : T ≤ εmax) :
    ∀ (n : ℕ) {Dom : List Ev → Prop},
      Decides Dom (kReadNB cl a n) (VerifierProgram.readScalars n)
        (KeccakGkr.readNSpec hst A hT n).D
  | 0, _ => by
    rw [KeccakGkr.readNSpec]
    exact decides_mono decides_ret
  | n + 1, _ => by
    rw [KeccakGkr.readNSpec]
    exact decides_mono (decides_doomReadN hcl hst ha hT n)

/-- **`roundSpec`, decided.** -/
theorem decides_roundK (hst : Stable C) {a : β → Bool} {A : β → Prop}
    (ha : ∀ q, a q = true ↔ A q) (hT : T ≤ εmax) (count : ℕ) (hc : 2 ≤ count) (claim : E)
    (mode : Option E) :
    Decides Dom (roundKB cl a count mode) (sumcheckRoundPoly count claim mode)
      (roundSpec hst A hT count hc claim mode).D := by
  cases mode with
  | none =>
    exact decides_bind' (decides_doomRead hcl hst ha hT) fun _ ↦
      decides_bind' (decides_kReadN hcl hst ha hT _) fun _ ↦ decides_mono decides_ret
  | some r =>
    rw [roundSpec, roundKB]
    exact decides_congr (decides_bind' (decides_doomReadN hcl hst ha hT _) fun _ ↦
      decides_mono decides_ret)

variable [Finite β] {L₀ : ℕ}

/-- **`doomSample`, decided.** -/
theorem decides_doomSample (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (A : β → Prop)
    {a' : E → β → Bool} {A' : E → β → Prop} (ha' : ∀ c q, a' c q = true ↔ A' c q)
    (e : ENNReal) (hesc : ∀ q, ¬ A q → avgE (fun c ↦ indE (A' c q)) ≤ e) :
    Decides Dom (doomSampleB cl a') VerifierProgram.sampleChallenge
      (doomSample (εmax := εmax) (T := T) hst hcard A A' e hesc).D := by
  show Decides Dom _ _ (Spec.sampleD _ _)
  exact decides_sampleD fun _ c _ ↦ doomedB_iff hcl (ha' c) _

/-- **`doomSampleN`, decided.** -/
theorem decides_doomSampleN (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    {a : List E → β → Bool} {A : List E → β → Prop} (ha : ∀ acc q, a acc q = true ↔ A acc q)
    (e : ℕ → ENNReal)
    (hesc : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (A (acc ++ [c]) q)) ≤ e acc.length) :
    ∀ (n : ℕ) (acc : List E) {Dom : List Ev → Prop},
      Decides Dom (doomSampleNB cl a n acc) (VerifierProgram.sampleChallenges n)
        (doomSampleN (εmax := εmax) (T := T) hst hcard A e hesc n acc).D
  | 0, _, _ => decides_mono decides_ret
  | n + 1, acc, _ =>
    decides_mono (decides_bind' (decides_doomSample hcl hst hcard _ (fun c ↦ ha (acc ++ [c])) _ _)
      fun c ↦ decides_bind' (decides_mono (decides_doomSampleN hst hcard ha e hesc n (acc ++ [c])))
        fun _ ↦ decides_mono decides_ret)

variable {f : β → List E → E} {F : β → List E → E} (hf : ∀ q acc, f q acc = F q acc)
  {r : β → Bool} {R : β → Prop} (hr : ∀ q, r q = true ↔ R q)

include hf hr

/-- **`sumcheckSpec`, decided.** -/
theorem decides_sumcheckK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {d N : ℕ}
    (hF : PlainFamily F d N) {count : ℕ} (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ENNReal) * errE d + T ≤ εmax) :
    ∀ (n : ℕ) (acc : List E) (claim : E) (hN : acc.length + n ≤ N) {Dom : List Ev → Prop},
      Decides Dom (sumcheckKB cl f r count n acc claim)
        (sumcheck claim count (List.replicate n none))
        (sumcheckSpec hst hcard R hF hc hcd hT he n acc claim hN).D
  | 0, _, _, _, _ => decides_mono decides_ret
  | n + 1, acc, claim, hN, _ => by
    rw [sumcheckSpec, sumcheckKB]
    refine decides_bind' (decides_mono (decides_roundK hcl hst (fun q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hf, hr]) _ count hc claim none))
      fun msg ↦ ?_
    refine decides_dite (fun _ ↦ ?_) fun _ ↦ decides_mono decides_dead
    refine decides_bind' (decides_mono (decides_doomSample hcl hst hcard _ (fun c q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hf, hr]) _ _)) fun c ↦ ?_
    exact decides_bind' (decides_sumcheckK hst hcard hF hc hcd hT he n (acc ++ [c])
      (polyEval msg c) _) fun _ ↦ decides_mono decides_ret

/-- **`packSpec`, decided.** -/
theorem decides_packK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {rr : List E} {d : ℕ}
    (hF : EqFamily F rr d) (hd : 2 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ENNReal) * errE (d + 1) + T ≤ εmax) :
    ∀ (rs acc : List E) (value scale : E) (hrs : rs = rr.drop acc.length)
      {Dom : List Ev → Prop},
      Decides Dom (packKB cl f r rs acc value scale) (keccakPackRounds rs value scale)
        (packSpec hst hcard R hF hd hT he rs acc value scale hrs).D
  | [], _, _, _, _, _ => decides_mono decides_ret
  | rk :: rs, acc, value, scale, hrs, _ => by
    have hlt : acc.length < rr.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : rr[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    rw [packSpec, packKB]
    refine decides_bind' (decides_mono (decides_roundK hcl hst (fun q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hf, hr]) _ 3 (by norm_num) value (some rk)))
      fun msg ↦ ?_
    refine decides_dite (fun _ ↦ ?_) fun _ ↦ decides_mono decides_dead
    refine decides_bind' (decides_mono (decides_doomSample hcl hst hcard _ (fun c q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hf, hr, hrk]) _ _)) fun c ↦ ?_
    exact decides_bind' (decides_mono (decides_packK hst hcard hF hd hT he rs (acc ++ [c]) _ _ _))
      fun _ ↦ decides_mono decides_ret

end Generic

end
end Recursion.Doom

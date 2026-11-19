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
spec, the Keccak reduction's executable dooms decide leanVM's, from any history; the reduction's
start at Keccak's segments, where the states twelve rounds into each segment are leanVM's at depth
`0` (`claimTrueB_endStates_deployed`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa

@[expose] public section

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

/-! ## The reduction -/

section Reduction

variable {β : Type} [Finite β] {cl : List Ev → List β} {C : List Ev → Set β} (hcl : ListsC cl C)
  {r : β → Bool} {R : β → Prop} (hr : ∀ q, r q = true ↔ R q) {L₀ : ℕ} {εmax T : ENNReal}
  {Dom : List Ev → Prop}

omit [Finite β] in
theorem claimTrueB_iff (Tq : States) (P : ℕ) (c : KeccakClaim) :
    claimTrueB Tq P c = true ↔ ClaimTrue Tq P c :=
  decide_eq_true_iff

omit [Finite β] in
/-- At Keccak's segments, the states twelve rounds into each segment are leanVM's at depth `0`. -/
theorem claimTrueB_endStates_deployed (h : ℕ) (col : ℕ → K) (P : ℕ) (c : KeccakClaim) :
    claimTrueB (Seg.endStates deployedSegments h col) P c = claimTrueB (statesAt h col 0) P c := by
  unfold claimTrueB
  rw [claimSum_congr (st := Seg.endStates deployedSegments h col) (st' := statesAt h col 0) P
    fun m x j hm _ ↦ by
      simp only [Seg.endStates, Seg.segEnd, hm, ↓reduceDIte]
      rfl]

include hcl hr

/-- **`tailSpec`, decided.** -/
theorem decides_tailK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (tq : β → States) (P : ℕ)
    (claim : KeccakClaim) (hshape : ClaimShape P claim) (s : E) (res : E × E × List E)
    (hres : res.2.2.length = P + 1) (res2 : List E × E) (hres2 : res2.1.length = 11)
    (hβ : (L₀ : ENNReal) * errE 2 + T ≤ εmax) :
    Decides Dom (tailKB cl r tq P claim s res res2) (layerTail claim s res res2)
      (tailSpec hst hcard R tq P claim hshape s res hres res2 hres2 hβ).D := by
  unfold tailSpec tailKB
  refine decides_bind' (decides_doomReadN hcl hst (fun q ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, phiB_eq, hr]) _ 2) fun t ↦ ?_
  refine decides_bind' decides_require fun _ ↦ ?_
  exact decides_bind' (decides_doomSample hcl hst hcard _ (fun b q ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, tkB_eq, hr]) _ _) fun _ ↦
    decides_mono decides_ret

/-- **`layerSpec`, decided.** -/
theorem decides_layerK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (tq : β → States)
    (step P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (h46 : (L₀ : ENNReal) * errE 46 ≤ εmax) (hβ : (L₀ : ENNReal) * errE 2 + T ≤ εmax) :
    Decides Dom (layerKB cl r tq step P claim) (verifyKeccakLayer (P + 4) step claim)
      (layerSpec hst hcard R tq step P claim hshape h46 hβ).D := by
  unfold layerSpec layerKB
  refine decides_congr (decides_bind' (decides_doomReadN hcl hst (fun q ↦ by
    simp only [Bool.and_eq_true, claimTrueB_iff, hr]) _ 46) fun product ↦ ?_)
  refine decides_bind' decides_require fun _ ↦ ?_
  refine decides_dite (fun _ ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_mono (decides_doomSample hcl hst hcard _ (fun s q ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gEvalB_eq, hr]) _ _)) fun s ↦ ?_
  refine decides_bind' (decides_mono (decides_packK hcl (fun q acc ↦ fpB_eq _ _ _ _ _ _) hr hst
    hcard _ le_rfl _ _ claim.point [] _ 1 rfl)) fun res ↦ ?_
  refine decides_dite (fun hres ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_mono (decides_sumcheckK hcl (fun q acc ↦ fxB_eq _ _ _ _ _ _ _) hr
    hst hcard _ (by norm_num) (by norm_num) _ _ 11 [] res.1 (by simp))) fun res2 ↦ ?_
  exact decides_dite (fun hres2 ↦ decides_mono (decides_tailK hcl hr hst hcard tq P claim hshape s
    res hres res2 hres2 hβ)) fun _ ↦ decides_mono decides_dead

variable (qk : β → ℕ → K) (P : ℕ)

/-- **`layersSpec`, decided.** -/
theorem decides_layersK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h46 : (L₀ : ENNReal) * errE 46 ≤ εmax) (hβ : (L₀ : ENNReal) * errE 2 + T ≤ εmax) :
    ∀ (n d : ℕ) (hd : d + n = 12) (claim : KeccakClaim) (hs : ClaimShape P claim)
      {Dom : List Ev → Prop},
      Decides Dom (layersKB cl r qk P n d claim) (keccakLayers (P + 4) (List.range' d n) claim)
        (layersSpec hst hcard R qk P h46 hβ n d hd claim hs).D
  | 0, _, _, _, _, _ => by
    rw [layersSpec]
    exact decides_mono decides_ret
  | n + 1, d, hd, claim, hs, _ => by
    rw [layersSpec, layersKB]
    exact decides_bind' (decides_mono (decides_layerK hcl hr hst hcard _ d P claim hs h46 hβ))
      fun c ↦ decides_dite (fun hc ↦ decides_mono (decides_layersK hst hcard h46 hβ n (d + 1)
        (by omega) c hc)) fun _ ↦ decides_mono decides_dead

/-- **`inputSpec`, decided.** -/
theorem decides_inputK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (claim : KeccakClaim)
    (hshape : ClaimShape P claim) (outs : List ColumnClaim) (hT : T ≤ εmax)
    (h2 : (L₀ : ENNReal) * errE 2 ≤ εmax) :
    Decides Dom (inputKB cl r qk P claim) (inputTail (P + 4) claim outs)
      (inputSpec hst hcard R qk P claim hshape outs hT h2).D := by
  unfold inputSpec inputKB
  refine decides_bind' (decides_mono (decides_sumcheckK hcl (fun q acc ↦ flB_eq _ _ _ _) hr hst
    hcard _ _ _ _ _ 4 [] _ _)) fun y ↦ ?_
  refine decides_dite (fun hy ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_congr (decides_congr (decides_bind' (decides_mono
    (decides_sumcheckK hcl (fun q acc ↦ fsB_eq _ _ _ _ _) hr hst hcard _ _ _ _ _ 6 [] _ _))
    fun _ ↦ decides_mono decides_ret))) fun x ↦ ?_
  refine decides_dite (fun hx ↦ ?_) fun _ ↦ decides_mono decides_dead
  exact decides_bind' (decides_mono (decides_doomReadN hcl hst (fun q ↦ by
    rw [Bool.and_eq_true, decide_eq_true_iff, fsB_eq, hr]) _ 63)) fun _ ↦
    decides_noEvents (noEvents_bind (noEvents_require _) fun _ ↦ noEvents_ret _)

/-- **`midSpec`, decided.** -/
theorem decides_midK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {inst segment lanesPt : List E}
    (output : List E) (hi : inst.length = P + 4) (hs : segment.length = 1)
    (hl : lanesPt.length = 5) (committed : E) (hT : T ≤ εmax)
    (h46 : (L₀ : ENNReal) * errE 46 ≤ εmax) :
    Decides Dom (midKB cl r qk P inst segment lanesPt output committed)
      (keccakLayers (P + 4) (List.range keccakDepth)
          (firstClaim inst segment lanesPt output committed) >>= fun claim ↦
        keccakOpen (P + 4) (firstClaim inst segment lanesPt output committed) 1
          (keccakSegments - 1) committed >>= fun x ↦
        VerifierProgram.readScalar >>= fun word ↦
        VerifierProgram.require (x.2.1.headD 0 * word = x.2.2) >>= fun _ ↦
        inputTail (P + 4) claim [(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ : ColumnClaim)])
      (midSpec hst hcard R qk P output hi hs hl committed hT h46).D := by
  unfold midSpec midKB
  refine decides_bind' (decides_congr (decides_layersK hcl (r := fun q ↦
    decide (OpenTrue (P + 4) (qk q) inst segment lanesPt committed) && r q) (fun q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hr]) qk P hst hcard _ _ 12 0 rfl _ _))
    fun claim ↦ ?_
  refine decides_dite (fun hc ↦ ?_) fun _ ↦ decides_mono decides_dead
  have hr' : ∀ q, (claimTrueB (statesAt (P + 4) (qk q) 12) P claim && r q) = true ↔
      (ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧ R q) := fun q ↦ by
    simp only [Bool.and_eq_true, claimTrueB_iff, hr]
  refine decides_bind' (decides_congr (decides_congr (decides_bind' (decides_mono
    (decides_sumcheckK hcl (fun q acc ↦ foB_eq _ _ _ _ _ _) hr' hst hcard _ _ _ _ _ 6 [] _ _))
    fun _ ↦ decides_mono decides_ret))) fun x ↦ ?_
  refine decides_dite (fun hx ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_mono (decides_doomRead hcl hst (fun q ↦ by
    rw [Bool.and_eq_true, decide_eq_true_iff, foB_eq, hr']) _)) fun word ↦ ?_
  refine decides_bind' decides_require fun _ ↦ ?_
  exact decides_mono (decides_inputK hcl (fun q ↦ by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hr]) qk P hst hcard claim hc
    _ hT _)

/-- **`gkrSpec`, decided.** -/
theorem decides_gkrK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {inst output : List E}
    (hi : inst.length = P + 4) (ho : output.length = 25) (hT : T ≤ εmax)
    (h46 : (L₀ : ENNReal) * errE 46 ≤ εmax) :
    Decides Dom (gkrKB deployedSegments cl r qk P inst output) (verifyKeccak (P + 4) inst output)
      (KeccakGkr.gkrSpec hst hcard R qk P hi ho hT h46).D := by
  unfold KeccakGkr.gkrSpec gkrKB
  refine decides_congr (decides_congr (decides_bind' (decides_mono (decides_doomSampleN hcl hst
    hcard (fun acc q ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq, hr]; exact Iff.rfl) _ _
      1 [])) fun segment ↦ ?_))
  refine decides_dite (fun hs ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_mono (decides_doomSampleN hcl hst hcard (fun acc q ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hr]; exact Iff.rfl) _ _ 5 [])) fun lanesPt ↦ ?_
  refine decides_dite (fun hl ↦ ?_) fun _ ↦ decides_mono decides_dead
  exact decides_bind' (decides_readE fun _ c _ ↦ doomedB_iff hcl (fun q ↦ by
    simp only [claimTrueB_endStates_deployed, Bool.and_eq_true, decide_eq_true_eq, claimTrueB_iff,
      hr, AliveC]) _) fun committed ↦
    decides_midK hcl hr qk P hst hcard output hi hs hl committed hT h46

end Reduction

end
end Recursion.Doom

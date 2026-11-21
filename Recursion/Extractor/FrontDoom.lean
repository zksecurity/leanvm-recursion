/-
  Recursion.Extractor.FrontDoom

  The certificate's doom inside the WHIR opening: a condition fixed where the table sumcheck
  returns, and the doom of leanVM's WHIR specification.
-/

module

public import Recursion.Extractor.LevelDoom
public import LeanVM.Protocol.EndToEnd.Sound.Theorem

/-!
# The doom inside the opening

Let `pf` be a history along which the verifier has run up to the stacked opening's batching
challenge (`openingFront` returns along `pf` the layout, the rate, the claims and the challenge).
leanVM's specification of the verifier (`leanVmSpec`) is a sequence of the phases' specifications;
past a return of a phase, its doom is the next phase's (`bind'_D_after`). The phases' frames hold
only inside the framed phases, every case split of the specification on a returned value takes its
live branch on a run (`good_of_readSizes`, `retOK_busTable`, `retOK_publicInputPhase`,
`retOK_keccakPhase`, `ringSwitch_ret_multilinear`), and the existential over the table sumcheck's
point is evaluated where the table sumcheck returns. So (**`cert_D_opening`**): there is a
proposition `Fz`, fixed by `pf`, such that at every history `pf ++ l` inside the WHIR opening the
certificate's doom is `Fz` and the doom of leanVM's WHIR specification at the deployed codes.

**The opening's first round polynomial** (`whirSpec_D_past`): past it, the doom of the WHIR
specification is that of its levels.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-! ## The opening's first round polynomial -/

section Head

variable {μ R : ℕ} {t : E} {w : List E → E} {codes : ℕ → LevelCode} {εmax T : ENNReal}
  {level : Whir.Level} {rest : List Whir.Level}

/-- **Past the opening's first round polynomial**, the doom of the WHIR specification is that of
its levels from the state the round polynomial starts. -/
theorem whirSpec_D_past (hc : Whir.ladder μ R = some (level :: rest))
    (hℓ : level.fold = laneBits) (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits)
    (hR₀ : (codes 0).R = R) (hw : IsMultiaffine μ w) (hA : LadderArith μ codes 0 0 (level :: rest))
    (hε : whirEps codes (level :: rest) ≤ εmax) {h₀ l₁ l₂ : List Ev} {quad : List E}
    (hq : (sumcheckRoundPoly 3 t none).after l₁ = some (.ret quad)) (hne : l₂ ≠ []) :
    (whirSpec (t := t) hc hℓ hμ hκ₀ hR₀ hw hA hε T).D h₀ (l₁ ++ l₂) ↔
      (levelsSpec (ℓ₀ := laneBits) hw hμ (level :: rest) 0 0 hA hε ⟨t, quad, [], []⟩).D
        (h₀ ++ l₁) l₂ := by
  simp only [whirSpec, anyT, Spec.congr_D]
  refine (bind'_D_after hq hne).trans ?_
  simp only [mono_D]

end Head

/-! ## The front -/

open Classical in
/-- The doom of an existential precondition, when every witness's doom is one proposition. -/
theorem exPre_D_iff {α ι : Type} {p : VerifierProgram α} {Pre : ι → List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ENNReal} (S : ∀ i, Spec p (Pre i) Post εmax L T)
    (h₀ l : List Ev) (W : Prop) (hW : ∀ hex : ∃ i, Pre i h₀, (S hex.choose).D h₀ l ↔ W) :
    (Spec.exPre S).D h₀ l ↔ (∃ i, Pre i h₀) ∧ W := by
  show (if h : ∃ i, Pre i h₀ then (S h.choose).D h₀ l else False) ↔ _
  split
  · rename_i h
    exact ⟨fun hD ↦ ⟨h, (hW h).1 hD⟩, fun hD ↦ (hW h).2 hD.2⟩
  · rename_i h
    exact ⟨False.elim, fun hD ↦ absurd hD.1 h⟩

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The doom inside the opening.** Along a history `pf` up to the batching challenge, there is a
proposition `Fz` such that, at every history `pf ++ l` inside the WHIR opening, the certificate's
doom is `Fz` and the doom of leanVM's WHIR specification at the deployed codes. -/
theorem cert_D_opening {pf : List Ev} {x : (Layout × ℕ) × List StackClaim × E}
    (hx : (openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).after pf =
      some (.ret x)) :
    ∃ (Fz : Prop) (level : Whir.Level) (rest : List Whir.Level)
      (hc : Whir.ladder x.1.1.stackLog x.1.2 = some (level :: rest))
      (hℓ : level.fold = laneBits) (hμ : laneBits ≤ x.1.1.stackLog)
      (hκ₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).κ = x.1.1.stackLog - laneBits)
      (hR₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).R = x.1.2)
      (hw : IsMultiaffine x.1.1.stackLog (Doom.batchedW x.2.1 x.2.2))
      (hA : LadderArith x.1.1.stackLog (Params.deployedCodes x.1.1.stackLog x.1.2) 0 0
        (level :: rest))
      (hε : whirEps (Params.deployedCodes x.1.1.stackLog x.1.2) (level :: rest) ≤ εLean),
      ∀ l, l ≠ [] →
        (verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
          (Doom.batchedW x.2.1 x.2.2)).retSplit l = none →
        ((leanVmCert prog input).D (pf ++ l) ↔
          Fz ∧ (whirSpec (εmax := εLean) (t := Doom.batchedT x.2.1 x.2.2) hc hℓ hμ hκ₀ hR₀ hw hA
            hε 0).D pf l) := by
  -- The phases of the run.
  have hx' := hx
  simp only [openingFront, bind_eq, pure_eq] at hx'
  obtain ⟨⟨layout, R⟩, la, n1, rfl, hla, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lc, n2, rfl, hlc, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨bus, lb, n3, rfl, hlb, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨cl, lt, n4, rfl, hlt, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨pc, lp, n5, rfl, hlp, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨⟨kc, kp, ks⟩, lk, n6, rfl, hlk, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨⟨rt, rw⟩, lr, n7, rfl, hlr, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨ρ, ls, n8, rfl, hls, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨rfl, rfl⟩ := ret_after_ret hx'
  -- The announced value is good, and every case split takes its live branch.
  obtain ⟨s, hg⟩ := good_of_readSizes prog hla
  have hex : ∃ s, Good prog (layout, R) s := ⟨s, hg⟩
  set s' := hex.choose with hs'
  have hg' : Good prog (layout, R) s' := hex.choose_spec
  obtain ⟨hlay, -, hadm, -⟩ := hg'
  dsimp only at hlay hadm
  have hw' : Whir.Admissible (verifierLayout prog s').stackLog R := hlay ▸ hadm
  rw [hlay] at hlc hlb hlt hlp hlk
  have hbt : ((verifyBusBalance computedBytecodeValue (verifierLayout prog s')).bind
      (tablePhaseClaims (verifierLayout prog s'))).after (lb ++ lt) = some (.ret cl) := by
    rw [after_bind_append _ hlb]; exact hlt
  have h545 : cl.length ≤ 545 := retOK_busTable _ _ _ hbt
  have h3 : pc.length ≤ 3 := retOK_publicInputPhase _ _ _ _ hlp
  have h550 : kc.length ≤ 550 := by
    have := retOK_keccakPhase _ (cl ++ pc) _ _ hlk
    simp only [List.length_append] at this
    omega
  have hqm := ringSwitch_ret_multilinear (verifierLayout prog s') kp ks lr (rt, rw) hlr
  have hcl := openingClaims_multiaffine (verifierLayout prog s') (rt, rw) kc hqm
  have hex2 := Whir.Complete.exists_ladder hw'
  have hc := hex2.choose_spec.choose_spec.1
  have hd := Whir.Params.deployed_spec_hyps hw' hc
  rw [hlay]
  refine ⟨?Fz, _, _, hc, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
    isMultiaffine_batched _ hcl ρ, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2, fun l hl hs ↦ ?_⟩
  swap
  simp only [List.append_nil] at hx
  simp only [List.append_nil, List.append_assoc]
  -- The verifier has not returned along `pf ++ l`.
  have hs0 : (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input)).retSplit
        (la ++ (lc ++ (lb ++ (lt ++ (lp ++ (lk ++ (lr ++ (ls ++ l)))))))) = none := by
    rw [verifyExecutionClaims_eq_front]
    rcases h : ((openingFront (bytecodeWords prog) (publicInputPhase · (publicInputDigest input))).bind _).retSplit
        (la ++ (lc ++ (lb ++ (lt ++ (lp ++ (lk ++ (lr ++ (ls ++ l)))))))) with _ | ⟨b, m₁, m₂⟩
    · rfl
    · obtain ⟨a, l₁, n₁, h1, h2, -⟩ := retSplit_bind_eq_some h
      have h0 := retSplit_of_after _ _ l hx
      simp only [List.append_assoc] at h0
      simp only [h0, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -, h3⟩ := h1
      rw [← h3, hlay] at h2
      rw [hs] at h2
      cases h2
  rw [show (leanVmCert prog input).D = (leanVmSpec prog input).D [] from
    Spec.toCert_D (leanVmSpec prog input), leanVmSpec, Spec.congr_D]
  refine (Spec.bindD_none hs0).trans ?_
  rw [veSpec]
  refine (bind'_D_after hla (by simp [hl])).trans ?_
  simp only [List.nil_append, bodySpec, hex, ↓reduceDIte, Spec.congr_D]
  rw [realSpec]
  refine (bind'_D_after hlc (by simp [hl])).trans ?_
  simp only [restSpec, Spec.congr_D]
  rw [← List.append_assoc lb lt]
  refine (bind'_D_after hbt (by simp [hl])).trans ?_
  simp only [h545, ↓reduceDIte, mono_D]
  refine exPre_D_iff _ _ _ _ fun hC ↦ ?_
  have hout := hC.choose_spec.1.1
  simp only [pubPartAt, hout, ↓reduceDIte, mono_D]
  refine (bind'_D_after hlp (by simp [hl])).trans ?_
  simp only [h3, ↓reduceDIte, mono_D]
  simp only [keccakPart]
  refine (bind'_D_after hlk (by simp [hl])).trans ?_
  simp only [h550, ↓reduceDIte, mono_D]
  simp only [ringPart]
  refine (bind'_D_after hlr (by simp [hl])).trans ?_
  simp only [stackedPart]
  split
  · simp only [mono_D, stackedGen, stackedSpec, anyT, Spec.congr_D]
    refine (bind'_D_after hls hl).trans ?_
    simp only [List.append_assoc]
    exact Iff.rfl
  · rename_i hq'
    exact absurd hqm hq'

end
end Recursion

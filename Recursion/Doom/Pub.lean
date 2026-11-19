/-
  Recursion.Doom.Pub

  The executable doom of leanVM's public-input phase decides theirs, and its point is the one
  their specification chooses.
-/

module

public import RecursionStatement.Doom.Pub
public import Recursion.Doom.Commit
public import Recursion.Doom.Returns

/-!
# The public input

* `auxAt_take`: the Keccak predicate at a point of the table sumcheck reads its low `τ_KECCAK`
  coordinates only (the region has `τ_KECCAK` steps).
* `pubPreB_iff`, `pubPostB_iff`, `decides_pubPhase`: over a list source holding a family `C`;
  `outLanesB_iff`; `decides_pubPartAt`: over a list source holding `Cs`.
* `decides_restPub`: `Spec.exPre` over `pubPartAt` is decided at the point read off the claims,
  on the claims the bus phase and the table sumcheck return (`OnePoint113`): every point the
  specification may choose has those low coordinates, and the doom reads no other.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)

/-- **The Keccak predicate reads the point's low `τ_KECCAK` coordinates.** -/
theorem auxAt_take (p : List E) (q : Column (leanIsaμ prog s)) :
    (leanIsaInstance prog s).auxAt (p.take (s.τ 5)) q ↔ (leanIsaInstance prog s).auxAt p q := by
  unfold M3Instance.auxAt
  refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
  have hr' : r = keccakRegion prog s := (Option.some.inj hr).symm
  subst hr'
  have hl : (keccakRegion prog s).logSteps = s.τ 5 := rfl
  rw [List.take_take, hl, show min (min (s.τ 5) (leanIsaInstance prog s).τmax) (s.τ 5) =
    min (s.τ 5) (leanIsaInstance prog s).τmax by omega]

theorem claimsHoldB_iff (cs : List Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) :
    claimsHoldB deployedSegments prog s cs q = true ↔ ClaimsHoldBy (WireHolds prog s) cs q := by
  simp only [claimsHoldB, List.all_eq_true, decide_eq_true_eq, ClaimsHoldBy]
  rfl

theorem auxB_iff (pt : List E) (q : Column (verifierLayout prog s).stackLog) :
    auxB deployedSegments prog s (pt.take (s.τ 5)) q = true ↔
      (leanIsaInstance prog s).auxAt pt (toI prog s q) := by
  unfold auxB
  rw [decide_eq_true_iff]
  exact auxAt_take prog s pt (toI prog s q)

variable {prog s ρ} {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`PubPre`, decided**, over a list source holding the candidates `C`. -/
theorem pubPreB_iff (hcs : ListsC cs C) (cl : List Verifier.ColumnClaim) (input : PublicInput)
    (pt : Vector E (leanIsaInstance prog s).τmax) (h : List Ev) :
    pubPreB deployedSegments prog s cs cl input (pt.toList.take (s.τ 5)) h = true ↔
      PubPre prog s (verifierLayout prog s) C (toI prog s) (WireHolds prog s) cl input pt h := by
  simp only [pubPreB, PubPre, PubPreWith, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨fun H q hq ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H q ((hcs h q).2 hq)
    rintro ⟨h1, h2, h3⟩
    rcases this with (h | h) | h
    · exact (Bool.eq_false_iff.1 h) ((claimsHoldB_iff prog s cl q).2 h1)
    · exact h h2
    · exact (Bool.eq_false_iff.1 h) ((auxB_iff prog s _ q).2 h3)
  · have := H q ((hcs h q).1 hq)
    by_cases h1 : ClaimsHoldBy (WireHolds prog s) cl q
    · by_cases h2 : (leanIsaInstance prog s).PublicLinesHold input (toI prog s q)
      · exact .inr (Bool.eq_false_iff.2 fun h3 ↦ this ⟨h1, h2, (auxB_iff prog s _ q).1 h3⟩)
      · exact .inl (.inr h2)
    · exact .inl (.inl (Bool.eq_false_iff.2 fun h ↦ h1 ((claimsHoldB_iff prog s cl q).1 h)))

/-- **`PubPost`, decided**, over a list source holding the candidates `C`. -/
theorem pubPostB_iff (hcs : ListsC cs C) (cl pc : List Verifier.ColumnClaim)
    (pt : Vector E (leanIsaInstance prog s).τmax) (h : List Ev) :
    pubPostB deployedSegments prog s cs cl pc (pt.toList.take (s.τ 5)) h = true ↔
      PubPost prog s (verifierLayout prog s) C (toI prog s) (WireHolds prog s) cl pt pc h := by
  simp only [pubPostB, PubPost, PubPostWith, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine ⟨fun H q hq ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H q ((hcs h q).2 hq)
    rintro ⟨h1, h3⟩
    rcases this with h | h
    · exact (Bool.eq_false_iff.1 h) ((claimsHoldB_iff prog s _ q).2 h1)
    · exact (Bool.eq_false_iff.1 h) ((auxB_iff prog s _ q).2 h3)
  · have := H q ((hcs h q).1 hq)
    by_cases h1 : ClaimsHoldBy (WireHolds prog s) (cl ++ pc) q
    · exact .inr (Bool.eq_false_iff.2 fun h3 ↦ this ⟨h1, (auxB_iff prog s _ q).1 h3⟩)
    · exact .inl (Bool.eq_false_iff.2 fun h ↦ h1 ((claimsHoldB_iff prog s _ q).1 h))

/-- **`OutLanesAt`, decided.** -/
theorem outLanesB_iff (cl : List Verifier.ColumnClaim) (pt : List E) :
    outLanesB s cl (pt.take (s.τ 5)) = true ↔ OutLanesAt s cl pt := by
  simp only [outLanesB, List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.take_take, Nat.min_self, OutLanesAt]
  refine forall_congr' fun l ↦ ⟨fun ⟨c, hc, h1, h2⟩ ↦ ⟨c.value, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨_, hv, rfl, rfl⟩⟩
  rw [← h1, ← h2]
  exact hc

/-- **`pubPhaseSpec`, decided**, over a list source holding the candidates `C`. -/
theorem decides_pubPhase {Dom : List Ev → Prop} (hcs : ListsC cs C) (input : PublicInput)
    (cl : List Verifier.ColumnClaim) (pt : Vector E (leanIsaInstance prog s).τmax)
    (hlayout : pubLayoutHyp prog s (verifierLayout prog s) (toI prog s) (WireHolds prog s))
    {publicInput : Digest} (hinput : digestHalves publicInput = (input.word0, input.word1))
    (hinputD : publicInput = publicInputDigest input)
    (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} :
    Decides Dom (pubPhaseB deployedSegments prog s cs input cl (pt.toList.take (s.τ 5)))
      (Verifier.publicInputPhase (verifierLayout prog s) publicInput)
      (pubPhaseSpec prog s (verifierLayout prog s) C (toI prog s) (WireHolds prog s)
        cl input pt hlayout hinput hstable hcard (εmax := εmax) (T := T)).D := by
  subst hinputD
  unfold pubPhaseSpec pubPhaseSpecWith pubPhaseB
  exact decides_congr (decides_bind' (decides_sampleE fun h₀ r _ ↦ pubPostB_iff hcs _ _ pt _)
    fun _ ↦ decides_ret)

/-- The Keccak reduction, ring switching and the opening, after the claims `cl`. -/
abbrev keccakProg (cl : List Verifier.ColumnClaim) : VerifierProgram Unit :=
  (keccakPhaseClaims (verifierLayout prog s) cl).bind fun r ↦
    (ringSwitch r.2.1 r.2.2).bind fun y ↦ verifyStackedOpening (verifierLayout prog s).stackLog ρ
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
        r.1.map (·.stackClaim (verifierLayout prog s)))

/-- The public input, then `keccakProg`. -/
abbrev pubProg (input : PublicInput) (cl : List Verifier.ColumnClaim) : VerifierProgram Unit :=
  (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind fun pc ↦
    keccakProg (prog := prog) (s := s) (ρ := ρ) (cl ++ pc)

open Classical in
/-- **`pubPartAt`, decided**, from partly shaped histories, over a list source holding `Cs`,
given a decided Keccak reduction. -/
theorem decides_pubPartAt {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hcs : ListsC cs (Cs prog s ρ))
    (input : PublicInput) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 549) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart (prog := prog) (s := s) (ρ := ρ) hw hlb cl' hcl').D) :
    Decides Dom (pubPartB deployedSegments prog s ρ cs input cl (pt.toList.take (s.τ 5)) dK)
      (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubPartAt input hw hlb cl hcl pt).D := by
  unfold pubPartAt pubPartB
  refine decides_dite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_mono decides_dead
  refine decides_mono (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_pubPhase hcs input cl pt _ _ rfl _ _)))) fun pc ↦ ?_)
  exact decides_dite (fun _ ↦ decides_mono (hK _ _ fun _ hd ↦ RetDom.shapedHist hD hd))
    fun _ ↦ decides_mono decides_dead

omit prog s ρ in
theorem vecOf_take_take {n : ℕ} (v : Vector E n) (k : ℕ) :
    (vecOf n (v.toList.take k)).toList.take k = v.toList.take k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, Vector.getElem_toList, vecOf, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]
    simp

/-- On claims with one point on column `113`, the table sumcheck's point is read off them. -/
theorem pubPointOf_eq {cl : List Verifier.ColumnClaim} (h1 : OnePoint113 cl) {pt : List E}
    (hout : OutLanesAt s cl pt) : pubPointOf cl = some (pt.take (s.τ 5)) := by
  obtain ⟨v, hv⟩ := hout 0
  have hex : (cl.find? fun c ↦ decide (c.column = 113)).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, hv, by simp⟩
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hex
  have hm := List.mem_of_find?_eq_some hc₀
  have hcol : c₀.column = 113 := by simpa using List.find?_some hc₀
  rw [pubPointOf, hc₀, Option.map_some]
  exact congrArg some (h1 c₀ hm _ hv hcol rfl)

open Classical in
/-- **The public input after the table sumcheck** (`Spec.exPre` over `pubPartAt`), decided at the
point read off the claims, on claims with one point on column `113`, over a list source holding
`Cs`. -/
theorem decides_exPrePub {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hcs : ListsC cs (Cs prog s ρ))
    (input : PublicInput) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 549) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart (prog := prog) (s := s) (ρ := ρ) hw hlb cl' hcl').D) :
    Decides Dom (restPubB deployedSegments prog s ρ cs input cl dK)
      (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (Spec.exPre fun pt ↦ pubPartAt input hw hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hpre : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB deployedSegments prog s ρ cs input cl (pt.toList.take (s.τ 5)) h₀ = true ↔
      ((OutLanesAt s cl pt.toList ∧ PubPre prog s (verifierLayout prog s) (Cs prog s ρ)
          (toI prog s) (WireHolds prog s) cl input pt h₀) ∧
        StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff, pubPreB_iff hcs,
      stackShapeB_iff hw (hD h₀ hd)]
  unfold Spec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [restPubB, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubPartAt hD hcs input hw hlb cl hcl hex.choose hK h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hpre _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold restPubB
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hpre _).1 h⟩)

end
end Recursion.Doom

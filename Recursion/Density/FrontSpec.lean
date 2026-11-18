/-
  Recursion.Density.FrontSpec

  leanVM's specification of the verifier with the stack's candidates replaced by a family of
  lists, and the stacked opening's WHIR part by a specification that is doomed forever.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Assemble

/-!
# leanVM's specification at a candidate family

leanVM's specification `leanVmSpec` (`LeanVM.Protocol.EndToEnd.Sound`, `Assemble.lean`) reads the
candidates of the stack's word through `Cs prog s ρ`, the decoder's list at level 0's Johnson
threshold. `frontSpec prog input Cl hCl` is the same composition with the candidates at sizes `s`
and rate `ρ` the members of a list `Cl s ρ` (at most `listMax` of them, `hCl`) at every history with
a commitment (`famOf`), and with the stacked opening cut after its batching challenge:

* `Spec.forever`: any program, doomed everywhere, potential `0`, postcondition `True`;
  `Spec.esc_le_V`: leanVM's `Spec.esc_le` for a whole program with any postcondition.
* `batchSpec`: the batching challenge, from a level-0 shape and a finite family `C` of at most
  `listMax` candidates each violating one of the claims, to no candidate of `C` satisfying the
  batched claim, at lead `eBatch J P₀` (`card_batch_family_le`).
* `stackedFront`, `ringFront`, `keccakFront`, `pubFrontAt`, `restFront`, `realFront`,
  `bodyFront`, `veFront`, `frontSpec`: leanVM's `stackedPart`, `ringPart`, `keccakPart`,
  `pubPartAt`, `restSpec`, `realSpec`, `bodySpec`, `veSpec`, `leanVmSpec` at the list's family,
  with the same frames, return invariants and error lemmas. The stack's root creates `HDoom` at
  the oracles of the list (`oraclesOf`), the doom the bus phase starts from.

Its groups escape with probability at most `2^-128` each, like leanVM's.
-/

namespace LeanVM.Protocol.Compile.Spec

open LeanVM.Parameters VerifierProgram

@[expose] public section

variable {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {εmax L : ENNReal}

/-- **Doomed forever**: any program from any precondition, doom everywhere, potential `0`,
postcondition `True`, no follower's allowance. -/
def forever : Spec p Pre (fun _ _ ↦ True) εmax L 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le
  start_D _ _ := trivial
  start_V _ _ := zero_le
  read _ _ _ _ := trivial
  grind _ _ _ := trivial
  commit _ _ _ _ _ := trivial
  sample _ _ := by simp
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := absurd trivial hD
  retEnd _ _ hD := absurd trivial hD
  retDoom _ _ _ := by simp
  post _ _ _ := trivial
  bound _ _ _ _ := by simp

variable {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop}

/-- **The escape probability of a group is at most the potential**, for a whole program with any
postcondition. -/
theorem esc_le_V (S : Spec P (fun _ ↦ False) Post εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_V S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_V S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

end
end LeanVM.Protocol.Compile.Spec

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal NNReal

@[expose] public section

/-! ## The batching challenge at a family -/

/-- The batched claim of `claims` at the challenge `ρ`: weights and values combined with the powers
of `ρ`. -/
def batchedClaim (claims : List StackClaim) (ρ : E) : StackClaim :=
  (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point),
    dot (powers ρ claims.length) (claims.map (·.2)))

open Classical in
/-- **The batching step at a family**: if each of the finitely many stacks of `C` violates one of
the claims, at most `|C|·(J − 1)` challenges let one of them satisfy the batched claim. -/
theorem card_batch_family_le {μ : ℕ} (claims : List StackClaim) (C : Set (Column μ))
    (hfin : C.Finite) (hviol : ∀ q ∈ C, ∃ c ∈ claims, ¬ StackClaim.Holds μ c q) :
    (Finset.univ.filter fun ρ : E ↦ ∃ q ∈ C, StackClaim.Holds μ (batchedClaim claims ρ) q).card ≤
      C.ncard * (claims.length - 1) := by
  let d : Column μ → Fin claims.length → E := fun q k ↦
    (∑ j : Fin (2 ^ μ), claims[k].1 (boolPoint μ j) * ofK (q.values.getD j 0)) - claims[k].2
  have hhold : ∀ ρ q, StackClaim.Holds μ (batchedClaim claims ρ) q ↔
      ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0 := by
    intro ρ q
    simp only [StackClaim.Holds, batchedClaim, dot_powers_map, d]
    exact batch_iff _ _ _ ρ
  rw [Set.ncard_eq_toFinset_card C hfin]
  refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans (Whir.card_filter_exists_le hfin.toFinset
    (fun q (ρ : E) ↦ ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0)
    (N := claims.length - 1) fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset] at hρ ⊢
    obtain ⟨q, hq, hh⟩ := hρ
    exact ⟨q, hq, (hhold ρ q).1 hh⟩
  · obtain ⟨c, hc, hnot⟩ := hviol q (hfin.mem_toFinset.1 hq)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact Whir.card_powerBatch_eq_zero_le (d q) ⟨⟨k, hk⟩, by simp only [d, sub_ne_zero]; exact hnot⟩

/-- Membership in a filter, at the filter's own decidability instance. -/
theorem mem_filter_inst {β : Type} {p : β → Prop} (inst : DecidablePred p) {s : Finset β}
    {a : β} : a ∈ @Finset.filter β p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

open Classical in
/-- **The batching challenge at a family**: from a level-0 shape and a finite family `C` of at
most `listMax` stacks, each violating one of the `J` claims, the challenge leaves the shape and no
stack of `C` satisfying the batched claim, but for at most a fraction `eBatch J P₀` of the
challenges. -/
noncomputable def batchSpec {μ : ℕ} (P₀ : LevelCode) (claims : List StackClaim)
    (C : Set (Column μ)) (hfin : C.Finite) (hC : C.ncard ≤ P₀.listMax) {εmax T : ENNReal} :
    Spec VerifierProgram.sampleChallenge
      (fun h ↦ ShapeOK 0 P₀ laneBits (commits h) ∧
        ∀ q ∈ C, ∃ c ∈ claims, ¬ StackClaim.Holds μ c q)
      (fun ρ h ↦ ShapeOK 0 P₀ laneBits (commits h) ∧
        ∀ q ∈ C, ¬ StackClaim.Holds μ (batchedClaim claims ρ) q)
      εmax (eBatch claims.length P₀ + T) T :=
  Spec.sampleE (eBatch claims.length P₀) fun h₀ hp ↦ by
    have hb := card_batch_family_le claims C hfin hp.2
    rw [eBatch, ENNReal.div_eq_inv_mul]
    refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((Finset.card_le_card fun ρ hρ ↦ ?_).trans
      (hb.trans ?_)))
    · have hρ2 := ((mem_filter_inst _).1 hρ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [commits_sample] at hρ2
      by_contra hno
      exact hρ2 ⟨hp.1, fun q hq hh ↦ hno ⟨q, hq, hh⟩⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ hC

/-! ## The phases at a family -/

section Phases

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}

/-- **The family of a list**: the members of `L` at a history with a commitment. -/
def famOf {β : Type} (L : List β) (h : List Ev) : Set β :=
  {q | ∃ W, firstWord h = some W ∧ q ∈ L}

/-- The family of a list is stable along a run with no commitment. -/
theorem famOf_stable {β : Type} (L : List β) : Stable (famOf L) := by
  intro h₀ l hl
  ext q
  simp only [famOf, Set.mem_ofPred_eq, firstWord, commits_append_hist, hl, List.append_nil]

/-- The family of a list of at most `listMax` stacks has at most `2^12` at every history, at an
admissible shape. -/
theorem famOf_ncard_le (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    {L : List (Column (verifierLayout prog s).stackLog)}
    (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax) (h : List Ev) :
    (famOf L h).ncard ≤ L₀ :=
  ((Set.ncard_le_ncard (fun _ hq ↦ hq.choose_spec.2) (List.finite_toSet L)).trans hL).trans
    (listMax_le hw)

/-- The stacks of a list as oracles of the instance. -/
def oraclesOf (prog : LeanIsaProgram) (s : Sizes)
    (L : List (Column (verifierLayout prog s).stackLog)) :
    Set (∀ i, TheOracle (leanIsaInstance prog s) i) :=
  (fun q ↦ fun _ ↦ toI prog s q) '' {q | q ∈ L}

/-- **The doom the stack's root creates at a list**: no oracle of the list satisfies the leanISA
relation, and the stack's is the only commitment. -/
def FrontCommitPost (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) (ρ : ℕ)
    (L : List (Column (verifierLayout prog s).stackLog)) (_ : Unit) (h : List Ev) : Prop :=
  HDoom (fun _ ↦ oraclesOf prog s L) (Seam.commit (leanIsaInstance prog s)) input h ∧
    StackShape (verifierLayout prog s).stackLog ρ h

/-- The list's violations of the opening's claims, from ring switching's postcondition at the
list's family and the stack's shape. -/
theorem violates_of_ringPost {layout : Verifier.Layout} {L : List (Column layout.stackLog)}
    {cl : List Verifier.ColumnClaim} {r : E × (List E → E)} {R : ℕ} {h : List Ev}
    (hpost : RingPost layout (famOf L) cl r h) (hJ : StackShape layout.stackLog R h) :
    ∀ q ∈ {q | q ∈ L}, ∃ c ∈ ringSwitchClaim layout r.1 r.2 :: cl.map (·.stackClaim layout),
      ¬ StackClaim.Holds layout.stackLog c q := by
  intro q hq
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  exact hpost q ⟨_, firstWord_of_shapeOK hJ, hq⟩
    ⟨fun c hc ↦ hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)),
      hall _ List.mem_cons_self⟩

variable (L : List (Column (verifierLayout prog s).stackLog))

/-- **The stacked opening at a list**, from ring switching's postcondition with a multilinear
ring claim and the stack's shape: the batching challenge (`batchSpec`), then doomed forever. -/
noncomputable def stackedFront
    (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)
    (cl : List Verifier.ColumnClaim) (r : E × (List E → E)) :
    Spec (verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) r.1 r.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (fun h ↦ (RingPost (verifierLayout prog s) (famOf L) cl r h ∧
          IsMultilinearFn (verifierLayout prog s).stackLog
            (ringSwitchClaim (verifierLayout prog s) r.1 r.2).1) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean (eBatch (cl.length + 1) (code₀ (verifierLayout prog s).stackLog ρ))
      0 :=
  Spec.congr (verifyStackedOpening_eq _ _ _).symm
    (((batchSpec (code₀ (verifierLayout prog s).stackLog ρ)
        (ringSwitchClaim (verifierLayout prog s) r.1 r.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))) {q | q ∈ L} (List.finite_toSet L) hL
          (T := 0)).bind fun _ ↦
      Spec.forever).mono
      (fun _ hp ↦ ⟨hp.2, violates_of_ringPost hp.1.1 hp.2⟩) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl)

variable (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **Ring switching, then the stacked opening**, at a family. -/
noncomputable def ringFront (cl : List Verifier.ColumnClaim) (pt sv : List E) :
    Spec ((ringSwitch pt sv).bind fun y ↦ verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (fun h ↦ ((pt.length = s.τ 5 + 6 ∧ sv.length = 64) ∧
          RingPre (verifierLayout prog s) (famOf L) cl (s.τ 5) pt sv h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean
      ((∑ _i ∈ Finset.range 6, (L₀ : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞)) +
        eBatch (cl.length + 1) (code₀ (verifierLayout prog s).stackLog ρ)) 0 :=
  (Spec.frame (Spec.retInv (ringSpec (verifierLayout prog s) (famOf L) cl
      (ringLayoutHyp_verifierLayout prog s) (famOf_stable L) (famOf_ncard_le hw hL)
      (T := eBatch (cl.length + 1) (code₀ (verifierLayout prog s).stackLog ρ))
      pt sv) _ (ringSwitch_ret_multilinear _ pt sv))
    _ (stackShape_keep (movesOK_ringSwitch pt sv) _ _)).bind' fun y ↦ stackedFront L hL cl y

open Classical in
/-- **The Keccak reduction, ring switching and the stacked opening** at a family, for at most
`549` claims. -/
noncomputable def keccakFront (hlb : LayoutBounds (verifierLayout prog s))
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 549) :
    Spec ((keccakPhaseClaims (verifierLayout prog s) cl).bind fun r ↦
        (ringSwitch r.2.1 r.2.2).bind fun y ↦
          verifyStackedOpening (verifierLayout prog s).stackLog ρ
            (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
              r.1.map (·.stackClaim (verifierLayout prog s))))
      (fun h ↦ KeccakPre prog s (famOf L) cl h ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean ((L₀ : ℝ≥0∞) * KeccakGkr.errE 6) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  (Spec.frame (Spec.retInv (keccakPhaseSpec prog s (famOf L) (famOf_stable L)
      (famOf_ncard_le hw hL)
      (T := (∑ _i ∈ Finset.range 6, (L₀ : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞)) +
        eBatch 551 (code₀ (verifierLayout prog s).stackLog ρ))
      (he.2.2.2.2.2.2.2.2.1 551 _ le_rfl (listMax_le hw)) he.2.2.2.2.2.2.2.2.2 cl)
      (fun r ↦ r.1.length ≤ cl.length + 1) (retOK_keccakPhase _ cl))
    _ (stackShape_keep (movesOK_keccakPhase _ cl) _ _)).bind' fun r ↦
    if hr : r.1.length ≤ 550 then
      (ringFront L hw hL r.1 r.2.1 r.2.2).mono (fun _ hp ↦ ⟨hp.1.1, hp.2⟩) (fun _ _ h ↦ h)
        le_rfl (add_le_add le_rfl (eBatch_le_of_le _ (by omega))) le_rfl
    else Spec.dead.mono (fun _ hp ↦ hr (by have := hp.1.2; omega)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl

open Classical in
/-- **The public input at the table sumcheck's point `pt`, then the Keccak reduction, ring
switching and the opening**, at a family, after at most `545` claims of the table phase. -/
noncomputable def pubFrontAt (input : PublicInput) (hlb : LayoutBounds (verifierLayout prog s))
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 545)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦
        (keccakPhaseClaims (verifierLayout prog s) (cl ++ pc)).bind fun r ↦
        (ringSwitch r.2.1 r.2.2).bind fun y ↦
          verifyStackedOpening (verifierLayout prog s).stackLog ρ
            (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
              r.1.map (·.stackClaim (verifierLayout prog s))))
      (fun h ↦ (OutLanesAt s cl pt.toList ∧
          PubPre prog s (verifierLayout prog s) (famOf L) (toI prog s) (WireHolds prog s) cl
            input pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean ((L₀ : ℝ≥0∞) * ((overE 7 : ℝ≥0) : ℝ≥0∞)) 0 :=
  if hout : OutLanesAt s cl pt.toList then
    (((Spec.frame (Spec.retInv (pubPhaseSpec prog s (verifierLayout prog s) (famOf L)
        (toI prog s) (WireHolds prog s) cl input pt (pubLayoutHyp_verifierLayout prog s)
        (EndToEnd.Complete.digestScalars_publicDigest input) (famOf_stable L)
        (famOf_ncard_le hw hL) (T := (L₀ : ℝ≥0∞) * KeccakGkr.errE 6))
        (fun pc ↦ pc.length ≤ 3) (retOK_publicInputPhase _ _))
      _ (stackShape_keep (movesOK_publicInputPhase _ _) _ _)).mono
      (Pre' := fun h ↦ (OutLanesAt s cl pt.toList ∧
          PubPre prog s (verifierLayout prog s) (famOf L) (toI prog s) (WireHolds prog s) cl
            input pt h) ∧ StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 3 then
        (keccakFront L hw hL hlb (cl ++ pc) (by rw [List.length_append]; omega)).mono
          (fun _ hp ↦ ⟨⟨pt, fun l ↦ (hout l).imp fun _ hv ↦ List.mem_append_left _ hv,
            hp.1.1⟩, hp.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hpc hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (pubLead_le L₀) le_rfl
  else Spec.dead.mono (fun _ hp ↦ hout hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The oracles of a list are finite and at most `2^12`. -/
theorem oraclesOf_bound (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax) :
    (oraclesOf prog s L).Finite ∧ (oraclesOf prog s L).ncard ≤ L₀ :=
  ⟨(List.finite_toSet L).image _,
    (Set.ncard_image_le (List.finite_toSet L)).trans (hL.trans (listMax_le hw))⟩

open Classical in
/-- **Everything after the stack's root** at a family: the bus and the table sumcheck, from the
root's doom, then, at the table sumcheck's point, the public input, the Keccak reduction, ring
switching and the opening. -/
noncomputable def restFront (input : PublicInput) (hlb : LayoutBounds (verifierLayout prog s)) :
    Spec ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind fun pc ↦
        (keccakPhaseClaims (verifierLayout prog s) (cl ++ pc)).bind fun r ↦
        (ringSwitch r.2.1 r.2.2).bind fun y ↦
          verifyStackedOpening (verifierLayout prog s).stackLog ρ
            (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
              r.1.map (·.stackClaim (verifierLayout prog s))))
      (fun h ↦ FrontCommitPost prog input s ρ L () h)
      (fun _ _ ↦ True) εLean (abError (leanIsaInstance prog s) L₀ + 0) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  Spec.congr (VerifierProgram.bind_assoc _ _ _) <|
    ((Spec.frame (Spec.retInv (busTableSpec_leanIsa prog s input
        (fun _ ↦ oraclesOf prog s L) (fun _ ↦ (oraclesOf_bound L hw hL).1)
        (fun _ ↦ (oraclesOf_bound L hw hL).2) he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1
        he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 (he.2.2.2.2.2.2.2.1 _))
        (fun cl ↦ cl.length ≤ 545) (retOK_busTable _))
      _ (stackShape_keep (movesOK_busTable _) _ _)).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.length ≤ 545 then
        (Spec.exPre fun pt ↦ pubFrontAt L hw hL input hlb cl hcl pt).mono
          (fun h hp ↦ by
            obtain ⟨pt, hout, hpre⟩ := tablePost_pubPre prog s (fun _ ↦ oraclesOf prog s L) input
              (famOf L) (fun _ q ⟨_, _, hq⟩ _ _ ↦ ⟨q, hq, rfl⟩) cl h hp.1.1
            exact ⟨pt, ⟨hout, hpre⟩, hp.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **`verify_execution` after the announced sizes** at a family, at good sizes: the stack's
root, then `restFront`. -/
noncomputable def realFront (input : PublicInput) (hlb : LayoutBounds (verifierLayout prog s)) :
    Spec (veBody (publicInputDigest input) (verifierLayout prog s) ρ) (fun _ ↦ False)
      (fun _ _ ↦ True) εLean 0 0 :=
  (commitSpec (FrontCommitPost prog input s ρ L)
      (verifierLayout prog s).stackLog ρ
      (phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
        (B_leanIsa_le prog s)).1).bind' fun _ ↦
    restFront L hw hL input hlb

end Phases

/-! ## The whole program -/

section Whole

variable (prog : LeanIsaProgram) (input : PublicInput)
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  (hCl : ∀ s ρ, Whir.Admissible (verifierLayout prog s).stackLog ρ →
    {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- At good sizes the stack has an admissible shape. -/
theorem admissible_of_good {a : Verifier.Layout × ℕ} {s : Sizes} (h : Good prog a s) :
    Whir.Admissible (verifierLayout prog s).stackLog a.2 := by
  rw [← h.1]; exact h.2.2.1

/-- At good sizes the verifier's layout is within its bounds. -/
theorem layoutBounds_of_good {a : Verifier.Layout × ℕ} {s : Sizes} (h : Good prog a s) :
    LayoutBounds (verifierLayout prog s) := by
  rw [← h.1]; exact h.2.2.2

open Classical in
/-- `verify_execution` after the announced value `a` at the family `Cl`: `realFront` at good
sizes, dead otherwise. -/
noncomputable def bodyFront (a : Verifier.Layout × ℕ) :
    Spec (veBody (publicInputDigest input) a.1 a.2) (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0 :=
  if h : ∃ s, Good prog a s then
    (realFront (prog := prog) (s := h.choose) (ρ := a.2) (Cl h.choose a.2)
      (admissible_of_good prog h.choose_spec) (hCl _ _ (admissible_of_good prog h.choose_spec))
      input
      (layoutBounds_of_good prog h.choose_spec)).congr (by rw [h.choose_spec.1])
  else Spec.dead

/-- **`verify_execution` at the family `Cl`.** -/
noncomputable def veFront :
    Spec (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
        (publicInputDigest input)) (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0 :=
  (readSizesSpec (bytecodeWords prog) (fun _ _ ↦ False)).bind' (bodyFront prog input Cl hCl)

/-- **leanVM's specification at the candidate family `Cl`**: the verifier program from no doom,
the candidates of the stack at sizes `s` and rate `ρ` the members of `Cl s ρ`, doomed forever
after the stacked opening's batching challenge, every group's escape at most `2^-128`
(discounted by its proof of work), lead `0`; irreducible, so that elaboration does not reduce
the transport. -/
@[irreducible] noncomputable def frontSpec :
    Spec (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (fun _ ↦ False)
      (fun _ _ ↦ True) εLean 0 0 :=
  ((veFront prog input Cl hCl).bind' fun _ ↦ Spec.ret (Post := fun _ _ ↦ True) true).congr
    (leanVmProgram_eq _ _).symm

end Whole

end
end Recursion.Density

/-
  Recursion.Seg.KeccakSpec

  The Keccak reduction at two segment functions as a group specification: leanVM's start of the
  reduction with the two segments' outputs read through the segment functions, and from the first
  product read on leanVM's reduction.
-/

module

public import Recursion.Seg.PubSpec
public import Recursion.Seg.GroupSpec
public import Recursion.Seg.Local

/-!
# The Keccak reduction at two segment functions

leanVM's start of the Keccak reduction (`Keccak/Start.lean`, `Keccak/Gkr.lean`) at segment
functions `σ`: the mismatch table of the two segments' outputs (`Seg.startDelta σ`), the claims it
tests (`outClaimsTrueSeg`, `midAgreeSeg`), and the first claim on the states twelve rounds into
each segment (`Seg.endStates σ`). The proofs are leanVM's with the twelve rounds of each segment
replaced by the segment functions: they read a segment's output only as a state at each step.

* `claims_of_zeroOn`, `zeroOn_of_first`, `firstClaim_sum_states`;
* `gkrSpec σ`: the segment and lane challenges, `committed`, then leanVM's `midSpec` from the first
  product read on (`GroupSpec.ofMove`), as a group specification, which has no rule for prover
  moves;
* `laneHolds_iff`, `auxAt_iff_midAgree`, `gkrPre_of_keccakPre`, `keccakPhaseSpec σ`: the Keccak
  phase from the doom after the public input at `σ`, leanVM's `keccakPhaseSpec`.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa Finset CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

variable (σ : Segments)

/-! ## The mismatch table and the first claim -/

section Start

variable (h : ℕ)

/-- **The output-lane claims at `σ`**: lane `l` of segment `1` of the committed middle state, at
`inst` (`outClaimsTrueMid`). -/
def outClaimsTrueSeg (col : ℕ → K) (inst output : List E) : Prop :=
  ∀ l < 25, stepMle h inst (fun x ↦ laneWord (σ 1 (inState h col 1 x)) l) = output.getD l 0

/-- **Segment `0` of the input and the committed middle state agree at `inst`**, at `σ`
(`midAgree`). -/
def midAgreeSeg (col : ℕ → K) (inst : List E) : Prop :=
  ∀ l < 25, stepMle h inst (fun x ↦ laneWord (σ 0 (inState h col 0 x)) l) =
    stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + l)))

/-- A zero mismatch table at `σ`: the claims at `σ` hold (`claims_of_zeroOn`). -/
theorem claims_of_zeroOn (col : ℕ → K) (inst output : List E)
    (hz : ZeroOn (startDelta σ h col inst output) [] 6) :
    outClaimsTrueSeg σ h col inst output ∧ midAgreeSeg σ h col inst := by
  rw [zeroOn_nil] at hz
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have := hz (1 + 2 * l) (by omega)
    have e1 : (1 + 2 * l) / 2 = l := by omega
    have e2 : (1 + 2 * l) % 2 = 1 := by omega
    rw [startDelta, e1, e2, ite_eq_left hl, ite_eq_right (by norm_num)] at this
    exact add_eq_zero_iff_E.1 this
  · have := hz (2 * l) (by omega)
    have e1 : 2 * l / 2 = l := by omega
    have e2 : 2 * l % 2 = 0 := by omega
    rw [startDelta, e1, e2, ite_eq_left hl, ite_eq_left rfl] at this
    exact add_eq_zero_iff_E.1 this

/-- **The first claim on states given step by step** (`firstClaim_sum`): the lanes of the two
segments' outputs `G 0`, `G 1`, combined. -/
theorem firstClaim_sum_states (P : ℕ) (hP : h = P + 4) (G : ℕ → ℕ → KeccakState)
    {inst segment lanesPt : List E} (hi : inst.length = h) (hl : lanesPt.length = 5)
    (output : List E) (committed : E) :
    claimSum (fun m x j ↦ sbit (G m x) j) P
        (firstClaim inst segment lanesPt output committed).point
        (firstClaim inst segment lanesPt output committed).mu
        (firstClaim inst segment lanesPt output committed).weights =
      ∑ m ∈ range 2, eqAt segment m * ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (G m x) l) := by
  subst hP
  have ha : (inst.take 4).length = 4 := by simp [hi]
  have hb : (inst.drop 4).length = P := by simp [hi]
  simp only [firstClaim, claimSum, stAt]
  have hmu : ∀ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 = eqAt (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernel_getD, ha, ite_eq_left (show i < 2 ^ 4 by
        have := Finset.mem_range.1 hi'; simpa using this)]
  have e : ∀ z, ∑ i ∈ range 16, (eqKernel (inst.take 4)).getD i 0 * ∑ j ∈ range 1600,
      (firstWeights lanesPt).getD j 0 * bitE (sbit (G (z / 2 ^ P) (i + 16 * (z % 2 ^ P))) j) =
      ∑ i ∈ range 16, eqAt (inst.take 4) i * (fun m x ↦ ∑ l ∈ range 25, eqAt lanesPt l *
        ofK (laneWord (G m x) l)) (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hmu i hi']
    exact congrArg _ (sum_firstWeights hl _)
  simp only [e]
  rw [sum_split ha hb (fun m x ↦ ∑ l ∈ range 25, eqAt lanesPt l *
    ofK (laneWord (G m x) l)), List.take_append_drop]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  simp only [stepMle, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

theorem segEnd_zero (col : ℕ → K) (x : ℕ) : segEnd σ h col 0 x = σ 0 (inState h col 0 x) := rfl

theorem segEnd_one (col : ℕ → K) (x : ℕ) : segEnd σ h col 1 x = σ 1 (inState h col 1 x) := rfl

/-- **After `committed`**, at `σ` (`zeroOn_of_first`): an open value and a true first claim on the
states twelve rounds into each segment at `σ` leave the mismatch table's extension zero. -/
theorem zeroOn_of_first (P : ℕ) (hP : h = P + 4) (col : ℕ → K)
    {inst segment lanesPt output : List E} (hi : inst.length = h) (hs : segment.length = 1)
    (hl : lanesPt.length = 5) (ho : output.length = 25) (committed : E)
    (hopen : OpenTrue h col inst segment lanesPt committed)
    (htrue : ClaimTrue (endStates σ h col) P (firstClaim inst segment lanesPt output committed)) :
    ZeroOn (startDelta σ h col inst output) (segment ++ lanesPt) 6 := by
  rw [zeroOn_full _ (by simp [hs, hl])]
  rw [ClaimTrue, show endStates σ h col = fun m x j ↦ sbit (segEnd σ h col m x) j from rfl,
    firstClaim_sum_states h P hP (segEnd σ h col) hi hl] at htrue
  have hdot : dot ((eqKernel lanesPt).take 25) output =
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 := by
    rw [dot_eq _ _ (by simp [eqKernel_length, hl, ho])]
    simp only [List.length_take, eqKernel_length, hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, eqKernel_getD, hl, ite_eq_left (by omega)]
  have hseg : (eqKernel segment).getD (keccakSegments - 1) 0 = eqAt segment 1 := by
    rw [eqKernel_getD, hs]; rfl
  change committed + (eqKernel segment).getD (keccakSegments - 1) 0 *
    dot ((eqKernel lanesPt).take 25) output = _ at htrue
  rw [hseg, hdot] at htrue
  have hsplit : ∑ w ∈ range (2 ^ 6), eqAt (segment ++ lanesPt) w *
      startDelta σ h col inst output w =
      ∑ m ∈ range 2, eqAt segment m * ∑ l ∈ range 32, eqAt lanesPt l *
        startDelta σ h col inst output (2 * l + m) := by
    rw [show 2 ^ 6 = 32 * 2 from rfl, sum_range_mul 32 2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (2 * l + m) / 2 = l := by omega
    rw [eqAt_append, hs, eqAt_mod segment, hs, pow_one, e1,
      show (2 * l + m) % 2 = m by omega]
    ring
  have hzero : ∀ m < 2, ∑ x ∈ range 7, eqAt lanesPt (25 + x) *
      startDelta σ h col inst output (2 * (25 + x) + m) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun x _ ↦ by
      rw [startDelta, ite_eq_right (by omega), mul_zero]
  have hm0 : ∑ l ∈ range 32, eqAt lanesPt l * startDelta σ h col inst output (2 * l + 0) =
      ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (σ 0 (inState h col 0 x)) l) +
      ∑ l ∈ range 25, eqAt lanesPt l * midMle h col inst l := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 0 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDelta, ite_eq_left (by omega), ite_eq_left (by omega),
      show (2 * l + 0) / 2 = l by omega, mul_add]
  have hm1 : ∑ l ∈ range 32, eqAt lanesPt l * startDelta σ h col inst output (2 * l + 1) =
      ∑ l ∈ range 25, eqAt lanesPt l *
        stepMle h inst (fun x ↦ laneWord (σ 1 (inState h col 1 x)) l) +
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 := by
    rw [show 32 = 25 + 7 from rfl, Finset.sum_range_add, hzero 1 (by norm_num), add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'' := Finset.mem_range.1 hl'
    rw [startDelta, ite_eq_left (by omega), ite_eq_right (by omega),
      show (2 * l + 1) / 2 = l by omega, mul_add]
  rw [hsplit, Finset.sum_range_succ (n := 1), Finset.sum_range_succ (n := 0),
    Finset.sum_range_zero, zero_add, hm0, hm1]
  rw [Finset.sum_range_succ (n := 1), Finset.sum_range_succ (n := 0), Finset.sum_range_zero,
    zero_add] at htrue
  simp only [segEnd_zero, segEnd_one] at htrue
  rw [OpenTrue] at hopen
  linear_combination (-1 : E) * htrue + (-1 : E) * hopen +
    (CharTwo.two_eq_zero (R := E)) * (eqAt segment 1 *
      ∑ l ∈ range 25, eqAt lanesPt l * output.getD l 0 + committed)

end Start

/-! ## The reduction -/

section Gkr

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ENNReal}

/-- The alive predicate after `committed` at `σ` (`AliveC`). -/
def AliveC (qk : β → ℕ → K) (R : β → Prop) (P : ℕ) (inst segment lanesPt output : List E)
    (committed : E) (q : β) : Prop :=
  ClaimTrue (endStates σ (P + 4) (qk q)) P (firstClaim inst segment lanesPt output committed) ∧
    (OpenTrue (P + 4) (qk q) inst segment lanesPt committed ∧ R q)

/-- After `committed`, the reduction's first node is the read of the first product scalar. -/
theorem midProg_move (P : ℕ) (inst segment lanesPt output : List E) (committed : E) :
    ∃ q, (keccakLayers (P + 4) (List.range keccakDepth)
        (firstClaim inst segment lanesPt output committed) >>= fun claim ↦
      keccakOpen (P + 4) (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
        committed >>= fun x ↦
      VerifierProgram.readScalar >>= fun word ↦
      VerifierProgram.require (x.2.1.headD 0 * word = x.2.2) >>= fun _ ↦
      inputTail (P + 4) claim
        [(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ : ColumnClaim)]).after [] = some q ∧
      q.IsMove :=
  ⟨_, rfl, trivial⟩

open Classical in
/-- **The Keccak reduction at `σ`** as a group specification (`KeccakGkr.gkrSpec`): the segment
and lane challenges test the mismatch table at `σ`, `committed` the first claim on the states
twelve rounds into each segment at `σ`, and from the first product read on the doom is leanVM's
(`midSpec`). Lead `L₀·6/|E|`. -/
noncomputable def gkrSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) {inst output : List E} (hi : inst.length = P + 4)
    (ho : output.length = 25) (hT : T ≤ εmax) (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) :
    GroupSpec (verifyKeccak (P + 4) inst output)
      (Doomed C (fun q ↦ outClaimsTrueSeg σ (P + 4) (qk q) inst output ∧
        midAgreeSeg σ (P + 4) (qk q) inst ∧ R q))
      (KeccakPost qk R P C) εmax ((L₀ : ℝ≥0∞) * errE 6) T :=
  have h0 : (0 : ℝ≥0∞) ≤ εmax := zero_le
  let δ := fun q ↦ startDelta σ (P + 4) (qk q) inst output
  GroupSpec.congr (verifyKeccak_eq (P + 4) inst output).symm <|
  GroupSpec.congr (by rw [gkrProg, keccakSegmentBits_eq]; rfl) <|
  ((doomSampleN (εmax := εmax) hst hcard (fun acc q ↦ ZeroOn (δ q) ([] ++ acc) 6 ∧ R q)
    (ztE 6) (fun acc q hq ↦ zt_escape δ R [] (by simp) acc q hq) 1 []).toGroup.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦ by
      obtain ⟨h1, h2⟩ := claims_of_zeroOn σ (P + 4) (qk q) inst output (by simpa using hz)
      exact ⟨h1, h2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (lead_eq L₀)) le_rfl).bind' fun segment ↦
  if hs : segment.length = 1 then
    ((doomSampleN (εmax := εmax) hst hcard (fun acc q ↦ ZeroOn (δ q) (segment ++ acc) 6 ∧ R q)
      (ztE 5) (fun acc q hq ↦ zt_escape δ R segment (by rw [hs]) acc q hq) 5 []).toGroup.mono
      (fun _ (hd : segment.length = 1 ∧ _) ↦ by simpa using hd.2) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl).bind' fun lanesPt ↦
    if hl : lanesPt.length = 5 then
      (Spec.readE (Pre := fun h ↦ lanesPt.length = 5 ∧
          Doomed C (fun q ↦ ZeroOn (δ q) (segment ++ ([] ++ lanesPt)) 6 ∧ R q) h)
        (Post := fun c h ↦ Doomed C (AliveC σ qk R P inst segment lanesPt output c) h)
        (fun h₀ c hd ↦ (Doomed.append hst rfl).mpr (Doomed.mono hd.2 fun q ⟨htrue, hopen, hR⟩ ↦
          ⟨by
            rw [List.nil_append]
            exact zeroOn_of_first σ (P + 4) P rfl (qk q) hi hs hl ho c hopen htrue, hR⟩))
        h0).toGroup.bind' fun committed ↦
      GroupSpec.ofMove (midSpec hst hcard R qk P output hi hs hl committed hT h46)
        (midProg_move P inst segment lanesPt output committed)
    else (Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).toGroup
  else (Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).toGroup

end Gkr

/-! ## The Keccak phase -/

section Phase

variable (prog : LeanIsaProgram) (s : Sizes)

/-- Cell `x` of output lane `l` of a candidate's columns at `σ` is lane `l` of segment `1` at `σ`
of the committed middle state (`outCol_getD`). -/
theorem colAt_outCol_getD (q : Column (verifierLayout prog s).stackLog) (l : Fin 25) {x : ℕ}
    (hx : x < 2 ^ s.τ 5) :
    (colAt σ prog s (toI prog s q) (outCol l)).values.getD x 0 =
      laneWord (σ 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) l := by
  have ho : IsOut (outCol l) := ⟨rfl, by simp [outCol], by simp [outCol]; omega⟩
  have hk : kappa prog s (outCol l) = s.τ 5 := kappa_of_isLane prog s ⟨ho.1, by
    have := ho.2.1; omega, ho.2.2⟩
  unfold colAt derived
  simp only [dite_eq_left ho, Option.elim]
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (by rw [Vector.size_toArray]; show x < 2 ^ kappa prog s (outCol l); rw [hk]; exact hx),
    Option.getD_some]
  simp only [outColumn, Vector.getElem_toArray, Vector.getElem_ofFn]
  rw [midState_eq]
  have e1 : (outCol l).2.val - 40 = l.val := by simp [outCol]
  exact congrArg (fun i ↦ K.ofLane (Keccak.lane
    (σ 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) i)) e1

/-- **A lane's claim at `σ` is the Keccak reduction's output claim at `σ`** (`laneHolds_iff`). -/
theorem laneHolds_iff (q : Column (verifierLayout prog s).stackLog) (l : Fin 25) (inst : List E)
    (hi : inst.length = s.τ 5) (v : E) :
    WireHolds σ prog s ⟨113 + l.val, inst, v⟩ q ↔
      stepMle (s.τ 5) inst (fun x ↦ laneWord (σ 1
        (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) l) = v := by
  have hm : 113 + l.val ∈ keccakOutputColumns := by
    rw [keccakOutputColumns_eq]
    exact List.mem_map.2 ⟨l.val, List.mem_range.2 l.isLt, rfl⟩
  have hlv : (113 + l.val - 113) % 25 = l.val := by omega
  unfold WireHolds
  rw [ite_eq_left hm]
  have key : ∀ hl0 : inst.length = s.τ 5,
      eval₂Mle (colAt σ prog s (toI prog s q)
          (outCol ⟨(113 + l.val - 113) % 25, Nat.mod_lt _ (by norm_num)⟩)).values (algebraMap K E)
        (⟨inst.toArray, by simpa using hl0⟩ : Vector E (s.τ 5)) =
      stepMle (s.τ 5) inst (fun x ↦ laneWord (σ 1
        (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) l) := by
    intro hl0
    refine (eval₂Mle_eq_sum_eqAt (n := s.τ 5) (colAt σ prog s (toI prog s q)
      (outCol ⟨(113 + l.val - 113) % 25, Nat.mod_lt _ (by norm_num)⟩)).values
      ⟨inst.toArray, by simpa using hl0⟩).trans ?_
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h1 := colAt_outCol_getD σ prog s q ⟨(113 + l.val - 113) % 25, Nat.mod_lt _ (by norm_num)⟩
      (Finset.mem_range.1 hx)
    have e2 : laneWord (σ 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x))
        ((⟨(113 + l.val - 113) % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) : ℕ) =
        laneWord (σ 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) l.val := by
      rw [show ((⟨(113 + l.val - 113) % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) : ℕ) =
        (113 + l.val - 113) % 25 from rfl, hlv]
    exact congrArg₂ (· * ·) (by simp) (congrArg ofK (h1.trans e2))
  exact ⟨fun ⟨hl0, h⟩ ↦ (key hl0).symm.trans h, fun h ↦ ⟨hi, (key hi).trans h⟩⟩

/-- The region's difference at `σ` at step `w` of a candidate, in the Keccak reduction's terms
(`delta_eq`). -/
theorem delta_eq (q : Column (verifierLayout prog s).stackLog) (l : Fin 25) {w : ℕ}
    (hw : w < 2 ^ s.τ 5) :
    delta σ (keccakRegion prog s) ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) l w =
      ofK (laneWord (σ 0 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 w)) l) -
        ofK (qkOf (verifierLayout prog s) q (w + 2 ^ s.τ 5 * (25 + l.val))) := by
  unfold delta
  rw [dite_eq_left (show w < 2 ^ (keccakRegion prog s).logSteps from hw)]
  have h0 := state_eq_inState prog s q 0 (by norm_num) ⟨w, hw⟩
  have h1 := word_eq_qkOf prog s q (25 + l.val) (by omega) ⟨w, hw⟩
  simp only [Nat.mul_zero] at h0
  refine congrArg₂ (fun a b ↦ ofK a - ofK b) ?_ ?_
  · exact congrArg (fun S ↦ stateLanes (σ 0 S) l) h0
  · exact h1

/-- **The Keccak predicate at `σ` at the table point is `midAgreeSeg`** (`auxAt_iff_midAgree`). -/
theorem auxAt_iff_midAgree (q : Column (verifierLayout prog s).stackLog) (pt : List E)
    (hpt : s.τ 5 ≤ pt.length) (hτ : s.τ 5 ≤ (leanIsaInstance prog s).τmax) :
    auxAt σ (inst prog s) pt (toI prog s q) ↔
      midAgreeSeg σ (s.τ 5) (qkOf (verifierLayout prog s) q) (pt.take (s.τ 5)) := by
  have hmin : min (keccakRegion prog s).logSteps (inst prog s).τmax = s.τ 5 :=
    min_eq_left hτ
  have hlen : (pt.take (s.τ 5)).length = s.τ 5 := by simp [hpt]
  show (∀ r ∈ some (keccakRegion prog s), _) ↔ _
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  rw [hmin]
  unfold HoldsOn midAgreeSeg
  constructor
  · intro h l hl
    have hz := (KeccakZero.zeroOnHi_full _ hlen).mp (h ⟨l, hl⟩)
    unfold stepMle
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun w hw ↦ ?_) hz
    rw [keccakZero_eqAt, delta_eq σ prog s q ⟨l, hl⟩ (Finset.mem_range.1 hw), mul_sub]
  · intro h l
    refine (KeccakZero.zeroOnHi_full _ hlen).mpr ?_
    have hz := h l.val l.isLt
    unfold stepMle at hz
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hz
    refine Eq.trans (Finset.sum_congr rfl fun w hw ↦ ?_) hz
    rw [keccakZero_eqAt, delta_eq σ prog s q l (Finset.mem_range.1 hw), mul_sub]

variable (C : List Ev → Set (Column (verifierLayout prog s).stackLog))

/-- **The Keccak phase's precondition at `σ`** (`KeccakPre`). -/
def KeccakPre (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∃ pt : Vector E (leanIsaInstance prog s).τmax, OutLanesAt s claims pt.toList ∧
    Doomed C (fun q ↦ ClaimsHoldBy (WireHolds σ prog s) claims q ∧
      auxAt σ (inst prog s) pt.toList (toI prog s q)) h

/-- **The doom carried in at `σ` is the reduction's precondition at `σ`**
(`gkrPre_of_keccakPre`). -/
theorem gkrPre_of_keccakPre {claims : List Verifier.ColumnClaim} {h : List Ev}
    (hpre : KeccakPre σ prog s C claims h) (hok : LanesOk claims) :
    Doomed C (fun q ↦ outClaimsTrueSeg σ (s.τ 5) (qkOf (verifierLayout prog s) q)
        ((lanesOf claims).headD default).point ((lanesOf claims).map (·.value)) ∧
      midAgreeSeg σ (s.τ 5) (qkOf (verifierLayout prog s) q)
        ((lanesOf claims).headD default).point ∧
      ColumnClaimsHold (verifierLayout prog s)
        (claims.filter fun c ↦ c.column ∉ keccakOutputColumns) q) h := by
  obtain ⟨pt, hout, hdoom⟩ := hpre
  have hinst := inst_eq s hok hout
  have hτ : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
    (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  have hptl : s.τ 5 ≤ pt.toList.length := by simpa using hτ
  have hil : ((lanesOf claims).headD default).point.length = s.τ 5 := by
    rw [hinst]; simpa using hτ
  intro q hq ⟨hmid, hagree, hR⟩
  refine hdoom q hq ⟨fun c hc ↦ ?_, ?_⟩
  · by_cases hm : c.column ∈ keccakOutputColumns
    · have hcl : c ∈ lanesOf claims := List.mem_filter.mpr ⟨hc, by simpa using hm⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
      have hi25 : i < 25 := by rw [length_lanesOf hok] at hi; exact hi
      have hcol := column_lanesOf hok i hi
      have hpt := hok.2 _ hcl
      have hval : ((lanesOf claims).map (·.value)).getD i 0 = ((lanesOf claims)[i]).value := by
        simp [hi]
      have e : (lanesOf claims)[i] = ⟨113 + (⟨i, hi25⟩ : Fin 25).val,
          ((lanesOf claims).headD default).point, ((lanesOf claims)[i]).value⟩ := by
        rw [← hcol, ← hpt]
      rw [e, laneHolds_iff σ prog s q ⟨i, hi25⟩ _ hil]
      exact (hmid i hi25).trans hval
    · rw [wireHolds_off σ prog s hm, wireHolds_of_not_mem prog s hm]
      exact hR c (List.mem_filter.mpr ⟨hc, by simpa using hm⟩)
  · rw [auxAt_iff_midAgree σ prog s q pt.toList hptl hτ, ← hinst]
    exact hagree

open Classical in
/-- **The Keccak phase at `σ`** as a group specification (`keccakPhaseSpec`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) {L₀ : ℕ} (hcard : ∀ h, (C h).ncard ≤ L₀)
    {εmax T : ℝ≥0∞} (hT : T ≤ εmax) (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax)
    (claims : List Verifier.ColumnClaim) :
    GroupSpec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre σ prog s C claims)
      (KeccakOut prog s C) εmax ((L₀ : ℝ≥0∞) * errE 6) T :=
  haveI := finite_column (verifierLayout prog s).stackLog
  have hP : s.τ 5 - 4 + 4 = s.τ 5 := by
    have := s.minSteps_le
    simp only [keccakMinStepsLog] at this
    omega
  have hτ : (verifierLayout prog s).tableLogHeights.getD opKeccak 0 = s.τ 5 - 4 + 4 := by
    rw [tableLogHeights_keccak, hP]
  let inst := ((lanesOf claims).headD default).point
  let output := (lanesOf claims).map (·.value)
  let claims' := claims.filter fun c ↦ c.column ∉ keccakOutputColumns
  let qk := qkOf (verifierLayout prog s)
  let R := fun q ↦ ColumnClaimsHold (verifierLayout prog s) claims' q
  GroupSpec.congr (keccakPhase_eq _ claims).symm <|
  (Spec.require (Post := fun _ h ↦ LanesOk claims ∧ KeccakPre σ prog s C claims h)
      (fun _ hp hc ↦ ⟨hc, hp⟩)).toGroup.bind' fun _ ↦
  if hi : inst.length = s.τ 5 - 4 + 4 then
    if ho : output.length = 25 then
      GroupSpec.congr (by rw [hτ]; rfl) <|
      ((GroupSpec.retInv ((gkrSpec σ hst hcard R qk (s.τ 5 - 4) hi ho hT h46).mono
          (Pre' := fun h ↦ LanesOk claims ∧ KeccakPre σ prog s C claims h)
          (fun h hp ↦ by rw [hP]; exact gkrPre_of_keccakPre σ prog s C hp.2 hp.1)
          (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl)
        (fun r ↦ (∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = inst.length + 6) ∧
          r.2.1.length = inst.length + 6 ∧ r.2.2.length = 64)
        (fun l r hl ↦ ⟨retOK_verifyKeccak _ _ _ (by omega) l r hl,
          retOK_verifyKeccak_point _ _ _ (by omega) hi l r hl⟩)).bind' fun r ↦
        ((Spec.ret (Post := KeccakOut prog s C) (claims' ++ r.1, r.2.1, r.2.2)).mono
          (fun h ⟨hpost, hshape, hpl, hsl⟩ ↦ by
            rw [hi, hP] at hpl hshape
            refine ⟨⟨hpl, hsl⟩, fun q hq ⟨hcl, hsq⟩ ↦ hpost q hq ⟨fun c hc ↦ ?_, ?_, ?_⟩⟩
            · obtain ⟨hcc, hcp⟩ := hshape c hc
              rw [hP]
              refine ⟨hcc, hcp, ?_⟩
              exact (qkHolds_iff prog s q c hcc hcp).mp
                (hcl c (List.mem_append_right _ hc))
            · rw [hP]; exact hsq
            · exact fun c hc ↦ hcl c (List.mem_append_left _ hc))
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup)
    else (specOfFalse fun _ hp ↦ ho (by simp [output, length_lanesOf hp.1])).toGroup
  else (specOfFalse fun _ hp ↦ by
    obtain ⟨pt, hout, -⟩ := hp.2
    have hτ' : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
      (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
    refine hi ?_
    rw [hP]
    show ((lanesOf claims).headD default).point.length = s.τ 5
    rw [inst_eq s hp.1 hout]
    simpa using hτ').toGroup

end Phase

end
end Recursion.Seg

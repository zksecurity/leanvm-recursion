/-
  Recursion.Seg.Local

  Each test of the doom at two segment functions reads them, on a candidate, only at the
  candidate's rows.
-/

module

public import RecursionStatement.Seg.Keys
public import Recursion.Seg.Form

/-!
# The tests read the segments on the candidate's rows

`view prog s σ q` is what the segment functions give on the rows of the candidate `q`: segment `m`
at the state the candidate's `q_keccak` holds in slots `25m … 25m + 24` at step `x`, for `m < 2` and
`x < 2^τ_KECCAK`. Two segment functions have the same view of `q` exactly when they agree at the
candidate's keys (`view_eq_iff`). Every test the doom makes of a candidate depends on the segment
functions only through its view (`Local`): the columns with the derived output lanes
(`colAt_congr`), the Keccak predicate of the region and its zero tests (`aux_congr`,
`auxAt_congr`, `auxStage_congr`), the relations of the stack's root, the bus phase and the table
sumcheck, the claims of the program, and the start of the Keccak reduction. A local test, read over
a list of candidates, is a conjunction over the candidates with their views (`allForm_of_local`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa CompPoly CPoly CMlPolynomialEval
open Recursion.Doom (memB tableRelB claimsHoldB auxB)

@[expose] public section

/-! ## The GKR relations at a fixed oracle -/

section Gkr

variable {X : Type} {I : M3Instance} {μ : ℕ}
  {leaves leaves' : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ}
  {riders riders' : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)}
  {o : ∀ i, TheOracle I i}

theorem mem_relIn_congr (hl : ∀ x, leaves x o = leaves' x o) (hr : ∀ x, riders x o = riders' x o)
    (x : X × (Fin 3 → E)) :
    ((x, o), ()) ∈ Gkr.relIn 3 μ leaves riders ↔ ((x, o), ()) ∈ Gkr.relIn 3 μ leaves' riders' := by
  simp only [Gkr.relIn, Gkr.RidersZero, Set.mem_ofPred_eq, hl, hr]

theorem mem_relOut_congr (hl : ∀ x, leaves x o = leaves' x o) (hr : ∀ x, riders x o = riders' x o)
    (x : Gkr.LayerStmt X E 3 μ) :
    ((x, o), ()) ∈ Gkr.relOut 3 μ leaves riders ↔ ((x, o), ()) ∈ Gkr.relOut 3 μ leaves' riders' := by
  simp only [Gkr.relOut, Set.mem_ofPred_eq, hl, hr]

theorem mem_familyT_congr (hl : ∀ x, leaves x o = leaves' x o)
    (hr : ∀ x, riders x o = riders' x o) (n m : ℕ) (h : m + n = μ) (j : ℕ)
    (x : SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j) :
    ((x, o), ()) ∈ SumcheckRound.rel (Gkr.familyT 3 μ leaves riders (ρOf n) m
        (trackOf riders n m h)) j ↔
      ((x, o), ()) ∈ SumcheckRound.rel (Gkr.familyT 3 μ leaves' riders' (ρOf n) m
        (trackOf riders' n m h)) j := by
  have hsum : Gkr.summand 3 μ leaves (ρOf n) m ((x.1, o), ()) =
      Gkr.summand 3 μ leaves' (ρOf n) m ((x.1, o), ()) := by
    funext y
    simp only [Gkr.summand, Gkr.below, Gkr.dataOf, Gkr.oraclesOf, hl]
  simp only [SumcheckRound.rel, Gkr.familyT, Set.mem_ofPred_eq, SumcheckRound.ctxOf, hsum]
  unfold trackOf
  by_cases hn : n = ρOf n
  · simp only [dite_eq_left hn, Gkr.progTrack, Gkr.RidersZeroOn, Gkr.dataOf, Gkr.oraclesOf, hr]
  · simp only [dite_eq_right hn, Gkr.constTrack, Gkr.RidersZero, Gkr.dataOf, Gkr.oraclesOf, hr]

theorem mem_childRelT_congr (hl : ∀ x, leaves x o = leaves' x o)
    (hr : ∀ x, riders x o = riders' x o) (n m : ℕ) (h : m + n = μ) (i : ℕ)
    (x : Gkr.InterpStmt X E 3 m (ρOf n) i) :
    ((x, o), ()) ∈ Gkr.childRelT 3 μ leaves riders (ρOf n) m (trackOf riders n m h) i ↔
      ((x, o), ()) ∈ Gkr.childRelT 3 μ leaves' riders' (ρOf n) m (trackOf riders' n m h) i := by
  simp only [Gkr.childRelT, Set.mem_ofPred_eq, Gkr.children, hl]
  unfold trackOf
  by_cases hn : n = ρOf n
  · simp only [dite_eq_left hn, Gkr.progTrack, Gkr.RidersZeroOn, hr]
  · simp only [dite_eq_right hn, Gkr.constTrack, Gkr.RidersZero, hr]

end Gkr

/-! ## The view of a candidate -/

section LeanIsa

variable (prog : LeanIsaProgram) (s : Sizes)

/-- **The view of a candidate**: segment `m` at the input state of its segment at step `x`, read
off the candidate's `q_keccak`. -/
def view (σ : Segments) (q : Column (verifierLayout prog s).stackLog) :
    Fin 2 → Fin (2 ^ s.τ 5) → KeccakState :=
  fun m x ↦ σ m (inState (s.τ 5) (qkOf (verifierLayout prog s) q) m.val x.val)

variable {prog s}

/-- Two segment functions have the same view of a candidate exactly when they agree at its
keys. -/
theorem view_eq_iff {σ σ' : Segments} {q : Column (verifierLayout prog s).stackLog} :
    view prog s σ q = view prog s σ' q ↔ ∀ k ∈ rowKeys prog s q, σ k.1 k.2 = σ' k.1 k.2 := by
  constructor
  · intro hv k hk
    simp only [rowKeys, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
      true_and] at hk
    obtain ⟨m, x, hx, rfl⟩ := hk
    exact congrFun (congrFun hv m) ⟨x, hx⟩
  · intro hk
    funext m x
    refine hk (m, inState (s.τ 5) (qkOf (verifierLayout prog s) q) m.val x.val) ?_
    simp only [rowKeys, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
      true_and]
    exact ⟨m, x.val, x.isLt, rfl⟩

/-- **A test of a candidate is local**: it reads the segment functions only through the
candidate's view. -/
def Local {α : Type} (P : Segments → Column (verifierLayout prog s).stackLog → α) : Prop :=
  ∀ σ σ' q, view prog s σ q = view prog s σ' q → P σ q = P σ' q

/-- **A local test over a list of candidates is a conjunction over the candidates with their
views.** -/
theorem allForm_of_local (M : List (Column (verifierLayout prog s).stackLog))
    {P : Segments → Column (verifierLayout prog s).stackLog → Bool} (hP : Local P) :
    AllForm (fun σ ↦ M.map fun q ↦ (q, view prog s σ q)) fun σ ↦ M.all (P σ) := by
  refine ⟨true, fun p ↦ P (Classical.epsilon fun σ₀ ↦ view prog s σ₀ p.1 = p.2) p.1,
    fun σ ↦ ?_⟩
  rw [Bool.true_and, List.all_map]
  refine congrArg M.all (funext fun q ↦ ?_)
  exact (hP _ _ q (Classical.epsilon_spec (p := fun σ₀ ↦ view prog s σ₀ q = view prog s σ q)
    ⟨σ, rfl⟩)).symm

/-! ## The region on a candidate -/

theorem state_zero_eq (q : Column (verifierLayout prog s).stackLog) (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).state ((inst prog s).keccakColumn (keccakRegion prog s) (toI prog s q))
        0 x = inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x.val :=
  state_eq_inState prog s q 0 (by norm_num) x

theorem midState_eq (q : Column (verifierLayout prog s).stackLog) (x : Fin (2 ^ s.τ 5)) :
    midState prog s (toI prog s q) x = inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x.val := by
  rw [← state_eq_inState prog s q 1 (by norm_num) x]
  rfl

variable {σ σ' : Segments} {q : Column (verifierLayout prog s).stackLog}

theorem seg_zero_congr (hv : view prog s σ q = view prog s σ' q) (x : Fin (2 ^ s.τ 5)) :
    σ 0 ((keccakRegion prog s).state ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) 0 x) =
      σ' 0 ((keccakRegion prog s).state ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) 0 x) := by
  rw [state_zero_eq]
  exact congrFun (congrFun hv 0) x

theorem seg_one_congr (hv : view prog s σ q = view prog s σ' q) (x : Fin (2 ^ s.τ 5)) :
    σ 1 (midState prog s (toI prog s q) x) = σ' 1 (midState prog s (toI prog s q) x) := by
  rw [midState_eq]
  exact congrFun (congrFun hv 1) x

/-- **The columns of a candidate read the segment functions through its view.** -/
theorem colAt_congr (hv : view prog s σ q = view prog s σ' q) :
    colAt σ prog s (toI prog s q) = colAt σ' prog s (toI prog s q) := by
  funext c
  unfold colAt derived
  by_cases hc : IsOut c
  · simp only [hc, ↓reduceDIte, Option.elim, outColumn, seg_one_congr hv]
    rfl
  · simp only [hc, ↓reduceDIte, Option.elim]
    rfl

theorem keccak_eq {r : KeccakRegion (inst prog s).toShape} (hr : r ∈ (inst prog s).keccak) :
    r = keccakRegion prog s :=
  (Option.some.inj (Option.mem_def.1 hr)).symm

theorem regionHolds_congr (hv : view prog s σ q = view prog s σ' q) :
    regionHolds σ (keccakRegion prog s) ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) ↔
      regionHolds σ' (keccakRegion prog s) ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) := by
  simp only [regionHolds]
  exact forall_congr' fun x ↦ by rw [seg_zero_congr hv x]

theorem delta_congr (hv : view prog s σ q = view prog s σ' q) :
    delta σ (keccakRegion prog s) ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) =
      delta σ' (keccakRegion prog s) ((inst prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) := by
  funext l x
  unfold delta
  split
  · rename_i hx
    exact congrArg (fun z ↦ ofK (stateLanes z l) - _) (seg_zero_congr hv ⟨x, hx⟩)
  · rfl

theorem aux_congr (hv : view prog s σ q = view prog s σ' q) :
    aux σ (inst prog s) (toI prog s q) ↔ aux σ' (inst prog s) (toI prog s q) := by
  refine forall₂_congr fun r hr ↦ ?_
  obtain rfl := keccak_eq hr
  exact regionHolds_congr hv

theorem auxAt_congr (hv : view prog s σ q = view prog s σ' q) (p : List E) :
    auxAt σ (inst prog s) p (toI prog s q) ↔ auxAt σ' (inst prog s) p (toI prog s q) := by
  refine forall₂_congr fun r hr ↦ ?_
  obtain rfl := keccak_eq hr
  simp only [HoldsOn, delta_congr hv]

theorem auxStage_congr (hv : view prog s σ q = view prog s σ' q) (ch : List E) :
    auxStage σ (inst prog s) ch (toI prog s q) ↔ auxStage σ' (inst prog s) ch (toI prog s q) := by
  refine forall₂_congr fun r hr ↦ ?_
  obtain rfl := keccak_eq hr
  simp only [HoldsOn, delta_congr hv]

/-! ## The relations on a candidate -/

theorem leaves_congr (hv : view prog s σ q = view prog s σ' q) (x : Bus.Data (inst prog s)) :
    leaves σ prog s x (fun _ ↦ toI prog s q) = leaves σ' prog s x (fun _ ↦ toI prog s q) := by
  funext k
  simp only [leaves, theStack, colAt_congr hv]

theorem riders_congr (hv : view prog s σ q = view prog s σ' q) (x : Bus.Data (inst prog s)) :
    riders σ prog s x (fun _ ↦ toI prog s q) = riders σ' prog s x (fun _ ↦ toI prog s q) := by
  simp only [riders, linesRider, theStack, colAt_congr hv, aux_congr hv]

theorem local_afterChallenge (x : Bus.Data (inst prog s)) :
    Local fun σ q ↦ memB (afterChallenge σ prog s) x (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr (by
    simp only [afterChallenge, Set.mem_ofPred_eq, leaves_congr hv, theStack, colAt_congr hv,
      aux_congr hv])

theorem local_relIn (x : Bus.Data (inst prog s) × (Fin 3 → E)) :
    Local fun σ q ↦ memB (Gkr.relIn 3 (inst prog s).μBus (leaves σ prog s) (riders σ prog s)) x
      (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr (mem_relIn_congr (leaves_congr hv) (riders_congr hv) x)

theorem local_relOut (x : Gkr.LayerStmt (Bus.Data (inst prog s)) E 3 (inst prog s).μBus) :
    Local fun σ q ↦ memB (Gkr.relOut 3 (inst prog s).μBus (leaves σ prog s) (riders σ prog s)) x
      (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr (mem_relOut_congr (leaves_congr hv) (riders_congr hv) x)

theorem local_familyT (n m : ℕ) (h : m + n = (inst prog s).μBus) (j : ℕ)
    (x : SumcheckRound.Stmt (Gkr.LayerX (Bus.Data (inst prog s)) E 3 m) E j) :
    Local fun σ q ↦ memB (SumcheckRound.rel (Gkr.familyT 3 (inst prog s).μBus (leaves σ prog s)
      (riders σ prog s) (ρOf n) m (trackOf (riders σ prog s) n m h)) j) x (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr
    (mem_familyT_congr (leaves_congr hv) (riders_congr hv) n m h j x)

theorem local_childRelT (n m : ℕ) (h : m + n = (inst prog s).μBus) (i : ℕ)
    (x : Gkr.InterpStmt (Bus.Data (inst prog s)) E 3 m (ρOf n) i) :
    Local fun σ q ↦ memB (Gkr.childRelT 3 (inst prog s).μBus (leaves σ prog s) (riders σ prog s)
      (ρOf n) m (trackOf (riders σ prog s) n m h) i) x (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr
    (mem_childRelT_congr (leaves_congr hv) (riders_congr hv) n m h i x)

theorem local_busSeam (x : (inst prog s).Stmt × BusOut (inst prog s)) :
    Local fun σ q ↦ memB (busSeam σ prog s) x (fun _ ↦ toI prog s q) :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr (by
    simp only [busSeam, Set.mem_ofPred_eq, theStack, colAt_congr hv, aux_congr hv])

theorem local_tableRelB (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data (inst prog s)) E j) :
    Local fun σ q ↦ tableRelB σ prog s j x (fun _ ↦ toI prog s q) := by
  intro σ σ' q hv
  beta_reduce
  have hc : Sumcheck.claim (tableSummand σ prog s) Sumcheck.unitWeights ((x.1, fun _ ↦ toI prog s q),
      ()) j x.2.1 = Sumcheck.claim (tableSummand σ' prog s) Sumcheck.unitWeights
        ((x.1, fun _ ↦ toI prog s q), ()) j x.2.1 := by
    simp only [Sumcheck.claim, Sumcheck.Virtual.summand, Sumcheck.Virtual.values, tableSummand,
      theStack, colAt_congr hv]
  unfold tableRelB
  exact congrArg₂ (· && ·)
    (decide_eq_decide.mpr (by simp only [tableInv, theStack, colAt_congr hv, auxStage_congr hv]))
    (decide_eq_decide.mpr (by rw [hc]))

theorem local_M3Holds (input : PublicInput) :
    Local fun σ q ↦ !decide (M3Holds σ prog s input (toI prog s q)) :=
  fun σ σ' q hv ↦ by
    beta_reduce
    rw [decide_eq_decide.mpr (show M3Holds σ prog s input (toI prog s q) ↔
      M3Holds σ' prog s input (toI prog s q) by
        simp only [M3Holds, colAt_congr hv, aux_congr hv])]

theorem local_claimsHoldB (cl : List Verifier.ColumnClaim) :
    Local fun σ q ↦ claimsHoldB σ prog s cl q :=
  fun _ _ _ hv ↦ congrArg cl.all (funext fun c ↦ decide_eq_decide.mpr (by
    simp only [WireHolds, colAt_congr hv]))

theorem local_auxB (p : List E) : Local fun σ q ↦ auxB σ prog s p q :=
  fun _ _ _ hv ↦ decide_eq_decide.mpr (auxAt_congr hv p)

/-! ## The start of the Keccak reduction on a candidate -/

theorem tau_sub_add (s : Sizes) : s.τ 5 - 4 + 4 = s.τ 5 := by
  have : 9 ≤ s.τ 5 := le_max_right _ _
  omega

theorem stepMle_congr {h : ℕ} {pt : List E} {f g : ℕ → K} (hfg : ∀ x, x < 2 ^ h → f x = g x) :
    stepMle h pt f = stepMle h pt g :=
  Finset.sum_congr rfl fun x hx ↦ by rw [hfg x (Finset.mem_range.1 hx)]

theorem startDelta_congr (hv : view prog s σ q = view prog s σ' q) (inst output : List E) :
    startDelta σ (s.τ 5 - 4 + 4) (qkOf (verifierLayout prog s) q) inst output =
      startDelta σ' (s.τ 5 - 4 + 4) (qkOf (verifierLayout prog s) q) inst output := by
  rw [tau_sub_add]
  funext u
  have e0 : stepMle (s.τ 5) inst
      (fun x ↦ laneWord (σ 0 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x)) (u / 2)) =
      stepMle (s.τ 5) inst
        (fun x ↦ laneWord (σ' 0 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x)) (u / 2)) :=
    stepMle_congr fun x hx ↦
      congrArg (fun z ↦ laneWord z (u / 2)) (congrFun (congrFun hv 0) ⟨x, hx⟩)
  have e1 : stepMle (s.τ 5) inst
      (fun x ↦ laneWord (σ 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) (u / 2)) =
      stepMle (s.τ 5) inst
        (fun x ↦ laneWord (σ' 1 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) (u / 2)) :=
    stepMle_congr fun x hx ↦
      congrArg (fun z ↦ laneWord z (u / 2)) (congrFun (congrFun hv 1) ⟨x, hx⟩)
  unfold startDelta
  rw [e0, e1]

theorem claimSum_congr_lt {st st' : States} (P : ℕ)
    (h : ∀ m x j, m < 2 → x < 2 ^ (P + 4) → st m x j = st' m x j) (point mu w : List E) :
    claimSum st P point mu w = claimSum st' P point mu w := by
  unfold claimSum
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ P < 2 := by
    have := Finset.mem_range.1 hz
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at this
    omega
  have e : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 1600,
      bitE (stAt st P z i j) = bitE (stAt st' P z i j) := fun i hi j _ ↦ by
    have hx : i + 16 * (z % 2 ^ P) < 2 ^ (P + 4) := by
      have h1 := Finset.mem_range.1 hi
      have h2 := Nat.mod_lt z (show 0 < 2 ^ P by positivity)
      have h3 : 2 ^ (P + 4) = 16 * 2 ^ P := by rw [pow_add]; ring
      omega
    unfold stAt
    rw [h _ _ j hm hx]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [e i hi j hj]]]

theorem claimTrueB_endStates_congr (hv : view prog s σ q = view prog s σ' q) (c : KeccakClaim) :
    Doom.claimTrueB (endStates σ (s.τ 5 - 4 + 4) (qkOf (verifierLayout prog s) q)) (s.τ 5 - 4) c =
      Doom.claimTrueB (endStates σ' (s.τ 5 - 4 + 4) (qkOf (verifierLayout prog s) q))
        (s.τ 5 - 4) c := by
  unfold Doom.claimTrueB
  rw [claimSum_congr_lt (s.τ 5 - 4) fun m x j hm hx ↦ ?_]
  rw [tau_sub_add] at hx
  simp only [endStates, segEnd, hm, ↓reduceDIte]
  rw [tau_sub_add]
  exact congrArg (fun z ↦ sbit z j) (congrFun (congrFun hv ⟨m, hm⟩) ⟨x, hx⟩)

end LeanIsa


end
end Recursion.Seg

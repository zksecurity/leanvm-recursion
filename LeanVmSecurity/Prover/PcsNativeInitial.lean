/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeDriver
public import LeanVmSecurity.Prover.PcsBasisOpen

/-! Initial physical claims and complete native combined-opening refinement. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle CompStark.Pcs

/-- Convert the protocol's lane-first coordinates to the physical stack's lane-major address. -/
def lanePermutation (vars : Nat) (u : Whir.Cube (6+vars)) : Whir.Cube (6+vars) :=
  LeanVmSecurity.Pcs.mask (6+vars) ⟨((blockedEquiv 6 vars).symm u).val, by
    rw [pow_add]
    exact ((blockedEquiv 6 vars).symm u).isLt⟩

/-- Lane-major interpretation is exactly the corresponding permutation of a physical table. -/
theorem blockedTable_permutation (vars : Nat) (values : Array Scalar) :
    blockedTable 6 vars values = fun u => arrayTable (6+vars) values (lanePermutation vars u) := by
  funext u
  unfold arrayTable lanePermutation
  rw [show LeanVmSecurity.Pcs.cubeIndex (6+vars) (LeanVmSecurity.Pcs.mask (6+vars)
      ⟨((blockedEquiv 6 vars).symm u).val, _⟩) = ⟨((blockedEquiv 6 vars).symm u).val, _⟩ from
    (LeanVmSecurity.Pcs.cubeEquiv (6+vars)).symm_apply_apply _]
  rw [blockedEquiv_symm_val]
  rfl

/-- Reindex one physical claim in the lane-first protocol coordinates. -/
def laneClaim (vars : Nat) (claim : Whir.Claim E (6+vars)) : Whir.Claim E (6+vars) :=
  ⟨fun u => claim.weight (lanePermutation vars u), claim.value⟩

/-- Shared geometric batching commutes with the exact physical coordinate permutation. -/
theorem laneClaim_batch (vars : Nat) (claims : List (Whir.Claim E (6+vars))) (lambda : E) :
    (Whir.batch (claims.map (laneClaim vars)) lambda).weight =
      fun u => (Whir.batch claims lambda).weight (lanePermutation vars u) := by
  induction claims with
  | nil =>
    simp only [List.map_nil, Whir.batch, List.zipIdx_nil, List.sum_nil]
  | cons claim claims ih =>
    rw [List.map_cons, Pcs.boundaryBatch_weight, Pcs.boundaryBatch_weight, ih]
    rfl

/-- The actual six map challenges retained by the production setup. -/
def initialMaps (writer : Keccak.Writer) : Vector Scalar 6 :=
  Vector.ofFn fun i => (writer.sampleMany 6).1[i.val]!

/-- The shared batching scalar sampled after the six ring-map challenges. -/
def initialLambda (writer : Keccak.Writer) : Scalar := (writer.sampleMany 6).2.sample.1

/-- The initial claim list in protocol coordinates, with the ring claim first. -/
def initialClaims (vars : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (offset : Nat) (writer : Keccak.Writer) (ringValue : E) : List (Whir.Claim E (6+vars)) :=
  (⟨ringWeight (6+vars) ringPoint offset (initialMaps writer), ringValue⟩ ::
    List.ofFn (fun i : Fin points.size =>
      ⟨pointWeight (6+vars) points[i.val]!, points[i.val]!.value.toField⟩)).map (laneClaim vars)

/-- The actual production setup and dense physical weight give the exact ring-first initial claim batch. -/
theorem initialClaims_batch (vars : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (offset : Nat) (writer : Keccak.Writer) (ringValue : E) :
    (Whir.batch (initialClaims vars points ringPoint offset writer ringValue)
      (initialLambda writer).toField).weight =
      blockedTable 6 vars (buildWeight (6+vars) points ringPoint offset (setup points.size writer).1) := by
  rw [initialClaims, laneClaim_batch, blockedTable_permutation]
  have batch := buildWeight_batch (6+vars) points ringPoint offset (initialMaps writer)
    (initialLambda writer) ringValue
  exact congrArg (fun weight => fun u => weight (lanePermutation vars u)) batch.symm

/-- The production ladder indexed by the tail dimension of the initial six-lane block. -/
def combinedSchedule (vars rate : Nat) (bounds : 15 ≤ 6+vars ∧ 6+vars ≤ 28)
    (rates : 1 ≤ rate ∧ rate ≤ 4) : BoundarySchedule vars rate :=
  BoundarySchedule.create vars rate (by omega) (by omega)
    (Instance.productionQueries ⟨rate-1, by omega⟩ ⟨(6+vars)-15, by omega⟩) (by
      rw [Instance.productionQueries_length]
      dsimp only
      omega)

/-- The indexed combined schedule retains the entire original production query-count list. -/
theorem combinedSchedule_counts (vars rate : Nat) (bounds : 15 ≤ 6+vars ∧ 6+vars ≤ 28)
    (rates : 1 ≤ rate ∧ rate ≤ 4) :
    (combinedSchedule vars rate bounds rates).counts =
      Instance.productionQueries ⟨rate-1, by omega⟩ ⟨(6+vars)-15, by omega⟩ :=
  BoundarySchedule.create_counts ..

/-- Every successful complete native combined opening retains an honest complete protocol path and its actual boundary run. -/
theorem openM_refines (vars : Nat) (initial : Commitment.Initial) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat)
    (writer : Keccak.Writer) (ringValue : E) (output : WhirResult)
    (result : (openM (M := Id) (fun _ _ => pure ()) 1 (6+vars) initial stack points ringPoint offset writer).run = .ok output) :
    let prepared := setup points.size writer
    let weight := buildWeight (6+vars) points ringPoint offset prepared.1
    let lanes := laneRounds (6+vars) stack weight prepared.2
    ∃ bounds : 15 ≤ 6+vars ∧ 6+vars ≤ 28, ∃ rates : 1 ≤ initial.rate ∧ initial.rate ≤ 4,
      ∃ final path coins,
        output = ⟨final.writer, final.openings, final.boundaries⟩ ∧
        BoundaryRun (combinedSchedule vars initial.rate bounds rates) 6 0
          (openingState (6+vars) initial lanes.1 lanes.2.1 lanes.2.2) final path ∧
        openingPath (combinedSchedule vars initial.rate bounds rates)
          stack weight prepared.2 (initialLambda writer).toField path =
          Pcs.honestWire (combinedSchedule vars initial.rate bounds rates |>.full 6)
            (blockedTable 6 vars (laneState (6+vars) stack weight prepared.2).table)
            (initialClaims vars points ringPoint offset writer ringValue)
            (BoundaryCoins.prepend _ 6 (initialLambda writer).toField
              (advanceCoins (2^vars) (fun t w => round t w 1) 6
                (laneState (6+vars) stack weight prepared.2)) coins) := by
  dsimp only
  let prepared := setup points.size writer
  let weight := buildWeight (6+vars) points ringPoint offset prepared.1
  let lanes := laneRounds (6+vars) stack weight prepared.2
  have weightSize := buildWeight_size (6+vars) points ringPoint offset prepared.1
  have sizes := laneRounds_sizes vars stack weight prepared.2 weightSize
  obtain ⟨bounds, rates, final, trace, returned⟩ :=
    openM_trace (6+vars) initial stack points ringPoint offset writer output result
  have indexed : PhaseTrace 0 (combinedSchedule vars initial.rate bounds rates).counts
      (openingState (6+vars) initial lanes.1 lanes.2.1 lanes.2.2) final := by
    rw [combinedSchedule_counts]
    simpa only [productionBoundarySchedule_counts] using trace
  obtain ⟨path, run⟩ := indexed.boundaryRun (combinedSchedule vars initial.rate bounds rates) 6 0
    (openingState (6+vars) initial lanes.1 lanes.2.1 lanes.2.2) final
    (by simp only [openingState, Nat.add_sub_cancel_left]) rfl sizes.1 sizes.2
  obtain ⟨coins, same⟩ := run.refines sizes.1 sizes.2
  refine ⟨bounds, rates, final, path, coins, returned, run, ?_⟩
  exact openingPath_refines _ stack weight prepared.2 (initialLambda writer).toField _ path coins
    weightSize (initialClaims_batch vars points ringPoint offset writer ringValue) same

/-- Every successful native combined opening of true ring and point claims satisfies the existing WHIR acceptance predicate. -/
theorem openM_accepts (vars : Nat) (initial : Commitment.Initial) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat)
    (writer : Keccak.Writer) (ringValue : E) (output : WhirResult)
    (result : (openM (M := Id) (fun _ _ => pure ()) 1 (6+vars) initial stack points ringPoint offset writer).run = .ok output)
    (holds : ∀ claim ∈ initialClaims vars points ringPoint offset writer ringValue,
      claim.Holds (blockedTable 6 vars (laneState (6+vars) stack
        (buildWeight (6+vars) points ringPoint offset (setup points.size writer).1)
        (setup points.size writer).2).table)) :
    let prepared := setup points.size writer
    let weight := buildWeight (6+vars) points ringPoint offset prepared.1
    let lanes := laneRounds (6+vars) stack weight prepared.2
    ∃ bounds : 15 ≤ 6+vars ∧ 6+vars ≤ 28, ∃ rates : 1 ≤ initial.rate ∧ initial.rate ≤ 4,
      ∃ final path,
        output = ⟨final.writer, final.openings, final.boundaries⟩ ∧
        BoundaryRun (combinedSchedule vars initial.rate bounds rates) 6 0
          (openingState (6+vars) initial lanes.1 lanes.2.1 lanes.2.2) final path ∧
        Whir.accepts (algebraMap K E) (combinedSchedule vars initial.rate bounds rates |>.full 6)
          (encodeLevel (algebraMap K E) (combinedSchedule vars initial.rate bounds rates |>.full 6)
            (blockedTable 6 vars (laneState (6+vars) stack weight prepared.2).table))
          (initialClaims vars points ringPoint offset writer ringValue)
          ((Compiled.whirProjection (combinedSchedule vars initial.rate bounds rates |>.full 6)
            (fun _ => id)).path
            (openingPath (combinedSchedule vars initial.rate bounds rates)
              stack weight prepared.2 (initialLambda writer).toField path)) = true := by
  dsimp only
  obtain ⟨bounds, rates, final, path, coins, returned, run, same⟩ :=
    openM_refines vars initial stack points ringPoint offset writer ringValue output result
  refine ⟨bounds, rates, final, path, returned, run, ?_⟩
  rw [same]
  exact Pcs.honestWire_accepts _ _ _ _ holds

end LeanVmSecurity.Prover.PcsNative

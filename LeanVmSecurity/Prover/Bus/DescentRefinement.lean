/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Honest

/-! Restrictions of the four interleaved child tables throughout a GKR layer. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A one-variable multilinear extension is its affine line through the Boolean values. -/
private theorem mle_singleton (f : Nat → E) (r : E) :
    Protocol.mle 1 f [r] = (1 - r) * f 0 + r * f 1 := by
  change (∑ i : Fin 2, f i.val * ∏ k : Fin 1,
    eqFactor ([r].getD k.val 0) (bit i.val k.val)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.val_zero, Fin.val_one,
    List.getD_cons_zero]
  rw [show bit 0 0 = (0 : E) from rfl, show bit 1 0 = (1 : E) from rfl]
  simp only [eqFactor, sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
  ring

/-- Appending a high coordinate interpolates the two contiguous low-coordinate blocks. -/
private theorem mle_snoc (f : Nat → E) (point : List Scalar) (r : Scalar) :
    Protocol.mle (point.length + 1) f ((point ++ [r]).map BF64.WordExt3.toField) =
      (1 - r.toField) * Protocol.mle point.length f (point.map BF64.WordExt3.toField) +
        r.toField * Protocol.mle point.length (fun i => f (i + 2 ^ point.length))
          (point.map BF64.WordExt3.toField) := by
  rw [List.map_append]
  have h := Protocol.GrandProduct.mle_append f (point.map BF64.WordExt3.toField) [r.toField]
  simp only [List.length_map, List.length_singleton, mle_singleton, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one] at h
  exact h

/-- Each live child coordinate is the source table restricted at the sampled parent prefix. -/
def ChildRestriction (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) : Prop :=
  values.size = 4 * 2 ^ remaining ∧
    ∀ i < 2 ^ remaining, ∀ c < 4,
      values[4 * i + c]!.toField =
        Protocol.mle point.length
          (fun b => source (c + 4 * (b + 2 ^ point.length * i)))
          (point.map BF64.WordExt3.toField)

/-- Before any challenge, the child invariant is exactly the dense interleaved source table. -/
theorem childRestriction_initial (source : Nat → E) (remaining : Nat) (values : Array Scalar)
    (size : values.size = 4 * 2 ^ remaining)
    (entries : ∀ i < values.size, values[i]!.toField = source i) :
    ChildRestriction source [] remaining values := by
  refine ⟨size, ?_⟩
  intro i hi c hc
  simp only [List.length_nil, List.map_nil, pow_zero, one_mul, Nat.zero_add,
    Protocol.GrandProduct.mle_zero]
  rw [entries _ (by rw [size]; omega)]
  congr 1
  omega

/-- Padding the explicit child prefix with identities establishes the full layer's initial invariant. -/
theorem childRestriction_padded (remaining : Nat) (explicit : Array Scalar)
    (fits : explicit.size ≤ 4 * 2 ^ remaining) :
    ChildRestriction (fun i => (explicit[i]?.getD one).toField) [] remaining
      (explicit ++ Array.replicate (4 * 2 ^ remaining - explicit.size) one) := by
  apply childRestriction_initial
  · simp only [Array.size_append, Array.size_replicate]
    omega
  · intro i hi
    rw [getElem!_pos _ i hi]
    by_cases small : i < explicit.size
    · rw [Array.getElem_append_left small, Array.getElem?_eq_getElem small]
      rfl
    · rw [Array.getElem_append_right (by omega)]
      have none : explicit[i]? = none := Array.getElem?_eq_none (by omega)
      simp only [Array.getElem_replicate, none, Option.getD_none]

/-- Every scalar-array fold advances the complete child restriction invariant by one coordinate. -/
theorem childRestriction_fold (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (h : ChildRestriction source point (remaining + 1) values)
    (r : Scalar) :
    ChildRestriction source (point ++ [r]) remaining
      (foldChildren values (CompStark.Sumcheck.prepare r)) := by
  have half : values.size / 8 = 2 ^ remaining := by
    rw [h.1, pow_succ]
    omega
  refine ⟨by simp only [foldChildren, Vector.size_toArray, half]; omega, ?_⟩
  intro i hi c hc
  have index : 4 * i + c < values.size / 8 * 4 := by rw [half]; omega
  rw [foldChildren_refines values r ⟨4 * i + c, index⟩]
  have div : (4 * i + c) / 4 = i := by omega
  have mod : (4 * i + c) % 4 = c := by omega
  simp only [div, mod]
  have lo := h.2 (2 * i) (by rw [pow_succ]; omega) c hc
  have high := h.2 (2 * i + 1) (by rw [pow_succ]; omega) c hc
  have lidx : 4 * (2 * i) + c = 8 * i + c := by omega
  have hidx : 4 * (2 * i + 1) + c = 8 * i + 4 + c := by omega
  rw [lidx] at lo
  rw [hidx] at high
  rw [lo, high]
  simp only [List.length_append, List.length_singleton]
  rw [mle_snoc]
  apply congrArg₂ (fun a b : E => (1 - r.toField) * a + r.toField * b)
  · apply congrArg (fun f : Nat → E => Protocol.mle point.length f (point.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring
  · apply congrArg (fun f : Nat → E => Protocol.mle point.length f (point.map BF64.WordExt3.toField))
    funext b
    congr 1
    rw [pow_succ]
    ring

/-- The packed four-child fold advances the same invariant without an unpacking assumption. -/
theorem childRestriction_foldPacked (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : ScalarBuffer) (h : ChildRestriction source point (remaining + 1) values.toArray)
    (r : Scalar) :
    ChildRestriction source (point ++ [r]) remaining
      (values.foldChildren (CompStark.Sumcheck.prepare r)).toArray := by
  rw [ScalarBuffer.foldChildren_refines]
  have step := childRestriction_fold source point remaining values.toArray h r
  unfold foldChildren at step
  rw [ScalarBuffer.size_toArray] at step
  exact step

/-- The ordered sequence of packed folds retains all four child evaluations at every prefix. -/
theorem childRestriction_folds (source : Nat → E) (point challenges : List Scalar)
    (remaining : Nat) (values : ScalarBuffer)
    (h : ChildRestriction source point (remaining + challenges.length) values.toArray) :
    ChildRestriction source (point ++ challenges) remaining
      ((challenges.foldl (fun table r => table.foldChildren (CompStark.Sumcheck.prepare r)) values).toArray) := by
  induction challenges generalizing point values with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.append_nil, List.foldl_nil] using h
  | cons r rs ih =>
    rw [List.foldl_cons]
    have step := childRestriction_foldPacked source point (remaining + rs.length) values
      (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h) r
    have rest := ih (point ++ [r]) _ step
    simpa only [List.append_assoc, List.singleton_append] using rest


/-- At the end of a layer, the four retained scalars are exactly its restricted child values. -/
theorem childRestriction_terminal (source : Nat → E) (point : List Scalar)
    (values : Array Scalar) (h : ChildRestriction source point 0 values) (c : Fin 4) :
    values[c.val]!.toField = Protocol.mle point.length
      (fun b => source (c.val + 4 * b)) (point.map BF64.WordExt3.toField) := by
  have hc := h.2 0 (by decide) c.val c.isLt
  simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] using hc

/-- Two Boolean coordinates evaluate by the same nested interpolation as the GKR child tail. -/
private theorem mle_pair (source : Nat → E) (low high : E) :
    Protocol.mle 2 source [low, high] =
      (1 - high) * ((1 - low) * source 0 + low * source 1) +
        high * ((1 - low) * source 2 + low * source 3) := by
  have h := Protocol.GrandProduct.mle_append source [low] [high]
  simpa only [List.length_singleton, List.cons_append, List.nil_append,
    mle_singleton, pow_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceAdd] using h

/-- Interpolating a complete packed tail gives the source MLE at the physical recycled point. -/
theorem childRestriction_interpolate (source : Nat → E) (point : List Scalar)
    (values : Array Scalar) (h : ChildRestriction source point 0 values) (low high : Scalar) :
    (interpolate (interpolate values[0]! values[1]! low)
      (interpolate values[2]! values[3]! low) high).toField =
        Protocol.mle (point.length + 2) source
          (([low, high] ++ point).map BF64.WordExt3.toField) := by
  have t0 := childRestriction_terminal source point values h 0
  have t1 := childRestriction_terminal source point values h 1
  have t2 := childRestriction_terminal source point values h 2
  have t3 := childRestriction_terminal source point values h 3
  simp only [Fin.val_zero, Fin.val_one,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at t0 t1 t2 t3
  simp only [interpolate_toField]
  rw [t0, t1, t2, t3, List.map_append]
  simp only [List.map_cons, List.map_nil]
  have split := Protocol.GrandProduct.mle_append source [low.toField, high.toField]
    (point.map BF64.WordExt3.toField)
  simp only [List.length_cons, List.length_nil, List.length_map, Nat.reduceAdd] at split
  rw [show point.length + 2 = 2 + point.length by omega, split]
  simp only [mle_pair, show (2 : Nat) ^ 2 = 4 from by decide, Nat.zero_add]
  simp only [Protocol.mle_add, Protocol.mle_smul]


set_option maxHeartbeats 800000 in
/-- One successful executable GKR round appends its challenge and advances all three child invariants. -/
theorem gkrRound_restricts (source : Fin 3 → Nat → E) (recycled : Array Scalar)
    (lambda : Scalar) (remaining round : Nat) (state result : GkrRoundState)
    (initial : ∀ side, ChildRestriction (source side) state.point.toList (remaining + 1)
      state.children[side].toArray)
    (success : gkrRound recycled lambda state round = .ok result) :
    ∃ r : Scalar, result.point = state.point.push r ∧
      ∀ side, ChildRestriction (source side) result.point.toList remaining result.children[side].toArray := by
  cases packed : ScalarBuffer.ofArray
      (equalityTable (recycled.extract (round + 1) recycled.size)) with
  | error e =>
    simp only [gkrRound, packed, bind, Except.bind] at success
    cases success
  | ok equality =>
    simp only [gkrRound, packed, bind, Except.bind, pure, Except.pure] at success
    cases success
    refine ⟨_, rfl, ?_⟩
    intro side
    simp only [Fin.getElem_fin, Vector.getElem_map, Array.toList_push]
    exact childRestriction_foldPacked (source side) state.point.toList remaining
      state.children[side] (initial side) _

/-- Every successful ordered executable round loop preserves the child-state invariant and its sampled point. -/
theorem gkrRounds_range_restricts (source : Fin 3 → Nat → E) (recycled : Array Scalar)
    (lambda : Scalar) (remaining count first : Nat) (state result : GkrRoundState)
    (initial : ∀ side, ChildRestriction (source side) state.point.toList (remaining + count)
      state.children[side].toArray)
    (success : (List.range' first count).foldlM (gkrRound recycled lambda) state = .ok result) :
    ∃ challenges : List Scalar, challenges.length = count ∧
      result.point = state.point ++ challenges.toArray ∧
      ∀ side, ChildRestriction (source side) result.point.toList remaining result.children[side].toArray := by
  induction count generalizing first state with
  | zero =>
    simp only [List.range'_zero, List.foldlM_nil, pure] at success
    cases success
    exact ⟨[], rfl, by simp only [Array.append_empty], initial⟩
  | succ count ih =>
    rw [List.range'_succ, List.foldlM_cons] at success
    cases step : gkrRound recycled lambda state first with
    | error e =>
      simp only [step, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      obtain ⟨r, point, restricted⟩ := gkrRound_restricts source recycled lambda
        (remaining + count) first state next
        (by simpa only [Nat.add_assoc] using initial) step
      obtain ⟨rs, length, finalPoint, terminal⟩ := ih (first + 1) next restricted success
      refine ⟨r :: rs, by simp only [List.length_cons, length], ?_, terminal⟩
      rw [finalPoint, point, List.toArray_cons, Array.push_eq_append, Array.append_assoc]

/-- The production radix-four sumcheck leaves four exact restricted children at its full sampled point. -/
theorem gkrRounds_restricts (source : Fin 3 → Nat → E) (recycled : Array Scalar)
    (lambda : Scalar) (count : Nat) (children : Vector ScalarBuffer 3) (writer : Writer)
    (result : GkrRoundState)
    (initial : ∀ side, ChildRestriction (source side) [] count children[side].toArray)
    (success : gkrRounds recycled lambda count ⟨children, #[], writer⟩ = .ok result) :
    result.point.size = count ∧
      ∀ side, ChildRestriction (source side) result.point.toList 0 result.children[side].toArray := by
  have loop : (List.range' 0 count).foldlM (gkrRound recycled lambda)
      ⟨children, #[], writer⟩ = .ok result := by
    simpa only [gkrRounds, List.range_eq_range'] using success
  obtain ⟨rs, length, point, restricted⟩ := gkrRounds_range_restricts source recycled lambda
    0 count 0 ⟨children, #[], writer⟩ result (by simpa only [Nat.zero_add, Array.toList_empty] using initial) loop
  refine ⟨?_, restricted⟩
  rw [point, Array.empty_append, List.size_toArray, length]


/-- A complete executable radix-four layer produces a true next-level grand-product claim. -/
theorem gkrRounds_complete (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (children : Vector ScalarBuffer 3) (writer : Writer)
    (result : GkrRoundState) (low high : Scalar)
    (initial : ∀ side, ChildRestriction
      (Protocol.GrandProduct.level depth (count + 2) leaves side) [] count children[side].toArray)
    (success : gkrRounds recycled lambda count ⟨children, #[], writer⟩ = .ok result) :
    Protocol.GrandProduct.Claim.Holds depth (count + 2) leaves
      ⟨([low, high] ++ result.point.toList).map BF64.WordExt3.toField,
        fun side => (interpolate
          (interpolate result.children[side].toArray[0]! result.children[side].toArray[1]! low)
          (interpolate result.children[side].toArray[2]! result.children[side].toArray[3]! low)
          high).toField⟩ := by
  obtain ⟨length, restricted⟩ := gkrRounds_restricts _ recycled lambda count children writer result initial success
  refine ⟨?_, ?_⟩
  · simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
      Array.length_toList, length]
    omega
  · intro side
    have terminal := childRestriction_interpolate
      (Protocol.GrandProduct.level depth (count + 2) leaves side) result.point.toList
      result.children[side].toArray (restricted side) low high
    simpa only [Array.length_toList, length] using terminal


/-- Evaluating the remaining parent coordinates extends the sampled restriction prefix exactly. -/
theorem childRestriction_suffix (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (restricted : ChildRestriction source point remaining values)
    (suffix : List E) (length : suffix.length = remaining) (child : Fin 4) :
    Protocol.mle remaining (fun i => values[4 * i + child.val]!.toField) suffix =
      Protocol.mle (point.length + remaining) (fun i => source (child.val + 4 * i))
        (point.map BF64.WordExt3.toField ++ suffix) := by
  symm
  have split := Protocol.GrandProduct.mle_append (fun i => source (child.val + 4 * i))
    (point.map BF64.WordExt3.toField) suffix
  simp only [List.length_map, length] at split
  rw [split]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun v : E => v * _)
  exact (restricted.2 i.val i.isLt child.val child.isLt).symm

/-- The native even-level child prefix and its identity padding establish the protocol-level invariant. -/
theorem productTree_children_restricts (depth layer : Nat) (leaves : Vector (Array Scalar) 3)
    (side : Fin 3) (inside : layer ≤ depth) (positive : 2 ≤ layer) (even : layer % 2 = 0)
    (fits : leaves[side].size ≤ 2 ^ depth) :
    let explicit := (productTree depth leaves[side])[layer - 2]!
    ChildRestriction (Protocol.GrandProduct.level depth (depth - layer + 2)
      (fun s i => (leaves[s][i]?.getD one).toField) side) [] (depth - layer)
      (explicit ++ Array.replicate (4 * 2 ^ (depth - layer) - explicit.size) one) := by
  let k := (layer - 2) / 2
  have index : 2 * k = layer - 2 := by dsimp only [k]; omega
  have bound : 2 * k ≤ depth := by omega
  have dimension : depth - (layer - 2) = depth - layer + 2 := by omega
  have size := productTree_even_size depth leaves[side] k bound fits
  rw [index, dimension] at size
  have power : 2 ^ (depth - layer + 2) = 4 * 2 ^ (depth - layer) := by
    rw [pow_add]
    ring
  rw [power] at size
  have initial := childRestriction_padded (depth - layer)
    ((productTree depth leaves[side])[layer - 2]!) size
  have source : (fun i => (((productTree depth leaves[side])[layer - 2]!)[i]?.getD one).toField) =
      Protocol.GrandProduct.level depth (depth - layer + 2)
        (fun s i => (leaves[s][i]?.getD one).toField) side := by
    funext i
    have exactLevel := productTree_even_refines depth leaves side k i (by omega)
    simpa only [index, dimension] using exactLevel
  rw [source] at initial
  exact initial

/-- Successful ordered effectful mapping preserves the source-to-result correspondence at every position. -/
private theorem listMapM_coordinates {α β : Type} (f : α → Except String β)
    (xs : List α) (ys : List β) (success : xs.mapM f = .ok ys) :
    xs.length = ys.length ∧ ∀ i (hi : i < xs.length) (hj : i < ys.length),
      f xs[i] = .ok ys[i] := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure] at success
    cases success
    exact ⟨rfl, fun i hi _ => by simp only [List.length_nil] at hi; omega⟩
  | cons a xs ih =>
    simp only [List.mapM_cons] at success
    cases first : f a with
    | error e => simp only [first, bind, Except.bind] at success; cases success
    | ok b =>
      simp only [first, bind, Except.bind] at success
      cases rest : xs.mapM f with
      | error e => simp only [rest] at success; cases success
      | ok bs =>
        simp only [rest, pure, Except.pure] at success
        cases success
        obtain ⟨length, entries⟩ := ih bs rest
        refine ⟨by simp only [List.length_cons, length], ?_⟩
        intro i hi hj
        cases i with
        | zero => simpa only [List.getElem_cons_zero] using first
        | succ i =>
          simpa only [List.getElem_cons_succ] using entries i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
            (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj)


/-- Successful vector mapping executes the effect at every original coordinate. -/
private theorem vectorMapM_coordinates {α β : Type} {n : Nat} (f : α → Except String β)
    (xs : Vector α n) (ys : Vector β n) (success : xs.mapM f = .ok ys) (i : Fin n) :
    f xs[i] = .ok ys[i] := by
  have arrays : xs.toArray.mapM f = .ok ys.toArray := by
    rw [← Vector.toArray_mapM, success]
    rfl
  have lists : xs.toList.mapM f = .ok ys.toList := by
    change xs.toArray.toList.mapM f = .ok ys.toArray.toList
    rw [← Array.toList_mapM (xs := xs.toArray), arrays]
    rfl
  have entry := (listMapM_coordinates f xs.toList ys.toList lists).2 i.val
    (by simpa only [Vector.length_toList] using i.isLt)
    (by simpa only [Vector.length_toList] using i.isLt)
  simpa only [Vector.getElem_toList, Fin.getElem_fin] using entry


/-- Interpret a native layer boundary as the retained protocol's three-sided claim. -/
def GkrLayerState.claim (state : GkrLayerState) : Protocol.GrandProduct.Claim :=
  ⟨state.point.toList.map BF64.WordExt3.toField, fun side => state.values[side].toField⟩

/-- A native layer boundary carries a true claim for its exact remaining product level. -/
def GkrLayerState.Complete (depth : Nat) (leaves : Fin 3 → Nat → E) (state : GkrLayerState) : Prop :=
  state.layer ≤ depth ∧ Protocol.GrandProduct.Claim.Holds depth (depth - state.layer) leaves state.claim

set_option maxHeartbeats 1200000 in
/-- A successful even native layer descends two levels and produces the protocol's true next claim. -/
theorem gkrLayer_even_complete (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (inside : state.layer ≤ depth) (positive : 2 ≤ state.layer)
    (even : state.layer % 2 = 0) (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayer depth (leaves.map (productTree depth)) state = .ok result) :
    result.layer = state.layer - 2 ∧
      result.Complete depth (fun side i => (leaves[side][i]?.getD one).toField) := by
  let tables : Vector (Array Scalar) 3 := Vector.ofFn fun side =>
    let explicit := ((leaves.map (productTree depth))[side])[state.layer - 2]!
    explicit ++ Array.replicate (4 * 2 ^ (depth - state.layer) - explicit.size) one
  simp only [gkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at success
  cases packed : tables.mapM ScalarBuffer.ofArray with
  | error e =>
    simp only [tables] at packed
    simp only [packed, bind, Except.bind] at success
    cases success
  | ok children =>
    have coordinates := vectorMapM_coordinates ScalarBuffer.ofArray tables children packed
    have initial : ∀ side, ChildRestriction
        (Protocol.GrandProduct.level depth (depth - state.layer + 2)
          (fun s i => (leaves[s][i]?.getD one).toField) side) [] (depth - state.layer)
        children[side].toArray := by
      intro side
      rw [ScalarBuffer.ofArray_refines _ _ (coordinates side)]
      simpa only [tables, Vector.getElem_ofFn, Vector.getElem_map, Fin.getElem_fin] using
        productTree_children_restricts depth state.layer leaves side inside positive even (fits side)
    simp only [tables] at packed
    simp only [packed, bind, Except.bind] at success
    cases descended : gkrRounds state.point state.writer.sample.1 (depth - state.layer)
        ⟨children, #[], state.writer.sample.2⟩ with
    | error e =>
      simp only [descended] at success
      cases success
    | ok rounds =>
      simp only [descended, pure, Except.pure] at success
      cases success
      refine ⟨rfl, ?_⟩
      unfold GkrLayerState.Complete
      refine ⟨?_, ?_⟩
      · change state.layer - 2 ≤ depth
        omega
      have complete := gkrRounds_complete depth (depth - state.layer)
        (fun s i => (leaves[s][i]?.getD one).toField) state.point state.writer.sample.1
        children state.writer.sample.2 rounds
        (rounds.children.toArray.foldl (fun w tail => w.writeAll tail.toArray) rounds.writer).sample.1
        (rounds.children.toArray.foldl (fun w tail => w.writeAll tail.toArray) rounds.writer).sample.2.sample.1
        initial descended
      have dimension : depth - (state.layer - 2) = depth - state.layer + 2 := by omega
      simpa only [GkrLayerState.claim, dimension, Array.toList_append, List.toList_toArray,
        Vector.getElem_ofFn, Fin.getElem_fin] using complete


/-- Interpolating the two children of an odd product root gives its true one-variable claim. -/
theorem productTree_odd_children_complete (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (odd : depth % 2 = 1) (r : Scalar) :
    Protocol.GrandProduct.Claim.Holds depth 1
      (fun side i => (leaves[side][i]?.getD one).toField)
      ⟨[r.toField], fun side => (interpolate
        ((((leaves.map (productTree depth))[side])[depth - 1]!)[0]?.getD one)
        ((((leaves.map (productTree depth))[side])[depth - 1]!)[1]?.getD one) r).toField⟩ := by
  refine ⟨rfl, ?_⟩
  intro side
  dsimp only
  rw [interpolate_toField]
  have index : 2 * ((depth - 1) / 2) = depth - 1 := by omega
  have dimension : depth - (depth - 1) = 1 := by omega
  have low := productTree_even_refines depth leaves side ((depth - 1) / 2) 0 (by omega)
  have high := productTree_even_refines depth leaves side ((depth - 1) / 2) 1 (by omega)
  simp only [Vector.getElem_map, Fin.getElem_fin] at *
  rw [index, dimension] at low high
  rw [low, high]
  symm
  exact mle_singleton _ _

/-- The initial odd binary layer evaluates the protocol's two true children at its sampled coordinate. -/
theorem gkrLayer_odd_complete (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = depth) (odd : depth % 2 = 1)
    (success : gkrLayer depth (leaves.map (productTree depth)) state = .ok result) :
    result.layer = depth - 1 ∧
      result.Complete depth (fun side i => (leaves[side][i]?.getD one).toField) := by
  simp only [gkrLayer, layer, odd, beq_self_eq_true, ↓reduceIte, pure, Except.pure] at success
  cases success
  refine ⟨rfl, ?_⟩
  unfold GkrLayerState.Complete
  refine ⟨?_, ?_⟩
  · change depth - 1 ≤ depth
    omega
  have dimension : depth - (depth - 1) = 1 := by omega
  change Protocol.GrandProduct.Claim.Holds depth (depth - (depth - 1)) _ _
  rw [dimension]
  simpa only [GkrLayerState.claim, List.map_cons, List.map_nil, Vector.getElem_ofFn, Fin.getElem_fin,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] using
    productTree_odd_children_complete depth leaves odd
      ((Vector.ofFn fun s : Fin 3 =>
        #v[(((leaves.map (productTree depth))[s])[depth - 1]!)[0]?.getD one,
          (((leaves.map (productTree depth))[s])[depth - 1]!)[1]?.getD one]).toArray.foldl
        (fun w tail => w.writeAll tail.toArray) state.writer.sample.2).sample.1

/-- An even sequence of successful native layers ends at the leaf-level protocol claim. -/
theorem gkrLayers_even_complete (depth count : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = 2 * count)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) count state = .ok result) :
    result.layer = 0 ∧ result.Complete depth (fun side i => (leaves[side][i]?.getD one).toField) := by
  induction count generalizing state with
  | zero =>
    simp only [gkrLayers] at success
    cases success
    exact ⟨by simpa only [Nat.mul_zero] using layer, initial⟩
  | succ count ih =>
    simp only [gkrLayers] at success
    cases first : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e =>
      simp only [first, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨nextLayer, complete⟩ := gkrLayer_even_complete depth leaves state next initial.1
        (by omega) (by omega) fits first
      exact ih next (by omega) complete fits success

/-- The complete native layer schedule handles its odd binary head and reaches the true leaf claim. -/
theorem gkrLayers_complete (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = depth)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) ((depth + 1) / 2) state = .ok result) :
    result.layer = 0 ∧ result.Complete depth (fun side i => (leaves[side][i]?.getD one).toField) := by
  by_cases odd : depth % 2 = 1
  · have count : (depth + 1) / 2 = depth / 2 + 1 := by omega
    rw [count, gkrLayers] at success
    cases first : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e =>
      simp only [first, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨nextLayer, complete⟩ := gkrLayer_odd_complete depth leaves state next layer odd first
      exact gkrLayers_even_complete depth (depth / 2) leaves next result (by omega) complete fits success
  · have count : (depth + 1) / 2 = depth / 2 := by omega
    rw [count] at success
    exact gkrLayers_even_complete depth (depth / 2) leaves state result (by omega) initial fits success


/-- The three announced native roots form the protocol's true zero-variable starting claim. -/
theorem gkrInitial_complete (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer) :
    (GkrLayerState.mk depth #[]
      (Vector.ofFn fun side =>
        ((((leaves.map (productTree depth))[side])[depth]!)[0]?.getD one)) writer).Complete depth
      (fun side i => (leaves[side][i]?.getD one).toField) := by
  refine ⟨le_rfl, ?_⟩
  simp only [Nat.sub_self, GkrLayerState.claim, Protocol.GrandProduct.Claim.Holds]
  refine ⟨rfl, ?_⟩
  intro side
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map,
    Protocol.GrandProduct.mle_zero]
  exact productTree_root_protocol depth leaves side

/-- A successful native GKR descent exports three true leaf MLE claims at its complete recycled point. -/
theorem proveGkr_complete (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer finalWriter : Writer)
    (result : GkrResult) (success : proveGkr depth leaves writer = .ok (result, finalWriter)) :
    Protocol.GrandProduct.Claim.Holds depth depth
      (fun side i => (leaves[side][i]?.getD one).toField)
      ⟨result.point.toList.map BF64.WordExt3.toField, fun side => result.values[side].toField⟩ := by
  unfold proveGkr at success
  split at success
  · cases success
  · rename_i oversized
    have fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth := by
      have all := Array.any_eq_false.mp (Bool.eq_false_iff.mpr oversized)
      intro side
      have bound := all side.val (by simpa only [Vector.size_toArray] using side.isLt)
      simp only [Vector.getElem_toArray, decide_eq_true_eq] at bound
      exact Nat.le_of_not_lt bound
    simp only [pure, Except.pure, bind, Except.bind] at success
    split at success
    · split at success
      · cases success
      · rename_i state descended
        cases success
        obtain ⟨lastLayer, complete⟩ := gkrLayers_complete depth leaves _ state rfl
          (gkrInitial_complete depth leaves _) fits descended
        simpa only [lastLayer, Nat.sub_zero, GkrLayerState.claim] using complete.2
    · cases success

end
end LeanVmSecurity.Prover.Bus

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.DescentRefinement

/-! Honest normalized GKR messages from the executable child restrictions. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Transporting a Boolean suffix's finite coordinate type preserves its entire coordinate list. -/
theorem booleanSuffix_cast {n m : Nat} (h : n = m) (i : Nat) :
    (List.ofFn fun k : Fin n => bit i (Fin.cast h k).val) =
      List.ofFn (fun k : Fin m => bit i k.val) := by
  cases h
  rfl

/-- A restricted child entry is the original child MLE at the sampled prefix and Boolean suffix. -/
theorem childRestriction_boolean (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (restricted : ChildRestriction source point remaining values)
    (index : Fin (2 ^ remaining)) (child : Fin 4) :
    values[4 * index.val + child.val]!.toField =
      Protocol.mle (point.length + remaining) (fun i => source (child.val + 4 * i))
        (point.map BF64.WordExt3.toField ++
          List.ofFn (fun k : Fin remaining => bit index.val k.val)) := by
  have h := childRestriction_suffix source point remaining values restricted
    (List.ofFn fun k : Fin remaining => bit index.val k.val) (by simp only [List.length_ofFn]) child
  rw [mle_bits] at h
  exact h

/-- Each low or high native row is the corresponding Boolean endpoint of the next parent variable. -/
theorem childRestriction_endpoint (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (restricted : ChildRestriction source point (remaining + 1) values)
    (index : Fin (2 ^ remaining)) (endpoint : Fin 2) (child : Fin 4) :
    (values[8 * index.val + 4 * endpoint.val + child.val]?.getD one).toField =
      Protocol.mle (point.length + (remaining + 1)) (fun i => source (child.val + 4 * i))
        (point.map BF64.WordExt3.toField ++ [bit endpoint.val 0] ++
          List.ofFn (fun k : Fin remaining => bit index.val k.val)) := by
  have hs : ChildRestriction source point (1 + remaining) values := by
    simpa only [Nat.add_comm 1 remaining] using restricted
  have h := childRestriction_boolean source point (1 + remaining) values hs
    (Algebra.cubeIndex (k := 1) endpoint index) child
  rw [GrandProduct.bits_cubeIndex] at h
  have hi : 8 * index.val + 4 * endpoint.val + child.val < values.size := by
    rw [restricted.1, pow_succ]
    have := index.isLt
    have := endpoint.isLt
    have := child.isLt
    omega
  have offset : 4 * (endpoint.val + 2 ^ 1 * index.val) + child.val =
      8 * index.val + 4 * endpoint.val + child.val := by omega
  simp only [Algebra.cubeIndex_val, offset, getElem!_pos values (8 * index.val + 4 * endpoint.val + child.val) hi,
    Array.getElem?_eq_getElem hi, Option.getD_some] at h ⊢
  simpa only [Nat.add_comm 1 remaining, List.ofFn_succ, Fin.val_zero, List.ofFn_zero,
    List.append_assoc] using h

/-- The native endpoint-and-slope line is the protocol's affine endpoint interpolation. -/
theorem childLine_affine (a b : Scalar) :
    C a.toField + C (add a b).toField * X =
      GrandProduct.affinePolynomial a.toField b.toField := by
  simp only [GrandProduct.affinePolynomial, add_toField, map_add, CharTwo.sub_eq_add]
  ring

/-- The four native child lines form precisely the protocol's four-child cofactor product. -/
theorem childPolynomial_affine (a ah b bh c ch d dh : Scalar) :
    childPolynomial a (add a ah) b (add b bh) c (add c ch) d (add d dh) =
      ∏ k : Fin 4, GrandProduct.affinePolynomial
        (#[a, b, c, d][k.val]!).toField (#[ah, bh, ch, dh][k.val]!).toField := by
  rw [childPolynomial, childLine_affine, childLine_affine, childLine_affine, childLine_affine]
  simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Fin.prod_univ_zero,
    Nat.reduceAdd, mul_one]
  change GrandProduct.affinePolynomial a.toField ah.toField *
      GrandProduct.affinePolynomial b.toField bh.toField *
      GrandProduct.affinePolynomial c.toField ch.toField *
      GrandProduct.affinePolynomial d.toField dh.toField =
    GrandProduct.affinePolynomial a.toField ah.toField *
      (GrandProduct.affinePolynomial b.toField bh.toField *
        (GrandProduct.affinePolynomial c.toField ch.toField *
          GrandProduct.affinePolynomial d.toField dh.toField))
  ring

/-- The native quartic round sums the honest child-line products at every remaining Boolean suffix. -/
theorem roundPolynomial_restricted (source : Nat → E) (point : List Scalar) (remaining : Nat)
    (values : Array Scalar) (restricted : ChildRestriction source point (remaining + 1) values)
    (equalityPoint : Array Scalar) (length : equalityPoint.size = remaining) :
    roundPolynomial values (equalityTable equalityPoint) =
      ∑ i : Fin (2 ^ remaining),
        C (∏ k : Fin remaining, eqFactor equalityPoint[k.val]!.toField (bit i.val k.val)) *
          ∏ c : Fin 4, GrandProduct.affinePolynomial
            (Protocol.mle (point.length + (remaining + 1)) (fun j => source (c.val + 4 * j))
              (point.map BF64.WordExt3.toField ++ [0] ++
                List.ofFn (fun k : Fin remaining => bit i.val k.val)))
            (Protocol.mle (point.length + (remaining + 1)) (fun j => source (c.val + 4 * j))
              (point.map BF64.WordExt3.toField ++ [1] ++
                List.ofFn (fun k : Fin remaining => bit i.val k.val))) := by
  subst remaining
  rw [roundPolynomial, equalityTable_size,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have weight := equalityTable_refines equalityPoint i.val i.isLt
  rw [weight]
  apply congrArg (fun p : Polynomial E =>
    C (∏ k : Fin equalityPoint.size, eqFactor equalityPoint[k.val]!.toField (bit i.val k.val)) * p)
  rw [childPolynomial_affine]
  apply Finset.prod_congr rfl
  intro c _
  have lo := childRestriction_endpoint source point equalityPoint.size values restricted i 0 c
  have hi := childRestriction_endpoint source point equalityPoint.size values restricted i 1 c
  have endpoints := congrArg₂ GrandProduct.affinePolynomial lo hi
  fin_cases c <;> exact endpoints

/-- An extracted native equality coordinate is the same physical coordinate in the protocol list. -/
theorem extract_field_getD (point : Array Scalar) (start remaining : Nat)
    (length : point.size = start + remaining) (k : Fin remaining) :
    (point.extract start point.size)[k.val]!.toField =
      (point.toList.map BF64.WordExt3.toField).getD (start + k.val) 0 := by
  have hk : k.val < (point.extract start point.size).size := by
    simp only [Array.size_extract, Nat.min_self, length]
    omega
  have hj : start + k.val < point.size := by rw [length]; omega
  rw [getElem!_pos _ k.val hk, Array.getElem_extract,
    List.getD_eq_getElem _ _ (by simp only [List.length_map, Array.length_toList]; exact hj)]
  simp only [List.getElem_map, Array.getElem_toList]

/-- Batching the three restricted native cofactors yields the retained protocol's honest polynomial. -/
theorem roundPolynomial_honest (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled sampledPoint : Array Scalar) (children : Vector ScalarBuffer 3) (lambda : Scalar)
    (length : recycled.size = count) (active : sampledPoint.size < count)
    (restricted : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      sampledPoint.toList (count - sampledPoint.size) children[side].toArray) :
    (∑ side : Fin 3, C (lambda.toField ^ side.val) *
      roundPolynomial children[side].toArray
        (equalityTable (recycled.extract (sampledPoint.size + 1) recycled.size))) =
      GrandProduct.partialPolynomial depth count 2 leaves lambda.toField
        (recycled.toList.map BF64.WordExt3.toField) (sampledPoint.toList.map BF64.WordExt3.toField) := by
  let n := count - (sampledPoint.size + 1)
  have dimension : sampledPoint.toList.length + (n + 1) = count := by
    simp only [Array.length_toList]
    dsimp only [n]
    omega
  have tailLength : (recycled.extract (sampledPoint.size + 1) recycled.size).size = n := by
    simp only [Array.size_extract, Nat.min_self, length]
    rfl
  have rows (side : Fin 3) := roundPolynomial_restricted
    (GrandProduct.level depth (count + 2) leaves side) sampledPoint.toList n children[side].toArray
    (by convert restricted side using 1; simp only [Array.length_toList] at *; omega)
    (recycled.extract (sampledPoint.size + 1) recycled.size) tailLength
  simp only [dimension] at rows
  simp_rw [rows, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold GrandProduct.partialPolynomial
  rw [show (sampledPoint.toList.map BF64.WordExt3.toField).length = sampledPoint.size from by
    simp only [List.length_map, Array.length_toList]]
  apply Finset.sum_congr rfl
  intro i _
  have weight :
      (∏ k : Fin n, eqFactor
        (recycled.extract (sampledPoint.size + 1) recycled.size)[k.val]!.toField (bit i.val k.val)) =
      ∏ k : Fin n, eqFactor
        ((recycled.toList.map BF64.WordExt3.toField).getD (sampledPoint.size + 1 + k.val) 0)
        (bit i.val k.val) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [extract_field_getD recycled (sampledPoint.size + 1) n (by dsimp only [n]; omega) k]
  rw [weight, GrandProduct.cofactorPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro side _
  simp only [GrandProduct.childValue, show (2 : Nat) ^ 2 = 4 from rfl]
  ring_nf
  simp only [booleanSuffix_cast]
  rfl

/-- Every coefficient of the production packed, three-sided GKR message is the honest protocol tail. -/
theorem roundTailPacked_honest (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled sampledPoint : Array Scalar) (children : Vector ScalarBuffer 3) (lambda : Scalar)
    (length : recycled.size = count) (active : sampledPoint.size < count)
    (restricted : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      sampledPoint.toList (count - sampledPoint.size) children[side].toArray)
    (equality : ScalarBuffer)
    (packed : equality.toArray = equalityTable (recycled.extract (sampledPoint.size + 1) recycled.size))
    (c : Fin 4) :
    (add (roundTailPacked children[0] equality)[c]
      (mul lambda (add (roundTailPacked children[1] equality)[c]
        (mul lambda (roundTailPacked children[2] equality)[c])))).toField =
      GrandProduct.partialMessage depth count 2 leaves lambda.toField
        (recycled.toList.map BF64.WordExt3.toField) (sampledPoint.toList.map BF64.WordExt3.toField) c := by
  have h := congrArg (fun p : Polynomial E => p.coeff (c.val + 1))
    (roundPolynomial_honest depth count leaves recycled sampledPoint children lambda length active restricted)
  change _ = (GrandProduct.partialPolynomial depth count 2 leaves lambda.toField
    (recycled.toList.map BF64.WordExt3.toField) (sampledPoint.toList.map BF64.WordExt3.toField)).coeff (c.val + 1)
  rw [← h]
  simp only [add_toField, mul_toField, roundTailPacked_eq, packed]
  simp_rw [roundTail_coefficient]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Fin.sum_univ_succ,
    Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero, Nat.reduceAdd, pow_zero, one_mul,
    pow_one, add_zero, Fin.getElem_fin]
  ring

/-- The retained protocol's honest coefficient block at a concrete parent challenge prefix. -/
def honestGkrCoefficients (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled sampledPoint : Array Scalar) (lambda : Scalar) : Array Scalar :=
  Array.ofFn fun c : Fin 4 => BF64.WordExt3.ofField
    (GrandProduct.partialMessage depth count 2 leaves lambda.toField
      (recycled.toList.map BF64.WordExt3.toField) (sampledPoint.toList.map BF64.WordExt3.toField) c)

/-- Send the retained honest GKR message and sample its next parent coordinate. -/
def honestGkrRound (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (state : Array Scalar × Writer) :
    Array Scalar × Writer :=
  let (r, writer) := (state.2.writeAll (honestGkrCoefficients depth count leaves recycled state.1 lambda)).sample
  (state.1.push r, writer)

/-- Execute the retained honest message strategy for an ordered sequence of parent coordinates. -/
def honestGkrRounds (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) : Nat → (Array Scalar × Writer) → Array Scalar × Writer
  | 0, state => state
  | rounds + 1, state =>
    honestGkrRounds depth count leaves recycled lambda rounds
      (honestGkrRound depth count leaves recycled lambda state)

set_option maxHeartbeats 800000 in
/-- One successful executable GKR round has the exact honest message, challenge, and writer transition. -/
theorem gkrRound_honest (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (state result : GkrRoundState)
    (length : recycled.size = count) (active : state.point.size < count)
    (restricted : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      state.point.toList (count - state.point.size) state.children[side].toArray)
    (success : gkrRound recycled lambda state state.point.size = .ok result) :
    (result.point, result.writer) =
      honestGkrRound depth count leaves recycled lambda (state.point, state.writer) := by
  cases packed : ScalarBuffer.ofArray
      (equalityTable (recycled.extract (state.point.size + 1) recycled.size)) with
  | error e =>
    simp only [gkrRound, packed, bind, Except.bind] at success
    cases success
  | ok equality =>
    have coefficients :
        (Array.ofFn fun c : Fin 4 =>
          add ((state.children.map fun tree => roundTailPacked tree equality)[0])[c]
            (mul lambda (add ((state.children.map fun tree => roundTailPacked tree equality)[1])[c]
              (mul lambda ((state.children.map fun tree => roundTailPacked tree equality)[2])[c])))) =
        honestGkrCoefficients depth count leaves recycled state.point lambda := by
      apply Array.ext
      · simp only [Array.size_ofFn, honestGkrCoefficients]
      · intro c hc hd
        have hc : c < 4 := by simpa only [Array.size_ofFn] using hc
        simp only [Array.getElem_ofFn, honestGkrCoefficients, Fin.getElem_fin, Vector.getElem_map]
        apply BF64.WordExt3.toField_injective
        rw [BF64.WordExt3.toField_ofField]
        exact roundTailPacked_honest depth count leaves recycled state.point state.children lambda
          length active restricted equality (ScalarBuffer.ofArray_refines _ equality packed) ⟨c, hc⟩
    simp only [gkrRound, packed, bind, Except.bind, pure, Except.pure] at success
    cases success
    simp only [honestGkrRound, coefficients]

/-- Every prefix of the executable GKR loop sends exactly the retained honest messages and challenges. -/
theorem gkrRounds_range_honest (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (rounds first : Nat)
    (state result : GkrRoundState) (length : recycled.size = count)
    (sampledPoint : state.point.size = first) (inside : first + rounds ≤ count)
    (restricted : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      state.point.toList (count - state.point.size) state.children[side].toArray)
    (success : (List.range' first rounds).foldlM (gkrRound recycled lambda) state = .ok result) :
    (result.point, result.writer) =
      honestGkrRounds depth count leaves recycled lambda rounds (state.point, state.writer) := by
  induction rounds generalizing first state with
  | zero =>
    simp only [List.range'_zero, List.foldlM_nil, pure] at success
    cases success
    rfl
  | succ rounds ih =>
    rw [List.range'_succ, List.foldlM_cons] at success
    cases step : gkrRound recycled lambda state first with
    | error e =>
      simp only [step, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      have honest := gkrRound_honest depth count leaves recycled lambda state next length
        (by omega) restricted (by simpa only [sampledPoint] using step)
      obtain ⟨r, point, columns⟩ := gkrRound_restricts
        (GrandProduct.level depth (count + 2) leaves) recycled lambda
        (count - (first + 1)) first state next
        (by intro side; convert restricted side using 1; omega) step
      have nextPrefix : next.point.size = first + 1 := by
        rw [point, Array.size_push, sampledPoint]
      have terminal := ih (first + 1) next nextPrefix (by omega)
        (by simpa only [nextPrefix] using columns) success
      rw [terminal]
      change honestGkrRounds depth count leaves recycled lambda rounds (next.point, next.writer) = _
      rw [honest]
      rfl

/-- A complete executable radix-four sumcheck has the retained protocol's exact honest transcript. -/
theorem gkrRounds_honest (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (children : Vector ScalarBuffer 3)
    (writer : Writer) (result : GkrRoundState) (length : recycled.size = count)
    (initial : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      [] count children[side].toArray)
    (success : gkrRounds recycled lambda count ⟨children, #[], writer⟩ = .ok result) :
    (result.point, result.writer) =
      honestGkrRounds depth count leaves recycled lambda count (#[], writer) := by
  apply gkrRounds_range_honest depth count leaves recycled lambda count 0
    ⟨children, #[], writer⟩ result length rfl (by omega)
  · simpa only [Array.toList_empty, Array.size_empty, Nat.sub_zero] using initial
  · simpa only [gkrRounds, List.range_eq_range'] using success

end
end LeanVmSecurity.Prover.Bus

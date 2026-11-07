/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Form
public import LeanVmSecurity.Prover.Bus.Gkr
public import LeanVmSecurity.Protocol.GrandProduct

/-! Refinement of the identity-padded product-tree construction, including the odd binary root. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
noncomputable section

/-- Native four-child contraction agrees with identity-padded field multiplication at every index. -/
theorem products_refines (values : Array Scalar) (i : Nat) :
    ((products values)[i]?.getD one).toField =
      ∏ c : Fin 4, (values[4 * i + c.val]?.getD one).toField := by
  by_cases hi : i < (values.size + 3) / 4
  · rw [Array.getElem?_eq_getElem (by simpa only [products, Array.size_ofFn] using hi)]
    simp only [products, Option.getD_some, Array.getElem_ofFn, mul_toField,
      Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl)]
    ring
  · have he : (products values)[i]? = none := by
      exact Array.getElem?_eq_none (by simp only [products, Array.size_ofFn]; omega)
    rw [he, Option.getD_none, one_toField]
    symm
    apply Finset.prod_eq_one
    intro c _
    rw [Array.getElem?_eq_none (by omega), Option.getD_none, one_toField]

/-- Group a consecutive block into equally sized child blocks. -/
private theorem block_product (f : Nat → E) (arity n i : Nat) :
    (∏ a : Fin arity, ∏ b : Fin n, f ((arity * i + a.val) * n + b.val)) =
      ∏ k : Fin (arity * n), f (i * (arity * n) + k.val) := by
  rw [← Fintype.prod_prod_type' (fun a : Fin arity => fun b : Fin n =>
    f ((arity * i + a.val) * n + b.val))]
  apply Fintype.prod_equiv finProdFinEquiv
  intro x
  apply congrArg f
  change (arity * i + x.1.val) * n + x.2.val =
    i * (arity * n) + (x.2.val + n * x.1.val)
  ring

/-- Repeated four-child contraction equals the product of each original leaf block. -/
private theorem iterated_products_refines (leaves : Array Scalar) (j i : Nat) :
    (((products^[j]) leaves)[i]?.getD one).toField =
      ∏ k : Fin (4 ^ j), (leaves[i * 4 ^ j + k.val]?.getD one).toField := by
  induction j generalizing i with
  | zero =>
    change _ = ∏ k : Fin 1, (leaves[i * 1 + k.val]?.getD one).toField
    rw [Fin.prod_univ_one]
    simp only [Function.iterate_zero_apply, Fin.val_zero, Nat.mul_one, Nat.add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', products_refines]
    simp_rw [ih]
    rw [block_product (fun k => (leaves[k]?.getD one).toField) 4 (4 ^ j) i]
    have hpow : 4 ^ (j + 1) = 4 * 4 ^ j := pow_succ' 4 j
    apply Fintype.prod_equiv (finCongr hpow.symm)
    intro k
    change (leaves[i * (4 * 4 ^ j) + k.val]?.getD one).toField =
      (leaves[i * 4 ^ (j + 1) + k.val]?.getD one).toField
    rw [hpow]

/-- Every populated even tree level is the corresponding iterate of four-child contraction. -/
private theorem productLevels_prefix (depth : Nat) (leaves : Array Scalar) (n : Nat)
    (hn : n ≤ depth / 2) :
    let levels := (List.range n).foldl (fun levels j =>
      levels.set! (2 * j + 2) (products levels[2 * j]!))
      ((Array.replicate (depth + 1) #[]).set! 0 leaves)
    levels.size = depth + 1 ∧
      ∀ k ≤ n, levels[2 * k]! = (products^[k]) leaves := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Array.size_set!, Array.size_replicate]
    refine ⟨True.intro, ?_⟩
    intro k hk
    have he : k = 0 := by omega
    subst k
    rw [Array.getElem!_set!_self _ _ _ (by simp only [Array.size_replicate]; omega)]
    rfl
  | succ n ih =>
    have prev := ih (by omega)
    dsimp only at prev
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    refine ⟨by simpa only [Array.size_set!] using prev.1, ?_⟩
    intro k hk
    by_cases he : k = n + 1
    · subst k
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        Array.getElem!_set!_self _ _ _ (by rw [prev.1]; omega), prev.2 n (by omega),
        Function.iterate_succ_apply']
    · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      exact prev.2 k (by omega)

/-- The tree construction retains its ordered even-level accumulator and optional binary root. -/
private theorem productTree_as_fold (depth : Nat) (leaves : Array Scalar) :
    productTree depth leaves =
      let levels := (List.range (depth / 2)).foldl (fun levels j =>
        levels.set! (2 * j + 2) (products levels[2 * j]!))
        ((Array.replicate (depth + 1) #[]).set! 0 leaves)
      if depth % 2 == 1 then
        let children := levels[depth - 1]!
        levels.set! depth #[mul (children[0]?.getD one) (children[1]?.getD one)]
      else levels := by
  simp only [productTree, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind,
    ← List.range_eq_range']
  split_ifs <;> rfl

/-- Every even level produced by the actual loop is the iterated four-child contraction. -/
theorem productTree_even (depth : Nat) (leaves : Array Scalar) (k : Nat)
    (hk : k ≤ depth / 2) :
    (productTree depth leaves)[2 * k]! = (products^[k]) leaves := by
  have hp := productLevels_prefix depth leaves (depth / 2) le_rfl
  rw [productTree_as_fold]
  split_ifs with odd
  · have odd' : depth % 2 = 1 := by simpa only [beq_iff_eq] using odd
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
    exact hp.2 k hk
  · exact hp.2 k hk

/-- Every even native level is the retained protocol's consecutive-leaf product level. -/
theorem productTree_even_refines (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (side : Fin 3) (k i : Nat) (hk : k ≤ depth / 2) :
    (((productTree depth leaves[side])[2 * k]!)[i]?.getD one).toField =
      Protocol.GrandProduct.level depth (depth - 2 * k)
        (fun s j => (leaves[s][j]?.getD one).toField) side i := by
  rw [productTree_even depth leaves[side] k hk, iterated_products_refines]
  have he : depth - (depth - 2 * k) = 2 * k := by omega
  have hp : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; rfl
  unfold Protocol.GrandProduct.level
  have hpow : 2 ^ (depth - (depth - 2 * k)) = 4 ^ k := by rw [he, hp]
  apply Fintype.prod_equiv (finCongr hpow.symm)
  intro b
  change (leaves[side][i * 4 ^ k + b.val]?.getD one).toField =
    (leaves[side][i * 2 ^ (depth - (depth - 2 * k)) + b.val]?.getD one).toField
  rw [hpow]

/-- The native root is the complete implicit-one product at both even and odd depths. -/
theorem productTree_root_refines (depth : Nat) (leaves : Array Scalar) :
    (((productTree depth leaves)[depth]!)[0]?.getD one).toField =
      ∏ b : Fin (2 ^ depth), (leaves[b.val]?.getD one).toField := by
  by_cases odd : depth % 2 = 1
  · rw [productTree_as_fold]
    have pref := productLevels_prefix depth leaves (depth / 2) le_rfl
    dsimp only at pref
    simp only [odd, beq_self_eq_true, ↓reduceIte]
    rw [Array.getElem!_set!_self _ _ _ (by rw [pref.1]; omega)]
    have hb : depth - 1 = 2 * (depth / 2) := by omega
    rw [hb, pref.2 (depth / 2) le_rfl]
    change (mul (((products^[depth / 2]) leaves)[0]?.getD one)
      (((products^[depth / 2]) leaves)[1]?.getD one)).toField = _
    rw [mul_toField, iterated_products_refines, iterated_products_refines]
    have pair :
        (∏ k : Fin (4 ^ (depth / 2)), (leaves[0 * 4 ^ (depth / 2) + k.val]?.getD one).toField) *
          (∏ k : Fin (4 ^ (depth / 2)), (leaves[1 * 4 ^ (depth / 2) + k.val]?.getD one).toField) =
          ∏ a : Fin 2, ∏ b : Fin (4 ^ (depth / 2)),
            (leaves[(2 * 0 + a.val) * 4 ^ (depth / 2) + b.val]?.getD one).toField := by
      rw [Fin.prod_univ_two]
      rfl
    rw [pair, block_product (fun k => (leaves[k]?.getD one).toField) 2 (4 ^ (depth / 2)) 0]
    have hd : depth = 2 * (depth / 2) + 1 := by omega
    have hp : 2 ^ depth = 2 * 4 ^ (depth / 2) := by
      conv_lhs => rw [hd, pow_succ', pow_mul]
      rfl
    apply Fintype.prod_equiv (finCongr hp.symm)
    intro k
    change (leaves[0 * _ + k.val]?.getD one).toField = (leaves[k.val]?.getD one).toField
    simp only [Nat.zero_mul, Nat.zero_add]
  · have hd : depth = 2 * (depth / 2) := by omega
    have hh : (productTree depth leaves)[depth]! = (products^[depth / 2]) leaves := by
      conv_lhs => arg 2; rw [hd]
      exact productTree_even depth leaves (depth / 2) le_rfl
    rw [hh, iterated_products_refines]
    have hp : 2 ^ depth = 4 ^ (depth / 2) := by
      conv_lhs => rw [hd, pow_mul]
      rfl
    apply Fintype.prod_equiv (finCongr hp.symm)
    intro k
    change (leaves[0 * _ + k.val]?.getD one).toField = (leaves[k.val]?.getD one).toField
    simp only [Nat.zero_mul, Nat.zero_add]

/-- The announced root is exactly the retained product-tree protocol's zero-variable level. -/
theorem productTree_root_protocol (depth : Nat) (leaves : Vector (Array Scalar) 3) (side : Fin 3) :
    (((productTree depth leaves[side])[depth]!)[0]?.getD one).toField =
      Protocol.GrandProduct.level depth 0
        (fun s j => (leaves[s][j]?.getD one).toField) side 0 := by
  simpa only [Protocol.GrandProduct.level, Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
    using productTree_root_refines depth leaves[side]


/-- Four-child contractions preserve a finite prefix bound, including incomplete last groups. -/
private theorem iterated_products_size (leaves : Array Scalar) (count capacity : Nat)
    (fits : leaves.size ≤ 4 ^ count * capacity) :
    ((products^[count]) leaves).size ≤ capacity := by
  induction count generalizing leaves with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using fits
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [products, Array.size_ofFn]
    have power : 4 ^ (count + 1) * capacity = 4 * (4 ^ count * capacity) := by
      rw [pow_succ]
      ring
    rw [power] at fits
    omega

/-- A bounded leaf prefix gives a bounded explicit prefix at every even native product level. -/
theorem productTree_even_size (depth : Nat) (leaves : Array Scalar) (k : Nat)
    (level : 2 * k ≤ depth) (fits : leaves.size ≤ 2 ^ depth) :
    ((productTree depth leaves)[2 * k]!).size ≤ 2 ^ (depth - 2 * k) := by
  rw [productTree_even depth leaves k (by omega)]
  apply iterated_products_size
  have power : 4 ^ k * 2 ^ (depth - 2 * k) = 2 ^ depth := by
    have four : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
    rw [four, ← pow_add, show 2 * k + (depth - 2 * k) = depth by omega]
  rw [power]
  exact fits

end
end LeanVmSecurity.Prover.Bus

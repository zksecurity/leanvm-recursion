/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeRefinement
public import LeanVmSecurity.Prover.Pcs

/-! Boolean-table interpretations of the native PCS driver. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Consing a Boolean coordinate places it in the least significant index bit. -/
theorem cubeIndex_cons (n : Nat) (b : Bool) (u : Whir.Cube n) :
    (LeanVmSecurity.Pcs.cubeIndex (n+1) (Fin.cons b u)).val =
      b.toNat + 2 * (LeanVmSecurity.Pcs.cubeIndex n u).val := by
  let index := LeanVmSecurity.Pcs.cubeIndex n u
  have bound : Nat.bit b index.val < 2^(n+1) := by
    have hi : index.val < 2^n := index.isLt
    cases b <;> simp only [Nat.bit_false, Nat.bit_true, pow_succ] <;> omega
  have same : LeanVmSecurity.Pcs.cubeIndex (n+1) (Fin.cons b u) =
      ⟨Nat.bit b index.val, bound⟩ := by
    apply LeanVmSecurity.Pcs.mask_injective
    rw [LeanVmSecurity.Pcs.mask_cubeIndex]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, LeanVmSecurity.Pcs.mask, Fin.val_zero, Nat.testBit_bit_zero]
    · simp only [Fin.cons_succ, LeanVmSecurity.Pcs.mask, Fin.val_succ, Nat.testBit_bit_succ]
      exact (congrFun (LeanVmSecurity.Pcs.mask_cubeIndex n u) j).symm
  rw [same]
  change Nat.bit b index.val = b.toNat + 2 * index.val
  cases b <;> simp only [Nat.bit_false, Nat.bit_true, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Interpret a native adjacent-order array as a Boolean table over the extension field. -/
def arrayTable (n : Nat) (values : Array Scalar) : Whir.Table E n :=
  fun u => values[(LeanVmSecurity.Pcs.cubeIndex n u).val]!.toField

/-- Interpret both transmitted native coefficients as a protocol quadratic. -/
def quadratic (table weight : Array Scalar) (width : Nat) : Whir.Quadratic E :=
  ((round table weight width)[0]!.toField, fun _ => (round table weight width)[1]!.toField)

/-- Accumulation interprets as the full pointwise combination of Boolean weight tables. -/
theorem arrayTable_accumulate (n : Nat) (weight incoming : Array Scalar) (scale : Scalar)
    (size : weight.size = 2^n) :
    arrayTable n (accumulate weight incoming scale) =
      fun u => arrayTable n weight u + scale.toField * arrayTable n incoming u := by
  funext u
  let index := LeanVmSecurity.Pcs.cubeIndex n u
  have valid : index.val < weight.size := by rw [size]; exact index.isLt
  exact accumulate_refines weight incoming scale ⟨index.val, valid⟩

/-- A one-coordinate split is the usual Boolean cons, including dimension transport. -/
theorem first_split (n : Nat) (b : Bool) (u : Whir.Cube n) :
    (Fin.addCases (fun _ : Fin 1 => b) u : Whir.Cube (1+n)) ∘
      Fin.cast (show n+1 = 1+n by omega) = Fin.cons b u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Fin.addCases (fun _ : Fin 1 => b) u 0 = b
    rfl
  · have cast : Fin.cast (show n+1 = 1+n by omega) j.succ = Fin.natAdd 1 j := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      omega
    dsimp only [Function.comp_def]
    rw [cast, Fin.addCases_right, Fin.cons_succ]

/-- Dimension transport changes neither the physical Boolean index nor its bits. -/
theorem cubeIndex_cast {n m : Nat} (h : n = m) (u : Whir.Cube n) :
    (LeanVmSecurity.Pcs.cubeIndex m (u ∘ Fin.cast h.symm)).val =
      (LeanVmSecurity.Pcs.cubeIndex n u).val := by
  subst m
  rfl

/-- Dimension transport preserves the native interpretation's complete coordinate lookup. -/
theorem arrayTable_cast {n m : Nat} (h : n = m) (values : Array Scalar) :
    Whir.castTable h (arrayTable n values) = arrayTable m values := by
  subst m
  rfl

/-- The first protocol slice occupies the low numeric bit for every lane/tail split. -/
theorem first_index (lanes vars : Nat) (b : Bool) (u : Whir.Cube (lanes+vars)) :
    (LeanVmSecurity.Pcs.cubeIndex ((lanes+1)+vars)
      ((Fin.addCases (fun _ : Fin 1 => b) u) ∘
        Fin.cast (show (lanes+1)+vars = 1+(lanes+vars) by omega))).val =
      b.toNat + 2 * (LeanVmSecurity.Pcs.cubeIndex (lanes+vars) u).val := by
  have dim : (lanes+1)+vars = (lanes+vars)+1 := by omega
  rw [← cubeIndex_cast dim]
  have same :
      (((Fin.addCases (fun _ : Fin 1 => b) u) ∘
        Fin.cast (show (lanes+1)+vars = 1+(lanes+vars) by omega)) ∘ Fin.cast dim.symm) =
      (Fin.addCases (fun _ : Fin 1 => b) u) ∘
        Fin.cast (show (lanes+vars)+1 = 1+(lanes+vars) by omega) := by
    funext i
    apply congrArg (Fin.addCases (fun _ : Fin 1 => b) u)
    apply Fin.ext
    rfl
  rw [same, first_split, cubeIndex_cons]

/-- The actual adjacent witness fold is the protocol's first-coordinate restriction. -/
theorem adjacent_fold_table (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (r : Scalar) :
    arrayTable (lanes+vars) (fold table weight 1 r).1 =
      Whir.foldMessageOne (lanes := lanes) (vars := vars) (arrayTable ((lanes+1)+vars) table) r.toField := by
  have count : table.size / (2*1) * 1 = 2^(lanes+vars) := by
    rw [size, show (lanes+1)+vars = (lanes+vars)+1 by omega, pow_succ]
    omega
  funext u
  let index := LeanVmSecurity.Pcs.cubeIndex (lanes+vars) u
  have valid : index.val < table.size / (2*1) * 1 := by rw [count]; exact index.isLt
  have restriction := fold_table table weight 1 r ⟨index.val, valid⟩
  change ((fold table weight 1 r).1)[index.val]!.toField = _
  rw [restriction, Whir.foldMessageOne_apply]
  simp only [Whir.castTable, arrayTable, first_index,
    Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.div_one, Nat.mod_one,
    Nat.mul_one, Nat.add_zero]
  simp only [index, Nat.add_comm]

/-- The actual adjacent accumulated-weight fold obeys the same protocol restriction. -/
theorem adjacent_fold_weight (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (r : Scalar) :
    arrayTable (lanes+vars) (fold table weight 1 r).2 =
      Whir.foldMessageOne (lanes := lanes) (vars := vars) (arrayTable ((lanes+1)+vars) weight) r.toField := by
  have count : table.size / (2*1) * 1 = 2^(lanes+vars) := by
    rw [size, show (lanes+1)+vars = (lanes+vars)+1 by omega, pow_succ]
    omega
  funext u
  let index := LeanVmSecurity.Pcs.cubeIndex (lanes+vars) u
  have valid : index.val < table.size / (2*1) * 1 := by rw [count]; exact index.isLt
  have restriction := fold_weight table weight 1 r ⟨index.val, valid⟩
  change ((fold table weight 1 r).2)[index.val]!.toField = _
  rw [restriction, Whir.foldMessageOne_apply]
  simp only [Whir.castTable, arrayTable, first_index,
    Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.div_one, Nat.mod_one,
    Nat.mul_one, Nat.add_zero]
  simp only [index, Nat.add_comm]

/-- Native adjacent messages are the complete honest compressed WHIR quadratic. -/
theorem adjacent_round (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) :
    quadratic table weight 1 =
      CompStark.Pcs.honestRound (lanes := lanes) (vars := vars)
        (arrayTable ((lanes+1)+vars) weight) (arrayTable ((lanes+1)+vars) table) := by
  have count : table.size / (2*1) * 1 = 2^(lanes+vars) := by
    rw [size, show (lanes+1)+vars = (lanes+vars)+1 by omega, pow_succ]
    omega
  unfold quadratic
  apply Prod.ext
  · rw [round_constant]
    simp only [CompStark.Pcs.honestRound, Whir.castTable,
      arrayTable, first_index, Bool.toNat_false, Nat.zero_add]
    apply Fintype.sum_equiv ((finCongr count).trans (LeanVmSecurity.Pcs.cubeEquiv (lanes+vars)))
    intro i
    simp only [Equiv.trans_apply, LeanVmSecurity.Pcs.cubeEquiv_apply]
    rw [show LeanVmSecurity.Pcs.cubeIndex (lanes+vars) (LeanVmSecurity.Pcs.mask (lanes+vars) ((finCongr count) i)) =
      (finCongr count) i from (LeanVmSecurity.Pcs.cubeEquiv (lanes+vars)).symm_apply_apply _]
    simp only [CompStark.Pcs.roundLow, Nat.div_one, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    exact mul_comm _ _
  · funext c
    rw [round_quadratic]
    simp only [CompStark.Pcs.honestRound, Whir.castTable,
      arrayTable, first_index, Bool.toNat_false, Bool.toNat_true,
      Nat.zero_add, CharTwo.sub_eq_add]
    apply Fintype.sum_equiv ((finCongr count).trans (LeanVmSecurity.Pcs.cubeEquiv (lanes+vars)))
    intro i
    simp only [Equiv.trans_apply, LeanVmSecurity.Pcs.cubeEquiv_apply]
    rw [show LeanVmSecurity.Pcs.cubeIndex (lanes+vars) (LeanVmSecurity.Pcs.mask (lanes+vars) ((finCongr count) i)) =
      (finCongr count) i from (LeanVmSecurity.Pcs.cubeEquiv (lanes+vars)).symm_apply_apply _]
    simp only [CompStark.Pcs.roundLow, CompStark.Pcs.roundHigh,
      Nat.div_one, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    simp only [finCongr_apply_coe, Nat.add_comm]
    ring

/-- Reconstructing a native quadratic advances the actual folded weighted inner product. -/
theorem adjacent_round_eval (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (r : Scalar) :
    Whir.evalQuadratic (CompStark.Pcs.dot (arrayTable ((lanes+1)+vars) weight) (arrayTable ((lanes+1)+vars) table))
      (quadratic table weight 1) r.toField =
      CompStark.Pcs.dot (arrayTable (lanes+vars) (fold table weight 1 r).2)
        (arrayTable (lanes+vars) (fold table weight 1 r).1) := by
  rw [adjacent_round lanes vars table weight size, CompStark.Pcs.honestRound_eval (lanes := lanes) (vars := vars),
    adjacent_fold_table lanes vars table weight size r, adjacent_fold_weight lanes vars table weight size r]

/-- The three native introductions combine to the actual nonterminal accumulated round. -/
theorem adjacent_boundary (lanes vars : Nat) (table residual ood query : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (weightSize : residual.size = 2^((lanes+1)+vars)) (lambda : Scalar) :
    Compiled.combineQuadratic (quadratic table residual 1) (quadratic table ood 1)
      (quadratic table query 1) lambda.toField =
      quadratic table (accumulate (accumulate residual ood lambda) query (mul lambda lambda)) 1 := by
  have accumulatedSize : (accumulate residual ood lambda).size = 2^((lanes+1)+vars) := by
    simpa only [accumulate, Vector.size_toArray] using weightSize
  simp only [adjacent_round lanes vars table _ size,
    arrayTable_accumulate ((lanes+1)+vars) _ _ _ accumulatedSize,
    arrayTable_accumulate ((lanes+1)+vars) _ _ _ weightSize, mul_toField]
  simpa only [pow_two] using
    Pcs.boundaryIntroduction_eq (lanes := lanes) (vars := vars)
      (arrayTable ((lanes+1)+vars) residual) (arrayTable ((lanes+1)+vars) ood)
      (arrayTable ((lanes+1)+vars) query) (arrayTable ((lanes+1)+vars) table) lambda.toField

/-- The two terminal introductions combine to the actual closing accumulated round. -/
theorem adjacent_last_boundary (lanes vars : Nat) (table residual query : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (weightSize : residual.size = 2^((lanes+1)+vars)) (lambda : Scalar) :
    Compiled.combineLastQuadratic (quadratic table residual 1) (quadratic table query 1)
      lambda.toField = quadratic table (accumulate residual query lambda) 1 := by
  simp only [adjacent_round lanes vars table _ size, arrayTable_accumulate ((lanes+1)+vars) _ _ _ weightSize]
  exact Pcs.lastIntroduction_eq (lanes := lanes) (vars := vars) _ _ _ _

/-- Interpret lane-major native storage with the lane coordinates preceding the tail. -/
def blockedTable (lanes vars : Nat) (values : Array Scalar) : Whir.Table E (lanes+vars) :=
  fun u => values[(LeanVmSecurity.Pcs.cubeIndex lanes (fun i => u (Fin.castAdd vars i))).val * 2^vars +
    (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd lanes i))).val]!.toField

/-- A split Boolean vertex selects its exact lane-major native coordinate. -/
theorem blockedTable_append (lanes vars : Nat) (values : Array Scalar)
    (row : Whir.Cube lanes) (column : Whir.Cube vars) :
    blockedTable lanes vars values (Fin.addCases row column) =
      values[(LeanVmSecurity.Pcs.cubeIndex lanes row).val * 2^vars +
        (LeanVmSecurity.Pcs.cubeIndex vars column).val]!.toField := by
  simp only [blockedTable, Fin.addCases_left, Fin.addCases_right]

/-- Removing the empty lane block leaves the ordinary adjacent native table. -/
theorem blockedTable_zero (vars : Nat) (values : Array Scalar) :
    Whir.castTable (Nat.zero_add vars) (blockedTable 0 vars values) = arrayTable vars values := by
  funext u
  simp only [Whir.castTable, blockedTable, arrayTable]
  change values[0 * 2^vars + (LeanVmSecurity.Pcs.cubeIndex vars
    (fun i => u (Fin.cast (Nat.zero_add vars) (Fin.natAdd 0 i)))).val]!.toField = _
  have same : (fun i : Fin vars => u (Fin.cast (Nat.zero_add vars) (Fin.natAdd 0 i))) = u := by
    funext i
    apply congrArg u
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add]
  rw [same]
  simp only [Nat.zero_mul, Nat.zero_add]

/-- Numeric lane-major indices enumerate every split Boolean vertex once. -/
def blockedEquiv (lanes vars : Nat) : Fin (2^lanes*2^vars) ≃ Whir.Cube (lanes+vars) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (LeanVmSecurity.Pcs.cubeEquiv lanes) (LeanVmSecurity.Pcs.cubeEquiv vars)).trans
      (Whir.splitCubeEquiv lanes vars).symm)

/-- The inverse split enumeration is the physical lane-major array address. -/
theorem blockedEquiv_symm_val (lanes vars : Nat) (u : Whir.Cube (lanes+vars)) :
    ((blockedEquiv lanes vars).symm u).val =
      (LeanVmSecurity.Pcs.cubeIndex lanes (fun i => u (Fin.castAdd vars i))).val * 2^vars +
        (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd lanes i))).val := by
  change (LeanVmSecurity.Pcs.cubeIndex vars (fun i => u (Fin.natAdd lanes i))).val +
    2^vars * (LeanVmSecurity.Pcs.cubeIndex lanes (fun i => u (Fin.castAdd vars i))).val = _
  ring

/-- A complete blocked pair table has exactly one pair per remaining lane. -/
theorem blocked_rows (lanes vars : Nat) (table : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) :
    table.size / (2*2^vars) = 2^lanes := by
  rw [size, pow_add, pow_succ, Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

/-- The actual blocked witness fold restricts the first lane coordinate. -/
theorem blocked_fold_table (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (r : Scalar) :
    blockedTable lanes vars (fold table weight (2^vars) r).1 =
      Whir.foldMessageOne (blockedTable (lanes+1) vars table) r.toField := by
  have rows := blocked_rows lanes vars table size
  funext u
  obtain ⟨⟨row, column⟩, rfl⟩ := (Whir.splitCubeEquiv lanes vars).symm.surjective u
  let lane := LeanVmSecurity.Pcs.cubeIndex lanes row
  let col := LeanVmSecurity.Pcs.cubeIndex vars column
  have positive := Nat.two_pow_pos vars
  have valid : lane.val * 2^vars + col.val < table.size / (2*2^vars) * 2^vars := by
    rw [rows]
    have step := Nat.mul_le_mul_right (2^vars) (show lane.val+1 ≤ 2^lanes from lane.isLt)
    have := col.isLt
    nlinarith
  have restriction := fold_table table weight (2^vars) r ⟨_, valid⟩
  change blockedTable lanes vars (fold table weight (2^vars) r).1 (Fin.addCases row column) =
    Whir.foldMessageOne (blockedTable (lanes+1) vars table) r.toField (Fin.addCases row column)
  rw [blockedTable_append, restriction, Whir.foldMessageOne_apply,
    Whir.castTable_first_split, Whir.castTable_first_split,
    blockedTable_append, blockedTable_append, cubeIndex_cons, cubeIndex_cons]
  have div : (lane.val * 2^vars + col.val) / 2^vars = lane.val := by
    rw [Nat.mul_comm lane.val (2^vars), Nat.mul_add_div positive,
      Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have mod : (lane.val * 2^vars + col.val) % 2^vars = col.val := by
    exact Nat.mul_add_mod_of_lt col.isLt
  simp only [div, mod, Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
  simp only [lane, col, Nat.add_comm]

/-- The actual blocked weight fold restricts the first lane coordinate. -/
theorem blocked_fold_weight (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) (r : Scalar) :
    blockedTable lanes vars (fold table weight (2^vars) r).2 =
      Whir.foldMessageOne (blockedTable (lanes+1) vars weight) r.toField := by
  have rows := blocked_rows lanes vars table size
  funext u
  obtain ⟨⟨row, column⟩, rfl⟩ := (Whir.splitCubeEquiv lanes vars).symm.surjective u
  let lane := LeanVmSecurity.Pcs.cubeIndex lanes row
  let col := LeanVmSecurity.Pcs.cubeIndex vars column
  have positive := Nat.two_pow_pos vars
  have valid : lane.val * 2^vars + col.val < table.size / (2*2^vars) * 2^vars := by
    rw [rows]
    have step := Nat.mul_le_mul_right (2^vars) (show lane.val+1 ≤ 2^lanes from lane.isLt)
    have := col.isLt
    nlinarith
  have restriction := fold_weight table weight (2^vars) r ⟨_, valid⟩
  change blockedTable lanes vars (fold table weight (2^vars) r).2 (Fin.addCases row column) =
    Whir.foldMessageOne (blockedTable (lanes+1) vars weight) r.toField (Fin.addCases row column)
  rw [blockedTable_append, restriction, Whir.foldMessageOne_apply,
    Whir.castTable_first_split, Whir.castTable_first_split,
    blockedTable_append, blockedTable_append, cubeIndex_cons, cubeIndex_cons]
  have div : (lane.val * 2^vars + col.val) / 2^vars = lane.val := by
    rw [Nat.mul_comm lane.val (2^vars), Nat.mul_add_div positive,
      Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have mod : (lane.val * 2^vars + col.val) % 2^vars = col.val := by
    exact Nat.mul_add_mod_of_lt col.isLt
  simp only [div, mod, Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
  simp only [lane, col, Nat.add_comm]

/-- Native blocked messages are honest WHIR quadratics in the lane-first coordinate split. -/
theorem blocked_round (lanes vars : Nat) (table weight : Array Scalar)
    (size : table.size = 2^((lanes+1)+vars)) :
    quadratic table weight (2^vars) =
      CompStark.Pcs.honestRound (blockedTable (lanes+1) vars weight)
        (blockedTable (lanes+1) vars table) := by
  have rows := blocked_rows lanes vars table size
  have count : table.size / (2*2^vars) * 2^vars = 2^lanes*2^vars := by rw [rows]
  have inverse (n : Nat) (i : Fin (2^n)) :
      LeanVmSecurity.Pcs.cubeIndex n (LeanVmSecurity.Pcs.mask n i) = i :=
    (LeanVmSecurity.Pcs.cubeEquiv n).symm_apply_apply i
  unfold quadratic
  apply Prod.ext
  · rw [round_constant]
    simp only [CompStark.Pcs.honestRound]
    apply Fintype.sum_equiv ((finCongr count).trans (blockedEquiv lanes vars))
    intro i
    let source := (finCongr count) i
    change _ =
      Whir.castTable _ (blockedTable (lanes+1) vars weight)
        (Fin.addCases (fun _ : Fin 1 => false) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat))) *
      Whir.castTable _ (blockedTable (lanes+1) vars table)
        (Fin.addCases (fun _ : Fin 1 => false) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat)))
    rw [Whir.castTable_first_split, Whir.castTable_first_split,
      blockedTable_append, blockedTable_append, cubeIndex_cons,
      inverse, inverse]
    simp only [Bool.toNat_false, Nat.zero_add]
    exact mul_comm _ _
  · funext c
    rw [round_quadratic]
    simp only [CompStark.Pcs.honestRound]
    apply Fintype.sum_equiv ((finCongr count).trans (blockedEquiv lanes vars))
    intro i
    let source := (finCongr count) i
    change _ =
      (Whir.castTable _ (blockedTable (lanes+1) vars weight)
        (Fin.addCases (fun _ : Fin 1 => true) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat))) -
       Whir.castTable _ (blockedTable (lanes+1) vars weight)
        (Fin.addCases (fun _ : Fin 1 => false) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat)))) *
      (Whir.castTable _ (blockedTable (lanes+1) vars table)
        (Fin.addCases (fun _ : Fin 1 => true) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat))) -
       Whir.castTable _ (blockedTable (lanes+1) vars table)
        (Fin.addCases (fun _ : Fin 1 => false) (Fin.addCases
          (LeanVmSecurity.Pcs.mask lanes source.divNat) (LeanVmSecurity.Pcs.mask vars source.modNat))))
    simp only [Whir.castTable_first_split, blockedTable_append, cubeIndex_cons, inverse,
      Bool.toNat_false, Bool.toNat_true, Nat.zero_add, CharTwo.sub_eq_add]
    simp only [CompStark.Pcs.roundLow, CompStark.Pcs.roundHigh]
    dsimp only [source, Fin.divNat, Fin.modNat]
    simp only [finCongr_apply_coe, Nat.add_comm]
    ring

end LeanVmSecurity.Prover.PcsNative

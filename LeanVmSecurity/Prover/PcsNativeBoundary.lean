/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeStream
public import LeanVmSecurity.Prover.Bus.Honest

/-! Native equality weights, inner products and out-of-domain introductions. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus
attribute [local irreducible] CompStark.Keccak.f1600

/-- Materialize a production Bus writer with its full authored stream and challenge history. -/
def nativeWriter (writer : Bus.Writer) : Keccak.Writer :=
  ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩

/-- A native squeeze preserves the production field challenge. -/
theorem nativeWriter_sample_field (writer : Bus.Writer) :
    (nativeWriter writer).sample.1.toField = writer.sample.1.toField :=
  congrArg Prod.fst (native_sample writer)

/-- A native squeeze preserves the complete materialized production capacity. -/
theorem nativeWriter_sample_state (writer : Bus.Writer) :
    (nativeWriter writer).sample.2.state = PcsTransport.duplexState writer.sample.2.state := by
  simpa only [nativeWriter, Keccak.Writer.sample, CompStark.Keccak.Duplex.sample, Bus.Writer.sample,
    PcsTransport.rate] using
    PcsTransport.flush_transport writer.state

/-- A native squeeze preserves the complete production writer, including its challenge history. -/
theorem nativeWriter_sample (writer : Bus.Writer) :
    (nativeWriter writer).sample = (writer.sample.1, nativeWriter writer.sample.2) := by
  have scalar : (nativeWriter writer).sample.1 = writer.sample.1 :=
    WordExt3.toField_injective (nativeWriter_sample_field writer)
  apply Prod.ext
  · exact scalar
  · exact writer_ext _ _ (nativeWriter_sample_state writer) rfl (congrArg writer.challenges.push scalar)

/-- A native scalar write preserves the complete production writer and its materialized state. -/
theorem nativeWriter_write (writer : Bus.Writer) (value : Scalar) :
    (nativeWriter writer).write value = nativeWriter (writer.write value) := by
  exact writer_ext _ _ (native_write writer value) rfl rfl

/-- The actual native vector sampler retains the production coins, stream, history and final capacity. -/
theorem nativeWriter_sampleMany (count : Nat) (writer : Bus.Writer) :
    (nativeWriter writer).sampleMany count =
      ((PcsTransport.sampleMany count writer).1.toArray,
        nativeWriter (PcsTransport.sampleMany count writer).2) := by
  induction count generalizing writer with
  | zero => rw [sampleMany_zero]; rfl
  | succ count ih =>
    rw [sampleMany_first, nativeWriter_sample]
    dsimp only
    rw [ih]
    apply Prod.ext
    · change #[writer.sample.1] ++ (PcsTransport.sampleMany count writer.sample.2).1.toArray =
        Array.ofFn (Fin.cons writer.sample.1 (fun i => (PcsTransport.sampleMany count writer.sample.2).1[i]))
      rw [Array.ofFn_succ']
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin,
        ← Vector.toArray_ofFn, Vector.ofFn_getElem]
    · rfl

/-- The actual native query entry point preserves every production window and the complete following writer. -/
theorem queries_nativeWriter (count depth : Nat) (writer : Bus.Writer) :
    queries count depth (nativeWriter writer) =
      (Array.ofFn (fun i : Fin count => (PcsTransport.sampleQueries count depth writer).1 i |>.val),
        nativeWriter (PcsTransport.sampleQueries count depth writer).2) := by
  simp only [queries, PcsTransport.sampleQueries, Compiled.queryDraw, nativeWriter_sampleMany]
  apply Prod.ext
  · apply congrArg Array.ofFn
    funext i
    simp only [PcsTransport.queryPositions, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    cases (PcsTransport.sampleMany ((count+192/depth-1)/(192/depth)) writer).1.toArray[i.val/(192/depth)]? <;> rfl
  · rfl

/-- The native dot loop computes the entire field-valued coordinate pairing. -/
theorem dot_refines (table weight : Array Scalar) :
    (Keccak.dot table weight).toField =
      ∑ i : Fin table.size, table[i.val]!.toField * weight[i.val]!.toField := by
  simp only [Keccak.dot, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range']
  have fold (items : List Nat) (acc : Scalar) :
      (items.foldl (fun acc i => acc + table[i]! * weight[i]!) acc).toField =
        acc.toField + (items.map fun i => table[i]!.toField * weight[i]!.toField).sum := by
    induction items generalizing acc with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons i items ih =>
      rw [List.foldl_cons, ih]
      change WordExt3.ringEquiv (acc + table[i]! * weight[i]!) + _ = _
      rw [map_add, map_mul, List.map_cons, List.sum_cons, add_assoc]
      rfl
  rw [fold]
  change 0 + _ = _
  rw [zero_add]
  have range (n : Nat) (f : Nat → E) :
      ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
    induction n with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Fin.sum_univ_zero]
    | succ n ih => rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]; rfl
  exact range _ _

/-- The native inner product has the same Boolean enumeration and argument order as WHIR. -/
theorem dot_arrayTable (n : Nat) (table weight : Array Scalar) (size : table.size = 2^n) :
    (Keccak.dot table weight).toField = CompStark.Pcs.dot (arrayTable n weight) (arrayTable n table) := by
  rw [dot_refines]
  unfold CompStark.Pcs.dot
  apply Fintype.sum_equiv ((finCongr size).trans (LeanVmSecurity.Pcs.cubeEquiv n))
  intro i
  simp only [Equiv.trans_apply, LeanVmSecurity.Pcs.cubeEquiv_apply, arrayTable]
  rw [show LeanVmSecurity.Pcs.cubeIndex n (LeanVmSecurity.Pcs.mask n ((finCongr size) i)) =
    (finCongr size) i from (LeanVmSecurity.Pcs.cubeEquiv n).symm_apply_apply _]
  exact mul_comm _ _

/-- Native equality tensors give exactly the Boolean equality weights used for OOD claims. -/
theorem equality_arrayTable (n : Nat) (point : Array Scalar) (size : point.size = n) :
    arrayTable n (equalityTable point) = Whir.eqWeight (fun i => point[i.val]!.toField) := by
  subst n
  funext u
  unfold arrayTable
  rw [equalityTable_refines point _ (LeanVmSecurity.Pcs.cubeIndex point.size u).isLt]
  apply Finset.prod_congr rfl
  intro i _
  have bit := congrFun (LeanVmSecurity.Pcs.mask_cubeIndex point.size u) i
  change (LeanVmSecurity.Pcs.cubeIndex point.size u).val.testBit i.val = u i at bit
  simp only [Protocol.bit, bit, Protocol.eqFactor]
  cases u i <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self,
    mul_one, mul_zero, zero_add, add_zero]

/-- The native OOD answer evaluates the complete retained table at the sampled point. -/
theorem ood_answer (n : Nat) (point table : Array Scalar) (pointSize : point.size = n)
    (size : table.size = 2^n) :
    (Keccak.dot table (equalityTable point)).toField =
      Whir.mle (arrayTable n table) (fun i => point[i.val]!.toField) := by
  rw [dot_arrayTable n table _ size, equality_arrayTable n point pointSize]
  rfl

/-- The weight retained by the actual OOD entry point is the sampled protocol equality tensor. -/
theorem ood_weight (vars : Nat) (table : Array Scalar) (writer : Keccak.Writer) :
    arrayTable vars (ood vars table writer).1 =
      Whir.eqWeight (fun i => (writer.sampleMany vars).1[i.val]!.toField) := by
  exact equality_arrayTable vars (writer.sampleMany vars).1 (sampleMany_size writer vars)

/-- The actual OOD entry point writes its honest answer followed by its complete separate introduction. -/
theorem ood_serializes (vars : Nat) (table : Array Scalar) (writer : Keccak.Writer)
    (size : table.size = 2^vars) :
    fieldStream (ood vars table writer).2 = fieldStream writer ++
      [Whir.mle (arrayTable vars table) (fun i => (writer.sampleMany vars).1[i.val]!.toField)] ++
      quadraticScalars (quadratic table (ood vars table writer).1 1) := by
  have answer : (Keccak.dot table (equalityTable (writer.sampleMany vars).1)).toField =
      Whir.mle (arrayTable vars table) (fun i => (writer.sampleMany vars).1[i.val]!.toField) := by
    exact ood_answer vars (writer.sampleMany vars).1 table (sampleMany_size writer vars) size
  simp only [ood, oodDot, fieldStream_writeAll, fieldStream_write, fieldStream_sampleMany, answer, round_scalars]

/-- The actual separate OOD introduction is the honest protocol polynomial for its sampled point. -/
theorem ood_introduction (lanes vars : Nat) (table : Array Scalar) (writer : Keccak.Writer)
    (size : table.size = 2^((lanes+1)+vars)) :
    quadratic table (ood ((lanes+1)+vars) table writer).1 1 =
      Pcs.oodIntroduction (lanes := lanes) (vars := vars)
        (fun i => (writer.sampleMany ((lanes+1)+vars)).1[i.val]!.toField)
        (arrayTable ((lanes+1)+vars) table) := by
  rw [adjacent_round lanes vars _ _ size, ood_weight]
  rfl

end LeanVmSecurity.Prover.PcsNative

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.LayerMessageRefinement
/-! Actual normalized GKR messages and challenges in the retained transcript tree. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol Interaction Interaction.Oracle
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

/-- The native coefficient block represented by a retained cofactor tail. -/
def gkrMessageScalars (d : Nat) (message : GrandProduct.Message d) : Array Scalar :=
  Array.ofFn fun c : Fin d => BF64.WordExt3.ofField (message c)

/-- A normalized GKR path transmits every coefficient and uses the actual duplex challenges. -/
def GkrRoundsFollow (tail : Protocol) (d : Nat) : (count : Nat) → Writer →
    (GrandProduct.roundsProtocol d tail count).tree.ExecutionPath → Writer →
    tail.tree.ExecutionPath → Prop
  | 0, writer, path, finalWriter, continuation => writer = finalWriter ∧ path = continuation
  | count + 1, writer, ⟨message, choice, rest⟩, finalWriter, continuation =>
    match choice with
    | none => False
    | some r =>
      let sampled := (writer.writeAll (gkrMessageScalars d message)).sample
      r = sampled.1.toField ∧
        GkrRoundsFollow tail d count sampled.2 rest finalWriter continuation

/-- The honest coefficient strategy gives an actual retained path with its exact running scalar and writer. -/
theorem honestGkrRounds_transcript (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (tail : Protocol)
    (continuation : tail.tree.ExecutionPath) (rounds : Nat)
    (point : Array Scalar) (writer : Writer) (length : point.size + rounds = count)
    (active : Bool) :
    let result := honestGkrRounds depth count leaves recycled lambda rounds (point, writer)
    ∃ path : (GrandProduct.roundsProtocol 4 tail rounds).tree.ExecutionPath,
      GkrRoundsFollow tail 4 rounds writer path result.2 continuation ∧
      GrandProduct.roundsResult 4 (recycled.toList.map BF64.WordExt3.toField) tail rounds
        (point.toList.map BF64.WordExt3.toField)
        (GrandProduct.weightedPartial count (GrandProduct.cofactor depth count 2 leaves lambda.toField)
          (recycled.toList.map BF64.WordExt3.toField) (point.toList.map BF64.WordExt3.toField))
        active path = some
          (result.1.toList.map BF64.WordExt3.toField,
            GrandProduct.weightedPartial count (GrandProduct.cofactor depth count 2 leaves lambda.toField)
              (recycled.toList.map BF64.WordExt3.toField) (result.1.toList.map BF64.WordExt3.toField),
            active, continuation) := by
  induction rounds generalizing point writer with
  | zero => exact ⟨continuation, ⟨rfl, rfl⟩, rfl⟩
  | succ rounds ih =>
    let coefficients := honestGkrCoefficients depth count leaves recycled point lambda
    let sampled := (writer.writeAll coefficients).sample
    have nextLength : (point.push sampled.1).size + rounds = count := by
      rw [Array.size_push]
      omega
    obtain ⟨path, follows, parsed⟩ := ih (point.push sampled.1) sampled.2 nextLength
    refine ⟨⟨GrandProduct.partialMessage depth count 2 leaves lambda.toField
      (recycled.toList.map BF64.WordExt3.toField) (point.toList.map BF64.WordExt3.toField),
      some sampled.1.toField, path⟩, ?_, ?_⟩
    · exact ⟨rfl, follows⟩
    · simp only [GrandProduct.roundsResult, GrandProduct.check, GrandProduct.cofactorOps, Bool.and_true]
      have update := GrandProduct.partialMessage_evaluate depth count 2 rounds leaves lambda.toField
        (recycled.toList.map BF64.WordExt3.toField) (point.toList.map BF64.WordExt3.toField)
        (by simpa only [List.length_map, Array.length_toList] using length) sampled.1.toField
      change GrandProduct.evaluate 4 _ _ _ _ = _ at update
      rw [update]
      simpa only [honestGkrRounds, honestGkrRound, Array.toList_push, List.map_append,
        List.map_singleton] using parsed

/-- The normalized round strategy samples precisely one new parent coordinate per round. -/
theorem honestGkrRounds_size (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (rounds : Nat)
    (point : Array Scalar) (writer : Writer) :
    (honestGkrRounds depth count leaves recycled lambda rounds (point, writer)).1.size =
      point.size + rounds := by
  induction rounds generalizing point writer with
  | zero => rfl
  | succ rounds ih =>
    simp only [honestGkrRounds, honestGkrRound, ih, Array.size_push]
    omega

/-- The complete parent sumcheck parses to the exact cofactor of the transmitted descendants. -/
theorem honestGkrRounds_complete_path (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (recycled : Array Scalar) (lambda : Scalar) (writer : Writer) (tail : Protocol)
    (continuation : tail.tree.ExecutionPath) (active : Bool) :
    let result := honestGkrRounds depth count leaves recycled lambda count (#[], writer)
    ∃ path : (GrandProduct.roundsProtocol 4 tail count).tree.ExecutionPath,
      GkrRoundsFollow tail 4 count writer path result.2 continuation ∧
      GrandProduct.roundsResult 4 (recycled.toList.map BF64.WordExt3.toField) tail count []
        (GrandProduct.weightedPartial count (GrandProduct.cofactor depth count 2 leaves lambda.toField)
          (recycled.toList.map BF64.WordExt3.toField) []) active path = some
          (result.1.toList.map BF64.WordExt3.toField,
            GrandProduct.cofactor depth count 2 leaves lambda.toField
              (result.1.toList.map BF64.WordExt3.toField), active, continuation) := by
  obtain ⟨path, follows, parsed⟩ := honestGkrRounds_transcript depth count leaves recycled lambda
    tail continuation count #[] writer (by simp only [Array.size_empty, Nat.zero_add]) active
  refine ⟨path, follows, ?_⟩
  have finalLength : ((honestGkrRounds depth count leaves recycled lambda count (#[], writer)).1.toList.map
      BF64.WordExt3.toField).length = count := by
    simp only [List.length_map, Array.length_toList, honestGkrRounds_size, Array.size_empty, Nat.zero_add]
  rw [GrandProduct.weightedPartial_full count _ _ _ finalLength] at parsed
  exact parsed

/-- Child openings are transmitted in side-major and then child-major order. -/
def writeGkrChildren (rho : Nat) (children : Fin 3 → Fin (2 ^ rho) → E) (writer : Writer) : Writer :=
  (Array.ofFn fun side : Fin 3 =>
    Array.ofFn fun child : Fin (2 ^ rho) => BF64.WordExt3.ofField (children side child)).foldl
      Writer.writeAll writer

/-- Child-coordinate receiver messages use exactly the native writer's sequential samples. -/
def GkrInterpolationFollow (tail : Protocol) : (count : Nat) → Writer →
    (GrandProduct.interpolationProtocol tail count).tree.ExecutionPath → Writer →
    tail.tree.ExecutionPath → Prop
  | 0, writer, path, finalWriter, continuation => writer = finalWriter ∧ path = continuation
  | count + 1, writer, ⟨r, path⟩, finalWriter, continuation =>
    r = writer.sample.1.toField ∧
      GkrInterpolationFollow tail count writer.sample.2 path finalWriter continuation

/-- A layer's combiner, normalized messages, child openings and interpolation challenges follow one native writer. -/
def GkrLayerFollow (tail : Protocol) (rho count : Nat) (writer : Writer)
    (path : (GrandProduct.layerProtocol rho count tail).tree.ExecutionPath)
    (finalWriter : Writer) (continuation : tail.tree.ExecutionPath) : Prop :=
  path.1 = writer.sample.1.toField ∧
    ∃ (roundWriter : Writer)
      (descendants : (Interaction.Oracle.Protocol.public .sender (Fin 3 → Fin (2 ^ rho) → E)
        (fun _ => GrandProduct.interpolationProtocol tail rho)).tree.ExecutionPath),
      GkrRoundsFollow _ (2 ^ rho) count writer.sample.2 path.2 roundWriter descendants ∧
      GkrInterpolationFollow tail rho (writeGkrChildren rho descendants.1 roundWriter)
        descendants.2 finalWriter continuation

/-- Interpolating all honest child coordinates gives the true next product-tree claim. -/
theorem interpolated_honest (depth count rho : Nat) (leaves : Fin 3 → Nat → E)
    (point childPoint : List E) (length : point.length = count)
    (childLength : childPoint.length = rho) (side : Fin 3) :
    GrandProduct.interpolated rho (fun s c => GrandProduct.childValue depth count rho leaves s c.val point)
      childPoint side 0 =
      Protocol.mle (count + rho) (GrandProduct.level depth (count + rho) leaves side)
        (childPoint ++ point) := by
  rw [GrandProduct.childValue_interpolation depth count rho leaves side point childPoint length childLength]
  unfold GrandProduct.interpolated Protocol.mle
  apply Finset.sum_congr rfl
  intro i _
  have bound : i.val < 2 ^ rho := by simpa only [childLength] using i.isLt
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt bound]

/-- A complete honest radix-four layer parses to its actual next claim and writer. -/
theorem honestGkrLayer_even_path (depth : Nat) (leaves : Fin 3 → Nat → E)
    (state : GkrLayerState) (complete : state.Complete depth leaves)
    (positive : 2 ≤ state.layer) (even : state.layer % 2 = 0)
    (tail : Protocol) (continuation : tail.tree.ExecutionPath) :
    let result := honestGkrLayer depth leaves state
    ∃ path : (GrandProduct.layerProtocol 2 (depth - state.layer) tail).tree.ExecutionPath,
      GkrLayerFollow tail 2 (depth - state.layer) state.writer path result.writer continuation ∧
      GrandProduct.result tail [2] (depth - state.layer) state.claim true path =
        some (result.claim, true, continuation) := by
  let count := depth - state.layer
  let lambda := state.writer.sample.1
  let rounds := honestGkrRounds depth count leaves state.point lambda count (#[], state.writer.sample.2)
  let children : Fin 3 → Fin 4 → E := fun side child =>
    GrandProduct.childValue depth count 2 leaves side child.val
      (rounds.1.toList.map BF64.WordExt3.toField)
  let childWriter := writeGkrChildren 2 children rounds.2
  let low := childWriter.sample.1
  let high := childWriter.sample.2.sample.1
  let descendants : (Protocol.public .sender (Fin 3 → Fin 4 → E)
      (fun _ => GrandProduct.interpolationProtocol tail 2)).tree.ExecutionPath :=
    ⟨children, low.toField, high.toField, continuation⟩
  obtain ⟨path, follows, parsed⟩ := honestGkrRounds_complete_path depth count leaves state.point lambda
    state.writer.sample.2 _ descendants true
  have written : (honestGkrChildren depth count leaves rounds.1).toArray.foldl Writer.writeAll rounds.2 =
      childWriter := rfl
  have resultWriter : (honestGkrLayer depth leaves state).writer = childWriter.sample.2.sample.2 := by
    simp only [honestGkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [written]
  refine ⟨⟨lambda.toField, path⟩, ?_, ?_⟩
  · refine ⟨rfl, rounds.2, descendants, follows, ?_⟩
    rw [resultWriter]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have current : GrandProduct.batch lambda.toField state.claim.values =
        GrandProduct.weightedPartial count (GrandProduct.cofactor depth count 2 leaves lambda.toField)
          state.claim.point [] := by
      rw [GrandProduct.weightedPartial_initial depth count 2 leaves lambda.toField _ (by
        have inside := complete.1
        dsimp only [count]; omega)]
      congr 1
      funext side
      exact complete.2.2 side
    have roundLength : (rounds.1.toList.map BF64.WordExt3.toField).length = count := by
      simp only [List.length_map, Array.length_toList, rounds, honestGkrRounds_size,
        Array.size_empty, Nat.zero_add]
    simp only [GrandProduct.result, current]
    erw [parsed]
    simp only [bind, Option.bind, GrandProduct.interpolationResult, GrandProduct.cofactor,
      descendants, children, Bool.true_and]
    congr 1
    apply Prod.ext
    · apply congrArg₂ GrandProduct.Claim.mk
      · simp only [honestGkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          Array.toList_append, List.map_cons,
          List.nil_append, List.cons_append]
        rfl
      · funext side
        have value := interpolated_honest depth count 2 leaves
          (rounds.1.toList.map BF64.WordExt3.toField) [low.toField, high.toField] roundLength rfl side
        simp only [honestGkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          Vector.getElem_ofFn, Fin.getElem_fin, BF64.WordExt3.toField_ofField,
          Array.toList_append, List.map_cons,
          List.nil_append, List.cons_append]
        exact value
    · apply Prod.ext
      · apply decide_eq_true
        rfl
      · rfl

/-- The odd root's child block uses the same two values and order as the retained protocol. -/
theorem writeGkrBinaryChildren (depth : Nat) (leaves : Fin 3 → Nat → E) (writer : Writer) :
    (honestGkrBinaryChildren depth leaves).toArray.foldl
      (fun w tail => w.writeAll tail.toArray) writer =
      writeGkrChildren 1 (fun side child => GrandProduct.level depth 1 leaves side child.val) writer := by
  have values : (honestGkrBinaryChildren depth leaves).toArray.map Vector.toArray =
      Array.ofFn (fun side : Fin 3 => Array.ofFn (fun child : Fin 2 =>
        BF64.WordExt3.ofField (GrandProduct.level depth 1 leaves side child.val))) := by
    apply Array.ext
    · simp only [Array.size_map, Vector.size_toArray, Array.size_ofFn]
    · intro side hs ht
      simp only [honestGkrBinaryChildren, Array.getElem_map, Vector.getElem_toArray,
        Vector.getElem_ofFn, Array.getElem_ofFn]
      apply Array.ext
      · rw [Array.size_ofFn]
        rfl
      · intro child hc hd
        have bound : child < 2 := by simpa only [Array.size_ofFn] using hd
        interval_cases child <;> rfl
  rw [← Array.foldl_map, values]
  rfl

/-- Full interpolation of two child openings is their affine line. -/
theorem interpolated_binary (children : Fin 3 → Fin 2 → E) (r : E) (side : Fin 3) :
    GrandProduct.interpolated 1 children [r] side 0 =
      (1 - r) * children side 0 + r * children side 1 := by
  simp only [GrandProduct.interpolated, List.length_singleton, Nat.mul_zero, Nat.add_zero,
    Protocol.mle, Nat.reducePow]
  rw [Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
    Nat.zero_mod, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  rw [show bit 0 0 = (0 : E) from rfl, show bit 1 0 = (1 : E) from rfl]
  simp only [eqFactor, sub_zero, sub_self, mul_one, mul_zero, zero_add, add_zero]
  simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
    show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
  ring

/-- The binary root parser accepts matching products and returns the affine child opening. -/
theorem gkrResult_binary (tail : Protocol) (continuation : tail.tree.ExecutionPath)
    (claim : GrandProduct.Claim) (lambda r : E) (children : Fin 3 → Fin 2 → E)
    (current : GrandProduct.batch lambda claim.values =
      ∑ side : Fin 3, lambda ^ side.val * ∏ child : Fin 2, children side child) :
    GrandProduct.result tail [1] 0 claim true ⟨lambda, children, r, continuation⟩ =
      some (⟨[r], fun side => (1 - r) * children side 0 + r * children side 1⟩,
        true, continuation) := by
  have check : decide ((∑ side : Fin 3, lambda ^ side.val * ∏ child : Fin 2, children side child) =
      ∑ side : Fin 3, lambda ^ side.val * ∏ child : Fin 2, children side child) = true :=
    decide_eq_true rfl
  simp only [GrandProduct.result, GrandProduct.roundsResult, bind, Option.bind,
    GrandProduct.interpolationResult, current, Bool.true_and,
    List.nil_append, List.append_nil, interpolated_binary]
  erw [check]

/-- The odd honest layer's affine claim uses its emitted binary children and sole sampled coordinate. -/
theorem honestGkrLayer_odd_claim (depth : Nat) (leaves : Fin 3 → Nat → E)
    (state : GkrLayerState) (odd : state.layer % 2 = 1) :
    let children := honestGkrBinaryChildren depth leaves
    let childWriter := children.toArray.foldl (fun w tail => w.writeAll tail.toArray) state.writer.sample.2
    let r := childWriter.sample.1
    (honestGkrLayer depth leaves state).claim =
      ⟨[r.toField], fun side => (1 - r.toField) * GrandProduct.level depth 1 leaves side 0 +
        r.toField * GrandProduct.level depth 1 leaves side 1⟩ := by
  apply congrArg₂ GrandProduct.Claim.mk
  · simp only [honestGkrLayer, odd, beq_self_eq_true, ↓reduceIte]
    rfl
  · funext side
    simp only [honestGkrLayer, odd, beq_self_eq_true, ↓reduceIte]
    simp only [Vector.getElem_ofFn, Fin.getElem_fin, interpolate_toField, honestGkrBinaryChildren,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      BF64.WordExt3.toField_ofField]

/-- A complete root claim batches to the product of its two honest children. -/
theorem gkrRoot_batch (depth : Nat) (leaves : Fin 3 → Nat → E)
    (state : GkrLayerState) (complete : state.Complete depth leaves)
    (layer : state.layer = depth) (positive : 1 ≤ depth) (lambda : E) :
    GrandProduct.batch lambda state.claim.values =
      ∑ side : Fin 3, lambda ^ side.val *
        ∏ child : Fin 2, GrandProduct.level depth 1 leaves side child.val := by
  apply Finset.sum_congr rfl
  intro side _
  congr 1
  have value := complete.2.2 side
  rw [layer, Nat.sub_self, GrandProduct.mle_zero] at value
  rw [value, GrandProduct.level_grouping depth 0 1 leaves side 0 (by omega)]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  rfl

/-- A binary layer follows its sampled combiner, transmitted children and interpolation coordinate. -/
theorem gkrBinary_follow (tail : Protocol) (continuation : tail.tree.ExecutionPath)
    (writer : Writer) (children : Fin 3 → Fin 2 → E) :
    let next := writeGkrChildren 1 children writer.sample.2
    GkrLayerFollow tail 1 0 writer
      ⟨writer.sample.1.toField, children, next.sample.1.toField, continuation⟩
      next.sample.2 continuation :=
  ⟨rfl, writer.sample.2, ⟨children, _, continuation⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- An odd honest layer returns the writer after its sole interpolation challenge. -/
theorem honestGkrLayer_odd_writer (depth : Nat) (leaves : Fin 3 → Nat → E)
    (state : GkrLayerState) (odd : state.layer % 2 = 1) :
    (honestGkrLayer depth leaves state).writer =
      ((honestGkrBinaryChildren depth leaves).toArray.foldl
        (fun w tail => w.writeAll tail.toArray) state.writer.sample.2).sample.2 := by
  simp only [honestGkrLayer, odd, beq_self_eq_true, ↓reduceIte]

/-- The initial odd binary layer parses to its actual affine claim and sampled writer. -/
theorem honestGkrLayer_odd_path (depth : Nat) (leaves : Fin 3 → Nat → E)
    (state : GkrLayerState) (complete : state.Complete depth leaves)
    (layer : state.layer = depth) (odd : depth % 2 = 1)
    (tail : Protocol) (continuation : tail.tree.ExecutionPath) :
    let result := honestGkrLayer depth leaves state
    ∃ path : (GrandProduct.layerProtocol 1 0 tail).tree.ExecutionPath,
      GkrLayerFollow tail 1 0 state.writer path result.writer continuation ∧
      GrandProduct.result tail [1] 0 state.claim true path = some (result.claim, true, continuation) := by
  let children : Fin 3 → Fin 2 → E := fun side child => GrandProduct.level depth 1 leaves side child.val
  let next := writeGkrChildren 1 children state.writer.sample.2
  have stateOdd : state.layer % 2 = 1 := by rw [layer]; exact odd
  have written := writeGkrBinaryChildren depth leaves state.writer.sample.2
  have writer := honestGkrLayer_odd_writer depth leaves state stateOdd
  rw [written] at writer
  have claim := honestGkrLayer_odd_claim depth leaves state stateOdd
  dsimp only at claim
  rw [written] at claim
  refine ⟨⟨state.writer.sample.1.toField, children, next.sample.1.toField, continuation⟩, ?_, ?_⟩
  · rw [writer]
    exact gkrBinary_follow tail continuation state.writer children
  · rw [gkrResult_binary tail continuation state.claim state.writer.sample.1.toField
      next.sample.1.toField children (gkrRoot_batch depth leaves state complete layer (by omega) _)]
    exact congrArg (fun c => some (c, true, continuation)) claim.symm

/-- Every complete GKR layer follows the same native writer through its retained continuation. -/
def GkrProtocolFollow (tail : Protocol) : (steps : List Nat) → (count : Nat) → Writer →
    (GrandProduct.protocol tail steps count).tree.ExecutionPath → Writer →
    tail.tree.ExecutionPath → Prop
  | [], _, writer, path, finalWriter, continuation => writer = finalWriter ∧ path = continuation
  | rho :: rest, count, writer, path, finalWriter, continuation =>
    ∃ (nextWriter : Writer)
      (nextPath : (GrandProduct.protocol tail rest (count + rho)).tree.ExecutionPath),
      GkrLayerFollow (GrandProduct.protocol tail rest (count + rho)) rho count
        writer path nextWriter nextPath ∧
      GkrProtocolFollow tail rest (count + rho) nextWriter nextPath finalWriter continuation

/-- A passing layer parser composes with the exact parser of its remaining layers. -/
theorem gkrResult_cons (tail : Protocol) (rho : Nat) (rest : List Nat) (count : Nat)
    (claim next : GrandProduct.Claim) (active good : Bool)
    (path : (GrandProduct.protocol tail (rho :: rest) count).tree.ExecutionPath)
    (continuation : (GrandProduct.protocol tail rest (count + rho)).tree.ExecutionPath)
    (parsed : GrandProduct.result (GrandProduct.protocol tail rest (count + rho)) [rho] count
      claim active path = some (next, good, continuation)) :
    GrandProduct.result tail (rho :: rest) count claim active path =
      GrandProduct.result tail rest (count + rho) next good continuation := by
  simp only [GrandProduct.result, GrandProduct.protocol] at parsed ⊢
  cases rounds : GrandProduct.roundsResult (2 ^ rho) claim.point
      (Protocol.public .sender (Fin 3 → Fin (2 ^ rho) → E) fun _ =>
        GrandProduct.interpolationProtocol (GrandProduct.protocol tail rest (count + rho)) rho)
      count [] (GrandProduct.batch path.1 claim.values) active path.2 with
  | none => simp only [rounds, bind, Option.bind] at parsed; cases parsed
  | some result =>
    simp only [rounds, bind, Option.bind] at parsed ⊢
    have equal := Option.some.inj parsed
    exact congrArg (fun parsed => GrandProduct.result tail rest (count + rho)
      parsed.1 parsed.2.1 parsed.2.2) equal

/-- Every successful even native descent has an accepting retained path with all actual messages and challenges. -/
theorem gkrLayers_even_transcript (depth count : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = 2 * count)
    (complete : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) count state = .ok result)
    (tail : Protocol) (continuation : tail.tree.ExecutionPath) :
    ∃ path : (GrandProduct.protocol tail (List.replicate count 2) (depth - state.layer)).tree.ExecutionPath,
      GkrProtocolFollow tail (List.replicate count 2) (depth - state.layer)
        state.writer path result.writer continuation ∧
      GrandProduct.result tail (List.replicate count 2) (depth - state.layer) state.claim true path =
        some (result.claim, true, continuation) := by
  induction count generalizing state with
  | zero =>
    simp only [gkrLayers] at success
    cases success
    exact ⟨continuation, ⟨rfl, rfl⟩, rfl⟩
  | succ count ih =>
    simp only [gkrLayers] at success
    cases first : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e => simp only [first, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      have positive : 2 ≤ state.layer := by omega
      have even : state.layer % 2 = 0 := by omega
      obtain ⟨nextLayer, nextComplete⟩ := gkrLayer_even_complete depth leaves state next complete.1
        positive even fits first
      have dimension : depth - next.layer = depth - state.layer + 2 := by
        have inside := complete.1
        omega
      have rest := ih next (by omega) nextComplete fits success
      rw [dimension] at rest
      obtain ⟨restPath, restFollows, restParsed⟩ := rest
      have honest := gkrLayer_even_honest depth leaves state next complete.1 positive even
        (by simpa only [GkrLayerState.claim, List.length_map, Array.length_toList] using complete.2.1)
        fits first
      obtain ⟨path, follows, parsed⟩ := honestGkrLayer_even_path depth
        (fun side i => (leaves[side][i]?.getD one).toField) state complete positive even
        (GrandProduct.protocol tail (List.replicate count 2) (depth - state.layer + 2)) restPath
      rw [← honest] at follows parsed
      refine ⟨path, ⟨next.writer, restPath, follows, restFollows⟩, ?_⟩
      exact (gkrResult_cons tail 2 (List.replicate count 2) (depth - state.layer)
        state.claim next.claim true true path restPath parsed).trans restParsed

/-- The initial odd binary head and all radix-four layers form one accepting retained GKR path. -/
theorem gkrLayers_transcript (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = depth)
    (complete : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) ((depth + 1) / 2) state = .ok result)
    (tail : Protocol) (continuation : tail.tree.ExecutionPath) :
    ∃ path : (GrandProduct.protocol tail (GrandProduct.layers depth) 0).tree.ExecutionPath,
      GkrProtocolFollow tail (GrandProduct.layers depth) 0 state.writer path result.writer continuation ∧
      GrandProduct.result tail (GrandProduct.layers depth) 0 state.claim true path =
        some (result.claim, true, continuation) := by
  by_cases odd : depth % 2 = 1
  · have count : (depth + 1) / 2 = depth / 2 + 1 := by omega
    rw [count, gkrLayers] at success
    cases first : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e => simp only [first, bind, Except.bind] at success; cases success
    | ok next =>
      simp only [first, bind, Except.bind] at success
      obtain ⟨nextLayer, nextComplete⟩ := gkrLayer_odd_complete depth leaves state next layer odd first
      have rest := gkrLayers_even_transcript depth (depth / 2) leaves next result (by omega)
        nextComplete fits success tail continuation
      have dimension : depth - next.layer = 0 + 1 := by omega
      rw [dimension] at rest
      obtain ⟨restPath, restFollows, restParsed⟩ := rest
      have honest := gkrLayer_odd_honest depth leaves state next layer odd first
      obtain ⟨path, follows, parsed⟩ := honestGkrLayer_odd_path depth
        (fun side i => (leaves[side][i]?.getD one).toField) state complete layer odd
        (GrandProduct.protocol tail (List.replicate (depth / 2) 2) (0 + 1)) restPath
      rw [← honest] at follows parsed
      rw [show GrandProduct.layers depth = 1 :: List.replicate (depth / 2) 2 by
        simp only [GrandProduct.layers, ite_eq_left odd, List.singleton_append]]
      refine ⟨path, ⟨next.writer, restPath, follows, restFollows⟩, ?_⟩
      exact (gkrResult_cons tail 1 (List.replicate (depth / 2) 2) 0 state.claim next.claim
        true true path restPath parsed).trans restParsed
  · have count : (depth + 1) / 2 = depth / 2 := by omega
    rw [count] at success
    have path := gkrLayers_even_transcript depth (depth / 2) leaves state result (by omega)
      complete fits success tail continuation
    rw [layer, Nat.sub_self] at path
    rw [show GrandProduct.layers depth = List.replicate (depth / 2) 2 by
      simp only [GrandProduct.layers, ite_eq_right odd, List.nil_append]]
    exact path

/-- The complete successful native GKR transcript parses to its actual leaf claims through every intermediate check. -/
theorem proveGkr_transcript (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (writer finalWriter : Writer) (result : GkrResult)
    (success : proveGkr depth leaves writer = .ok (result, finalWriter))
    (tail : Protocol) (continuation : tail.tree.ExecutionPath) :
    ∃ path : (GrandProduct.protocol tail (GrandProduct.layers depth) 0).tree.ExecutionPath,
      GkrProtocolFollow tail (GrandProduct.layers depth) 0
        (writer.writeAll #[result.roots[0], result.roots[2]]) path finalWriter continuation ∧
      GrandProduct.result tail (GrandProduct.layers depth) 0
        ⟨[], fun side => result.roots[side].toField⟩ true path = some
          (⟨result.point.toList.map BF64.WordExt3.toField, fun side => result.values[side].toField⟩,
            true, continuation) := by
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
        exact gkrLayers_transcript depth leaves _ state rfl (gkrInitial_complete depth leaves _) fits
          descended tail continuation
    · cases success

/-- Successful native GKR proving announces one common push/pull root. -/
theorem proveGkr_balanced (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (writer finalWriter : Writer) (result : GkrResult)
    (success : proveGkr depth leaves writer = .ok (result, finalWriter)) :
    result.roots[0].toField = result.roots[1].toField := by
  unfold proveGkr at success
  split at success
  · cases success
  · simp only [pure, Except.pure, bind, Except.bind] at success
    split at success
    · rename_i balanced
      split at success
      · cases success
      · cases success
        exact (equal_iff _ _).mp balanced
    · cases success

end
end LeanVmSecurity.Prover.Bus

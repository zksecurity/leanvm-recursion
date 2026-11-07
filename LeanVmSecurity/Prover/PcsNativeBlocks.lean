/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeTables

/-! Complete native scalar-round blocks and their honest WHIR transcript paths. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle

/-- One native block transition, including its final residual or closing continuation. -/
def nextFold (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (remaining : Nat) (state : FoldState) : FoldState :=
  let sampled := state.writer.sample
  let folded := fold state.table state.weight width sampled.1
  let message := if remaining = 0 then boundary folded.1 folded.2 else round folded.1 folded.2 width
  ⟨folded.1, folded.2, sampled.2.writeAll message⟩

/-- An empty actual block preserves its complete writer and both tables. -/
theorem advance_zero (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (state : FoldState) : advance width boundary 0 state = state := rfl

/-- Each actual block performs the exact native transition before its recursive suffix. -/
theorem advance_succ (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (count : Nat) (state : FoldState) :
    advance width boundary (count+1) state =
      advance width boundary count (nextFold width boundary count state) := rfl

/-- Verifier coins consumed by the actual block, including every continuing duplex state. -/
def advanceCoins (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar) :
    (count : Nat) → FoldState → Fin count → E
  | 0, _ => Fin.elim0
  | count+1, state => Fin.cons state.writer.sample.1.toField
      (advanceCoins width boundary count (nextFold width boundary count state))

/-- Empty native blocks consume no verifier coins. -/
theorem advanceCoins_zero (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (state : FoldState) : advanceCoins width boundary 0 state = Fin.elim0 := rfl

/-- Native block coins retain the initial squeeze and the exact continuing state. -/
theorem advanceCoins_succ (width : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (count : Nat) (state : FoldState) :
    advanceCoins width boundary (count+1) state = Fin.cons state.writer.sample.1.toField
      (advanceCoins width boundary count (nextFold width boundary count state)) := rfl

/-- Interpret the native block's authored messages and sampled coins in the protocol tree. -/
def advancePath (rest : Protocol) (width : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) :
    (count : Nat) → Whir.Quadratic E → FoldState →
      (FoldState → rest.tree.ExecutionPath) → (Whir.scalarRounds E count rest).tree.ExecutionPath
  | 0, _, state, next => next state
  | count+1, first, state, next =>
    let successor := nextFold width boundary count state
    ⟨first, state.writer.sample.1.toField,
      advancePath rest width boundary count (quadratic successor.table successor.weight width)
        successor next⟩

/-- One interpreted native round retains its sampled coin and continuing path. -/
theorem advancePath_succ (rest : Protocol) (width : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (count : Nat)
    (first : Whir.Quadratic E) (state : FoldState) (next : FoldState → rest.tree.ExecutionPath) :
    advancePath rest width boundary (count+1) first state next =
      let successor := nextFold width boundary count state
      (⟨first, state.writer.sample.1.toField,
        advancePath rest width boundary count (quadratic successor.table successor.weight width)
          successor next⟩ : (Whir.scalarRounds E (count+1) rest).tree.ExecutionPath) := rfl

/-- A separated specification block sends its introduction before restricting both tables. -/
theorem separatedRounds_succ (rest : Protocol) (vars count : Nat) (first : Whir.Quadratic E)
    (weight table : Whir.Table E ((count+1)+vars)) (rs : Fin (count+1) → E)
    (next : Whir.Table E vars → Whir.Table E vars → rest.tree.ExecutionPath) :
    Pcs.separatedRounds rest (count+1) first weight table rs next =
      (⟨first, rs 0,
        Pcs.separatedRounds rest count
          (Pcs.blockHead count (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)))
          (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)) (Fin.tail rs) next⟩ :
        (Whir.scalarRounds E (count+1) rest).tree.ExecutionPath) := rfl

/-- Every complete blocked transition retains exactly the remaining Boolean table size. -/
theorem nextFold_size (lanes vars : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (remaining : Nat) (state : FoldState) (size : state.table.size = 2^((lanes+1)+vars)) :
    (nextFold (2^vars) boundary remaining state).table.size = 2^(lanes+vars) := by
  simp only [nextFold, fold, Vector.size_toArray]
  rw [blocked_rows lanes vars state.table size, pow_add]

/-- Every complete native fold block equals the restriction by its actual verifier coins. -/
theorem advance_tables (vars count : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (state : FoldState) (size : state.table.size = 2^(count+vars)) :
    Whir.castTable (Nat.zero_add vars) (blockedTable 0 vars (advance (2^vars) boundary count state).table) =
        Whir.restrict (blockedTable count vars state.table) (advanceCoins (2^vars) boundary count state) ∧
      Whir.castTable (Nat.zero_add vars) (blockedTable 0 vars (advance (2^vars) boundary count state).weight) =
        Whir.restrict (blockedTable count vars state.weight) (advanceCoins (2^vars) boundary count state) := by
  induction count generalizing state with
  | zero => simp only [advance_zero, advanceCoins_zero, Whir.restrict_zero, and_self]
  | succ count ih =>
    rw [advance_succ]
    have result := ih (nextFold (2^vars) boundary count state)
      (nextFold_size count vars boundary count state size)
    have witness := blocked_fold_table count vars state.table state.weight size state.writer.sample.1
    have weights := blocked_fold_weight count vars state.table state.weight size state.writer.sample.1
    change blockedTable count vars (nextFold (2^vars) boundary count state).table = _ at witness
    change blockedTable count vars (nextFold (2^vars) boundary count state).weight = _ at weights
    rw [witness, weights, Whir.restrict_foldMessageOne, Whir.restrict_foldMessageOne] at result
    exact result

/-- The actual block's complete path is the separated honest path with the same native continuation. -/
theorem advancePath_separated (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (next : FoldState → rest.tree.ExecutionPath) :
    advancePath rest (2^vars) boundary count first state next =
      Pcs.separatedRounds rest count first (blockedTable count vars state.weight)
        (blockedTable count vars state.table) (advanceCoins (2^vars) boundary count state)
        (fun _ _ => next (advance (2^vars) boundary count state)) := by
  induction count generalizing first state with
  | zero => rfl
  | succ count ih =>
    let successor := nextFold (2^vars) boundary count state
    have nextSize := nextFold_size count vars boundary count state size
    have witness := blocked_fold_table count vars state.table state.weight size state.writer.sample.1
    have weights := blocked_fold_weight count vars state.table state.weight size state.writer.sample.1
    change blockedTable count vars successor.table = _ at witness
    change blockedTable count vars successor.weight = _ at weights
    simp only [advancePath_succ, separatedRounds_succ, advanceCoins_succ, Fin.cons_zero, Fin.tail_cons]
    rw [ih _ _ nextSize, ← witness, ← weights, advance_succ]
    cases count with
    | zero => rfl
    | succ count =>
      rw [blocked_round count vars successor.table successor.weight nextSize]
      rfl

/-- Complete native blocks with their full first message are the honest scalar-round strategy. -/
theorem advancePath_honest (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (size : state.table.size = 2^(count+vars)) (next : FoldState → rest.tree.ExecutionPath) :
    advancePath rest (2^vars) boundary count
        (Pcs.blockHead count (blockedTable count vars state.weight) (blockedTable count vars state.table))
        state next =
      CompStark.Pcs.honestRounds rest count (blockedTable count vars state.weight)
        (blockedTable count vars state.table) (advanceCoins (2^vars) boundary count state)
        (fun _ _ => next (advance (2^vars) boundary count state)) := by
  rw [advancePath_separated rest vars count boundary _ state size next, Pcs.separatedRounds_honest]

/-- Reading a complete actual block accepts and returns its retained tables' exact inner product. -/
theorem read_advancePath (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (size : state.table.size = 2^(count+vars)) (next : FoldState → rest.tree.ExecutionPath) :
    Whir.readRounds rest count
      (CompStark.Pcs.dot (blockedTable count vars state.weight) (blockedTable count vars state.table))
      (advancePath rest (2^vars) boundary count
        (Pcs.blockHead count (blockedTable count vars state.weight) (blockedTable count vars state.table)) state next) =
      (CompStark.Pcs.dot
        (Whir.castTable (Nat.zero_add vars) (blockedTable 0 vars (advance (2^vars) boundary count state).weight))
        (Whir.castTable (Nat.zero_add vars) (blockedTable 0 vars (advance (2^vars) boundary count state).table)),
        advanceCoins (2^vars) boundary count state, true, next (advance (2^vars) boundary count state)) := by
  rw [advancePath_honest rest vars count boundary state size next, CompStark.Pcs.read_honestRounds]
  rw [← (advance_tables vars count boundary state size).1,
    ← (advance_tables vars count boundary state size).2]

/-- The production fold projection turns native separated introductions into complete honest blocks. -/
theorem advancePath_projects {source target : Protocol} (vars count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E)
    (projection : Whir.Quadratic E → Compiled.Projection source target)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (next : FoldState → (Protocol.public .sender (Whir.Quadratic E) fun _ => source).tree.ExecutionPath)
    (head : combine first = Pcs.blockHead count (blockedTable count vars state.weight)
      (blockedTable count vars state.table)) :
    (Compiled.foldProjection combine projection count).path
      (advancePath (.public .sender (Whir.Quadratic E) fun _ => source)
        (2^vars) boundary count first state next) =
      CompStark.Pcs.honestRounds target count (blockedTable count vars state.weight)
        (blockedTable count vars state.table) (advanceCoins (2^vars) boundary count state)
        (fun _ _ => (projection (next (advance (2^vars) boundary count state)).1).path
          (next (advance (2^vars) boundary count state)).2) := by
  rw [advancePath_separated _ vars count boundary first state size next]
  exact Pcs.foldProjection_separated count combine projection first _ _ _ _ head

/-- The terminal projection turns native closing introductions into complete honest closing rounds. -/
theorem advancePath_closing_projects (vars count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (head : combine first = Pcs.blockHead count (blockedTable count vars state.weight)
      (blockedTable count vars state.table)) :
    (Compiled.scalarProjection combine count).path
      (advancePath .done (2^vars) boundary count first state (fun _ => PUnit.unit)) =
      CompStark.Pcs.honestRounds .done count (blockedTable count vars state.weight)
        (blockedTable count vars state.table) (advanceCoins (2^vars) boundary count state)
        (fun _ _ => PUnit.unit) := by
  erw [advancePath_separated .done vars count boundary first state size (fun _ => PUnit.unit)]
  exact Pcs.scalarProjection_separated count combine first _ _ _ head

/-- Every complete adjacent transition retains exactly the remaining Boolean table size. -/
theorem nextFold_adjacent_size (lanes vars : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (remaining : Nat) (state : FoldState) (size : state.table.size = 2^((lanes+1)+vars)) :
    (nextFold 1 boundary remaining state).table.size = 2^(lanes+vars) := by
  simp only [nextFold, fold, Vector.size_toArray]
  rw [size, show (lanes+1)+vars = (lanes+vars)+1 by omega, pow_succ]
  omega

/-- Every complete adjacent native fold block equals the restriction by its actual verifier coins. -/
theorem advance_adjacent_tables (vars count : Nat) (boundary : Array Scalar → Array Scalar → Array Scalar)
    (state : FoldState) (size : state.table.size = 2^(count+vars)) :
    Whir.castTable (Nat.zero_add vars) (arrayTable (0+vars) (advance 1 boundary count state).table) =
        Whir.restrict (arrayTable (count+vars) state.table) (advanceCoins 1 boundary count state) ∧
      Whir.castTable (Nat.zero_add vars) (arrayTable (0+vars) (advance 1 boundary count state).weight) =
        Whir.restrict (arrayTable (count+vars) state.weight) (advanceCoins 1 boundary count state) := by
  induction count generalizing state with
  | zero => simp only [advance_zero, advanceCoins_zero, Whir.restrict_zero, and_self]
  | succ count ih =>
    rw [advance_succ]
    have result := ih (nextFold 1 boundary count state)
      (nextFold_adjacent_size count vars boundary count state size)
    have witness := adjacent_fold_table count vars state.table state.weight size state.writer.sample.1
    have weights := adjacent_fold_weight count vars state.table state.weight size state.writer.sample.1
    change arrayTable (count+vars) (nextFold 1 boundary count state).table = _ at witness
    change arrayTable (count+vars) (nextFold 1 boundary count state).weight = _ at weights
    rw [witness, weights, Whir.restrict_foldMessageOne, Whir.restrict_foldMessageOne] at result
    exact result

/-- The actual adjacent block's complete path is the separated honest path with the same native continuation. -/
theorem advancePath_adjacent_separated (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (next : FoldState → rest.tree.ExecutionPath) :
    advancePath rest 1 boundary count first state next =
      Pcs.separatedRounds rest count first (arrayTable (count+vars) state.weight)
        (arrayTable (count+vars) state.table) (advanceCoins 1 boundary count state)
        (fun _ _ => next (advance 1 boundary count state)) := by
  induction count generalizing first state with
  | zero => rfl
  | succ count ih =>
    let successor := nextFold 1 boundary count state
    have nextSize := nextFold_adjacent_size count vars boundary count state size
    have witness := adjacent_fold_table count vars state.table state.weight size state.writer.sample.1
    have weights := adjacent_fold_weight count vars state.table state.weight size state.writer.sample.1
    change arrayTable (count+vars) successor.table = _ at witness
    change arrayTable (count+vars) successor.weight = _ at weights
    simp only [advancePath_succ, separatedRounds_succ, advanceCoins_succ, Fin.cons_zero, Fin.tail_cons]
    rw [ih _ _ nextSize, ← witness, ← weights, advance_succ]
    cases count with
    | zero => rfl
    | succ count =>
      rw [adjacent_round count vars successor.table successor.weight nextSize]
      rfl

/-- Complete adjacent native blocks with their full first message are the honest scalar-round strategy. -/
theorem advancePath_adjacent_honest (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (size : state.table.size = 2^(count+vars)) (next : FoldState → rest.tree.ExecutionPath) :
    advancePath rest 1 boundary count
        (Pcs.blockHead count (arrayTable (count+vars) state.weight) (arrayTable (count+vars) state.table))
        state next =
      CompStark.Pcs.honestRounds rest count (arrayTable (count+vars) state.weight)
        (arrayTable (count+vars) state.table) (advanceCoins 1 boundary count state)
        (fun _ _ => next (advance 1 boundary count state)) := by
  rw [advancePath_adjacent_separated rest vars count boundary _ state size next, Pcs.separatedRounds_honest]

/-- Reading a complete actual adjacent block accepts and returns its retained tables' exact inner product. -/
theorem read_advancePath_adjacent (rest : Protocol) (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (size : state.table.size = 2^(count+vars)) (next : FoldState → rest.tree.ExecutionPath) :
    Whir.readRounds rest count
      (CompStark.Pcs.dot (arrayTable (count+vars) state.weight) (arrayTable (count+vars) state.table))
      (advancePath rest 1 boundary count
        (Pcs.blockHead count (arrayTable (count+vars) state.weight) (arrayTable (count+vars) state.table)) state next) =
      (CompStark.Pcs.dot
        (Whir.castTable (Nat.zero_add vars) (arrayTable (0+vars) (advance 1 boundary count state).weight))
        (Whir.castTable (Nat.zero_add vars) (arrayTable (0+vars) (advance 1 boundary count state).table)),
        advanceCoins 1 boundary count state, true, next (advance 1 boundary count state)) := by
  rw [advancePath_adjacent_honest rest vars count boundary state size next, CompStark.Pcs.read_honestRounds]
  rw [← (advance_adjacent_tables vars count boundary state size).1,
    ← (advance_adjacent_tables vars count boundary state size).2]

/-- The production fold projection turns adjacent native separated introductions into complete honest blocks. -/
theorem advancePath_adjacent_projects {source target : Protocol} (vars count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E)
    (projection : Whir.Quadratic E → Compiled.Projection source target)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (next : FoldState → (Protocol.public .sender (Whir.Quadratic E) fun _ => source).tree.ExecutionPath)
    (head : combine first = Pcs.blockHead count (arrayTable (count+vars) state.weight)
      (arrayTable (count+vars) state.table)) :
    (Compiled.foldProjection combine projection count).path
      (advancePath (.public .sender (Whir.Quadratic E) fun _ => source)
        1 boundary count first state next) =
      CompStark.Pcs.honestRounds target count (arrayTable (count+vars) state.weight)
        (arrayTable (count+vars) state.table) (advanceCoins 1 boundary count state)
        (fun _ _ => (projection (next (advance 1 boundary count state)).1).path
          (next (advance 1 boundary count state)).2) := by
  rw [advancePath_adjacent_separated _ vars count boundary first state size next]
  exact Pcs.foldProjection_separated count combine projection first _ _ _ _ head

/-- The terminal projection turns adjacent native closing introductions into complete honest closing rounds. -/
theorem advancePath_adjacent_closing_projects (vars count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (first : Whir.Quadratic E)
    (state : FoldState) (size : state.table.size = 2^(count+vars))
    (head : combine first = Pcs.blockHead count (arrayTable (count+vars) state.weight)
      (arrayTable (count+vars) state.table)) :
    (Compiled.scalarProjection combine count).path
      (advancePath .done 1 boundary count first state (fun _ => PUnit.unit)) =
      CompStark.Pcs.honestRounds .done count (arrayTable (count+vars) state.weight)
        (arrayTable (count+vars) state.table) (advanceCoins 1 boundary count state)
        (fun _ _ => PUnit.unit) := by
  erw [advancePath_adjacent_separated .done vars count boundary first state size (fun _ => PUnit.unit)]
  exact Pcs.scalarProjection_separated count combine first _ _ _ head

/-- A production four-round block projects its separate introductions to the honest accumulated block. -/
theorem production_block_projects {source target : Protocol} (vars : Nat)
    (projection : Whir.Quadratic E → Compiled.Projection source target)
    (table residual ood query : Array Scalar) (writer : Keccak.Writer) (lambda : Scalar)
    (size : table.size = 2^(4+vars)) (weightSize : residual.size = 2^(4+vars))
    (next : FoldState → (Protocol.public .sender (Whir.Quadratic E) fun _ => source).tree.ExecutionPath) :
    let weight := accumulate (accumulate residual ood lambda) query (mul lambda lambda)
    let state : FoldState := ⟨table, weight, writer⟩
    (Compiled.foldProjection
      (fun q => Compiled.combineQuadratic (quadratic table residual 1) (quadratic table ood 1)
        q lambda.toField) projection 4).path
      (advancePath (.public .sender (Whir.Quadratic E) fun _ => source)
        1 (fun t w => round t w 1) 4 (quadratic table query 1) state next) =
      CompStark.Pcs.honestRounds target 4 (arrayTable (4+vars) weight)
        (arrayTable (4+vars) table) (advanceCoins 1 (fun t w => round t w 1) 4 state)
        (fun _ _ => (projection (next (advance 1 (fun t w => round t w 1) 4 state)).1).path
          (next (advance 1 (fun t w => round t w 1) 4 state)).2) := by
  dsimp only
  apply advancePath_adjacent_projects vars 4 _ _ _ _ _ size
  rw [adjacent_boundary 3 vars table residual ood query size weightSize lambda,
    adjacent_round 3 vars table _ size]
  rfl

/-- The actual terminal accumulation projects to all honest closing rounds, for every positive tail size. -/
theorem production_closing_projects (vars : Nat) (table residual query : Array Scalar)
    (writer : Keccak.Writer) (lambda : Scalar)
    (size : table.size = 2^(vars+1)) (weightSize : residual.size = 2^(vars+1)) :
    let weight := accumulate residual query lambda
    let state : FoldState := ⟨table, weight, writer⟩
    (Compiled.scalarProjection
      (fun q => Compiled.combineLastQuadratic (quadratic table residual 1) q lambda.toField)
      (vars+1)).path
      (advancePath .done 1 (fun _ _ => #[]) (vars+1) (quadratic table query 1) state
        (fun _ => PUnit.unit)) =
      CompStark.Pcs.honestRounds .done (vars+1) (arrayTable ((vars+1)+0) weight)
        (arrayTable ((vars+1)+0) table) (advanceCoins 1 (fun _ _ => #[]) (vars+1) state)
        (fun _ _ => PUnit.unit) := by
  dsimp only
  apply advancePath_adjacent_closing_projects 0 (vars+1) _ _ _ _ size
  rw [adjacent_last_boundary vars 0 table residual query size weightSize lambda,
    adjacent_round vars 0 table _ size]
  rfl

end LeanVmSecurity.Prover.PcsNative

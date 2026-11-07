/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeTerminal

/-! Actual native successor boundaries and complete honest recursive WHIR paths. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 2048
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus Interaction Interaction.Oracle CompStark.Pcs

/-- Scalar-round continuations depend only on the actual fully restricted tables. -/
theorem separatedRounds_continuation (rest : Protocol) {vars : Nat} (count : Nat)
    (first : Whir.Quadratic E) (weight table : Whir.Table E (count+vars)) (coins : Fin count → E)
    (next : Whir.Table E vars → Whir.Table E vars → rest.tree.ExecutionPath) :
    Pcs.separatedRounds rest count first weight table coins next =
      Pcs.separatedRounds rest count first weight table coins
        (fun _ _ => next (Whir.restrict weight coins) (Whir.restrict table coins)) := by
  induction count generalizing first with
  | zero =>
    have empty : coins = Fin.elim0 := Subsingleton.elim _ _
    subst coins
    rw [Whir.restrict_zero, Whir.restrict_zero]
    rfl
  | succ count ih =>
    rw [separatedRounds_succ, separatedRounds_succ]
    apply congrArg (fun suffix => (⟨first, coins 0, suffix⟩ :
      (Whir.scalarRounds E (count+1) rest).tree.ExecutionPath))
    rw [ih]
    simp only [Whir.restrict_foldMessageOne, Fin.cons_self_tail]

/-- Every native residual introduction is the correct head of its reached mathematical boundary. -/
theorem BoundarySchedule.native_head {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (table weight : Array Scalar) (size : table.size = 2^vars) :
    quadratic table weight 1 = schedule.head (arrayTable vars weight) (arrayTable vars table) := by
  cases schedule with
  | last vars rate count bounds hd => exact adjacent_blockHead vars (by omega) table weight size
  | more vars rate count lower nonterminal hd rest =>
    rw [BoundarySchedule.head_more]
    exact adjacent_round 3 vars table weight size

/-- The actual OOD point sampled after binding the retained successor root. -/
def boundaryPoint (vars : Nat) (state : PhaseState) (boundary : PhaseBoundary) : Fin vars → E :=
  fun i => ((writeRoot state.writer boundary.nextTree).sampleMany vars).1[i.val]!.toField

/-- A successful native successor boundary retains precisely its actual sampled equality tensor. -/
theorem phaseBoundary_weight (level : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (nonterminal : ¬ state.vars ≤ 5) (result : phaseBoundary level state = .ok boundary) :
    arrayTable state.vars boundary.incoming = Whir.eqWeight (boundaryPoint state.vars state boundary) := by
  obtain ⟨committed, _, same⟩ := phaseBoundary_more level state boundary nonterminal result
  subst boundary
  exact ood_weight state.vars state.table (writeRoot state.writer committed.tree)

/-- Native accumulated successor weights are the full residual, OOD and ordered-query WHIR batch. -/
theorem phaseMore_batch (level count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (hd : state.vars+state.rate < 64) (nonterminal : ¬ state.vars ≤ 5)
    (boundary_ok : phaseBoundary level state = .ok boundary)
    (draw_ok : phaseDraw count state boundary = .ok draw) (size : state.weight.size = 2^state.vars) :
    arrayTable state.vars (accumulate (accumulate state.weight boundary.incoming draw.lambda)
      draw.induced (mul draw.lambda draw.lambda)) =
      (Whir.batch (Whir.nextClaims (LeanVmSecurity.Pcs.encoding state.vars state.rate hd.le)
        (algebraMap K E) ⟨arrayTable state.vars state.weight,
          dot (arrayTable state.vars state.weight) (arrayTable state.vars state.table)⟩
        (boundaryPoint state.vars state boundary)
        (Whir.mle (arrayTable state.vars state.table) (boundaryPoint state.vars state boundary))
        (queryCoins state.vars state.rate count draw)
        ((LeanVmSecurity.Pcs.encoding state.vars state.rate hd.le).encode (algebraMap K E)
          (arrayTable state.vars state.table))) draw.lambda.toField).weight := by
  rw [Pcs.nextClaims_batch_weight, ← phaseDraw_batch count state boundary draw draw_ok hd,
    ← phaseBoundary_weight level state boundary nonterminal boundary_ok]
  rw [arrayTable_accumulate state.vars _ _ _ (by simp only [accumulate_size, size]),
    arrayTable_accumulate state.vars _ _ _ size, mul_toField]
  simp only [pow_two]

/-- The actual four-round native successor state after its separate query introduction. -/
def successorState (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw) : FoldState :=
  ⟨state.table, accumulate (accumulate state.weight boundary.incoming draw.lambda)
    draw.induced (mul draw.lambda draw.lambda), draw.writer.writeAll (round state.table draw.induced 1)⟩

/-- An adjacent native block retains the complete remaining witness shape for arbitrary weight storage. -/
theorem advance_adjacent_table_size (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (size : state.table.size = 2^(count+vars)) :
    (advance 1 boundary count state).table.size = 2^vars := by
  induction count generalizing state with
  | zero => simpa only [advance_zero, Nat.zero_add] using size
  | succ count ih =>
    rw [advance_succ]
    exact ih _ (nextFold_adjacent_size count vars boundary count state size)

/-- The actual four-round successor block and residual lookahead form the entire honest typed continuation. -/
theorem successorBlock_refines {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (state : FoldState) (size : state.table.size = 2^(4+vars)) (first : Whir.Quadratic E)
    (coins : BoundaryCoins schedule) :
    let final := advance 1 (fun t w => round t w 1) 4 state
    advancePath (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (schedule.full 4))
      1 (fun t w => round t w 1) 4 first state (fun folded =>
        ⟨quadratic folded.table folded.weight 1,
          boundaryPath schedule 4 (arrayTable vars final.weight) (arrayTable vars final.table) coins⟩) =
      Pcs.separatedRounds
        (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (schedule.full 4))
        4 first (arrayTable (4+vars) state.weight) (arrayTable (4+vars) state.table)
        (advanceCoins 1 (fun t w => round t w 1) 4 state)
        (fun weight table => ⟨schedule.head weight table, boundaryPath schedule 4 weight table coins⟩) := by
  dsimp only
  have arrays := advance_adjacent_tables vars 4 (fun t w => round t w 1) state size
  simp only [arrayTable_cast] at arrays
  have finalSize := advance_adjacent_table_size vars 4 (fun t w => round t w 1) state size
  have head := schedule.native_head (advance 1 (fun t w => round t w 1) 4 state).table
    (advance 1 (fun t w => round t w 1) 4 state).weight finalSize
  rw [advancePath_adjacent_separated _ vars 4 _ first state size]
  symm
  rw [separatedRounds_continuation]
  rw [← arrays.1, ← arrays.2, ← head]

/-- Reconstruct a complete successor boundary from actual native introductions and its recursive continuation. -/
def nativeMorePath (vars rate count lanes : Nat) (lower : 2 ≤ vars) (nonterminal : 5 < 4+vars)
    (hd : 4+vars+rate < 64) (rest : BoundarySchedule vars (rate+3))
    (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
    (word : Whir.oracleMessage E (rest.full 4))
    (next : (Compiled.whirWireTransition (rest.full 4)).tree.ExecutionPath) :
    (Compiled.whirWireTransition ((BoundarySchedule.more vars rate count lower nonterminal hd rest).full lanes)).tree.ExecutionPath :=
  ⟨word, boundaryPoint (4+vars) state boundary, (Keccak.dot state.table boundary.incoming).toField,
    quadratic state.table boundary.incoming 1, queryCoins (4+vars) rate count draw,
    rest.assemble 4 draw.lambda.toField
      (advancePath (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (rest.full 4))
        1 (fun t w => round t w 1) 4 (quadratic state.table draw.induced 1)
        (successorState state boundary draw) (fun folded =>
          ⟨quadratic folded.table folded.weight 1, next⟩))⟩

/-- Every actual successor boundary and complete four-round block equals the honest wire strategy at its native coins. -/
theorem nativeMorePath_refines (vars rate count lanes level : Nat) (lower : 2 ≤ vars)
    (nonterminal : 5 < 4+vars) (hd : 4+vars+rate < 64)
    (rest : BoundarySchedule vars (rate+3)) (state : PhaseState) (boundary : PhaseBoundary) (draw : PhaseDraw)
    (dimension : state.vars = 4+vars) (rates : state.rate = rate)
    (boundary_ok : phaseBoundary level state = .ok boundary)
    (draw_ok : phaseDraw count state boundary = .ok draw)
    (tableSize : state.table.size = 2^(4+vars)) (weightSize : state.weight.size = 2^(4+vars))
    (word : Whir.oracleMessage E (rest.full 4))
    (word_eq : word = encodeLevel (algebraMap K E) (rest.full 4) (arrayTable (4+vars) state.table))
    (coins : BoundaryCoins rest) :
    let start := successorState state boundary draw
    let final := advance 1 (fun t w => round t w 1) 4 start
    nativeMorePath vars rate count lanes lower nonterminal hd rest state boundary draw word
      (boundaryPath rest 4 (arrayTable vars final.weight) (arrayTable vars final.table) coins) =
      boundaryPath (.more vars rate count lower nonterminal hd rest) lanes
        (arrayTable (4+vars) state.weight) (arrayTable (4+vars) state.table)
        (boundaryPoint (4+vars) state boundary, queryCoins (4+vars) rate count draw,
          BoundaryCoins.prepend rest 4 draw.lambda.toField (advanceCoins 1 (fun t w => round t w 1) 4 start) coins) := by
  rcases state with ⟨n, r, table, weight, writer, openings, boundaries, previous, zeroPrefix⟩
  dsimp only at dimension rates
  subst n r
  let state : PhaseState := ⟨4+vars, rate, table, weight, writer, openings, boundaries, previous, zeroPrefix⟩
  dsimp only
  have nativeDomain : state.vars+state.rate < 64 := hd
  have nativeNonterminal : ¬ state.vars ≤ 5 := by change ¬ (4+vars ≤ 5); omega
  have nativeWeightSize : state.weight.size = 2^state.vars := weightSize
  have batch := phaseMore_batch level count state boundary draw nativeDomain nativeNonterminal boundary_ok draw_ok nativeWeightSize
  have query := phaseDraw_batch count state boundary draw draw_ok nativeDomain
  have incoming := phaseBoundary_weight level state boundary nativeNonterminal boundary_ok
  have answer := dot_arrayTable (4+vars) state.table boundary.incoming tableSize
  rw [incoming] at answer
  have oodHead := BoundarySchedule.native_head
    (.more vars rate count lower nonterminal hd rest) state.table boundary.incoming tableSize
  change quadratic state.table boundary.incoming 1 =
    Pcs.levelHead (rest.full 4) (arrayTable (4+vars) boundary.incoming) (arrayTable (4+vars) state.table) at oodHead
  rw [incoming] at oodHead
  have first : quadratic state.table draw.induced 1 =
      Pcs.blockHead 4 (arrayTable (4+vars) draw.induced) (arrayTable (4+vars) state.table) :=
    adjacent_round 3 vars state.table draw.induced tableSize
  rw [query] at first
  have block := successorBlock_refines rest (successorState state boundary draw) tableSize
    (quadratic state.table draw.induced 1) coins
  unfold nativeMorePath
  conv_rhs => rw [boundaryPath]
  rw [word_eq, answer, oodHead]
  erw [block]
  rw [honestWireAux_boundary]
  rw [first]
  change arrayTable (4+vars) (successorState state boundary draw).weight = _ at batch
  rw [batch]
  rfl

end LeanVmSecurity.Prover.PcsNative

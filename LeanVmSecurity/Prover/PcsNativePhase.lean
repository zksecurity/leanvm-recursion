/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeCommitment

/-! Native production phases with their retained boundary and query data. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- One deterministic invocation of the production phase kernel. -/
def phase (level count : Nat) (state : PhaseState) : Except String PhaseState :=
  (phaseM (M := Id) (fun _ _ => pure ()) 1 level count state).run

/-- Deterministic execution of the same tabulated recursion used by production. -/
def phaseLoop (level : Nat) (counts : List Nat) (state : PhaseState) : Except String PhaseState :=
  (phaseLoopM (M := Id) (fun _ _ => pure ()) 1 level counts state).run

/-- An empty tabulated suffix retains its exact native phase state. -/
theorem phaseLoop_nil (level : Nat) (state : PhaseState) : phaseLoop level [] state = .ok state := rfl

/-- A native tabulated suffix executes its current phase before recursing. -/
theorem phaseLoop_cons (level count : Nat) (counts : List Nat) (state : PhaseState) :
    phaseLoop level (count :: counts) state = (do
      let next ← phase level count state
      phaseLoop (level+1) counts next) := rfl

/-- Boundary information retained before grinding and query sampling. -/
structure PhaseBoundary where
  /-- The incoming OOD equality tensor, empty at a plaintext boundary. -/
  incoming : Array Scalar
  /-- Continuing writer after the root and OOD introduction or terminal plaintext. -/
  writer : Keccak.Writer
  /-- Retained successor commitment, or the current tree at a plaintext boundary. -/
  nextTree : CompStark.Keccak.Merkle.Subtree
  /-- Root, OOD or plaintext stream boundaries in their authored order. -/
  boundaries : Array (String × Nat)

/-- Exact native boundary data before grinding. -/
def phaseBoundary (level : Nat) (state : PhaseState) : Except String PhaseBoundary := do
  if state.vars ≤ 5 then
    let writer := state.writer.writeAll state.table
    return ⟨#[], writer, state.previous,
      state.boundaries.push ("terminal plaintext", writer.stream.size)⟩
  else
    let committed ← commitExtension (state.vars-4) (state.rate+3) state.table
    let rooted := writeRoot state.writer committed.tree
    let result := ood state.vars state.table rooted
    return ⟨result.1, result.2, committed.tree,
      (state.boundaries.push (s!"root {level+1}", rooted.stream.size)).push
        (s!"OOD {level+1}", result.2.stream.size)⟩

/-- Ordered query data retained from the actual sampled writer and authenticated opening. -/
structure PhaseDraw where
  /-- Continuing writer immediately after the grinding squeeze. -/
  grinded : Keccak.Writer
  /-- Original query positions, including duplicates. -/
  positions : Array Nat
  /-- Shared geometric batching scalar. -/
  lambda : Scalar
  /-- Continuing writer after query and batching samples. -/
  writer : Keccak.Writer
  /-- Canonical authenticated payload for this query batch. -/
  authenticated : CompStark.Keccak.Merkle.Opening
  /-- Complete query-induced coefficient tensor. -/
  induced : Array Scalar

/-- Draw, authenticate and induce one exact native query batch. -/
def phaseDraw (count : Nat) (state : PhaseState) (boundary : PhaseBoundary) :
    Except String PhaseDraw := do
  let grinded ← grind boundary.writer
  let (positions, sampled) := queries count (state.vars+state.rate) grinded
  let (lambda, writer) := sampled.sample
  let authenticated ← state.previous.2.open positions.toList
  let induced ← induce state.vars state.rate positions lambda
  return ⟨grinded, positions, lambda, writer, authenticated, induced⟩

/-- Finish one native phase using its actual query data and the production fold block. -/
def phaseFinish (level : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) : PhaseState :=
  let writer := draw.writer.writeAll (round state.table draw.induced 1)
  let boundaries := ((boundary.boundaries.push (s!"nonce {level}", draw.grinded.stream.size)).push
    (s!"induction {level}", writer.stream.size))
  let openings := state.openings.push ⟨state.zeroPrefix, draw.authenticated⟩
  if state.vars ≤ 5 then
    let closing := advance 1 (fun _ _ => #[]) state.vars
      ⟨state.table, accumulate state.weight draw.induced draw.lambda, writer⟩
    ⟨state.vars, state.rate, closing.table, closing.weight, closing.writer, openings,
      boundaries.push ("terminal rounds", closing.writer.stream.size), state.previous, state.zeroPrefix⟩
  else
    let folded := advance 1 (fun t w => round t w 1) 4
      ⟨state.table, accumulate (accumulate state.weight boundary.incoming draw.lambda)
        draw.induced (mul draw.lambda draw.lambda), writer⟩
    ⟨state.vars-4, state.rate+3, folded.table, folded.weight, folded.writer, openings,
      boundaries.push (s!"folds {level+1}", folded.writer.stream.size), boundary.nextTree, 0⟩

/-- Boundary preparation, actual query data and the fold continuation compose to the production kernel. -/
theorem phase_decompose (level count : Nat) (state : PhaseState) :
    phase level count state = do
      let boundary ← phaseBoundary level state
      let draw ← phaseDraw count state boundary
      return phaseFinish level state boundary draw := by
  by_cases terminal : state.vars ≤ 5
  · simp only [phase, phaseM, phaseBoundary, phaseDraw, phaseFinish, terminal, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, measured, advance, liftM, liftExcept,
      ExceptT.run, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
      ExceptT.lift, ExceptT.mk, Except.bind, Except.pure, monadLift, MonadLift.monadLift, throw, throwThe, MonadExceptOf.throw, Functor.map]
    cases hg : grind (state.writer.writeAll state.table) <;> simp only []
    rename_i grinded
    cases ha : state.previous.2.open (queries count (state.vars+state.rate) grinded).1.toList <;>
      simp only []
    rename_i authenticated
    cases hi : induce state.vars state.rate (queries count (state.vars+state.rate) grinded).1
        (queries count (state.vars+state.rate) grinded).2.sample.1 <;> simp only []

  · simp only [phase, phaseM, commitExtensionScheduled_eq, phaseBoundary, phaseDraw, phaseFinish, terminal, decide_false,
      Bool.not_false, ↓reduceIte, measured, advance, liftM, liftExcept,
      ExceptT.run, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
      ExceptT.lift, ExceptT.mk, Except.bind, Except.pure, monadLift, MonadLift.monadLift, throw, throwThe, MonadExceptOf.throw, Functor.map]
    cases hc : commitExtension (state.vars-4) (state.rate+3) state.table <;> simp only []
    rename_i committed
    cases hg : grind (ood state.vars state.table (writeRoot state.writer committed.tree)).2 <;>
      simp only []
    rename_i grinded
    cases ha : state.previous.2.open (queries count (state.vars+state.rate) grinded).1.toList <;>
      simp only []
    rename_i authenticated
    cases hi : induce state.vars state.rate (queries count (state.vars+state.rate) grinded).1
        (queries count (state.vars+state.rate) grinded).2.sample.1 <;> simp only []


/-- Every successful native phase exposes its actual boundary, draws and folded continuation. -/
theorem phase_success (level count : Nat) (state next : PhaseState)
    (result : phase level count state = .ok next) :
    ∃ boundary draw, phaseBoundary level state = .ok boundary ∧
      phaseDraw count state boundary = .ok draw ∧ next = phaseFinish level state boundary draw := by
  rw [phase_decompose] at result
  cases hb : phaseBoundary level state with
  | error e => simp only [hb, bind, Except.bind, reduceCtorEq] at result
  | ok boundary =>
    simp only [hb, bind, Except.bind] at result
    cases hd : phaseDraw count state boundary with
    | error e => simp only [hd, reduceCtorEq] at result
    | ok draw =>
      simp only [hd, pure, Except.pure, Except.ok.injEq] at result
      exact ⟨boundary, draw, rfl, hd, result.symm⟩

/-- Every retained query batch has exactly the original samples, authentication and induced coefficients. -/
theorem phaseDraw_success (count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (result : phaseDraw count state boundary = .ok draw) :
    grind boundary.writer = .ok draw.grinded ∧
      draw.positions = (queries count (state.vars+state.rate) draw.grinded).1 ∧
      draw.lambda = (queries count (state.vars+state.rate) draw.grinded).2.sample.1 ∧
      draw.writer = (queries count (state.vars+state.rate) draw.grinded).2.sample.2 ∧
      state.previous.2.open draw.positions.toList = .ok draw.authenticated ∧
      induce state.vars state.rate draw.positions draw.lambda = .ok draw.induced := by
  unfold phaseDraw at result
  cases hg : grind boundary.writer with
  | error e => simp only [hg, bind, Except.bind, reduceCtorEq] at result
  | ok grinded =>
    simp only [hg, bind, Except.bind] at result
    cases ha : state.previous.2.open (queries count (state.vars+state.rate) grinded).1.toList with
    | error e => simp only [ha, reduceCtorEq] at result
    | ok authenticated =>
      simp only [ha] at result
      cases hi : induce state.vars state.rate (queries count (state.vars+state.rate) grinded).1
          (queries count (state.vars+state.rate) grinded).2.sample.1 with
      | error e => simp only [hi, reduceCtorEq] at result
      | ok induced =>
        simp only [hi, pure, Except.pure, Except.ok.injEq] at result
        subst draw
        exact ⟨rfl, rfl, rfl, rfl, ha, hi⟩

/-- Each sampled native phase has the requested number of positions. -/
theorem phaseDraw_size (count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (result : phaseDraw count state boundary = .ok draw) :
    draw.positions.size = count := by
  rw [(phaseDraw_success count state boundary draw result).2.1]
  exact Array.size_ofFn

/-- Every actual phase query introduction is the exact ordered mathematical encoding batch. -/
theorem phaseDraw_induced (count : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (draw : PhaseDraw) (result : phaseDraw count state boundary = .ok draw)
    (hd : state.vars+state.rate < 64) :
    draw.induced.size = 2^state.vars ∧
      arrayTable state.vars draw.induced =
        (Whir.batch (Pcs.encodingClaims (LeanVmSecurity.Pcs.encoding state.vars state.rate hd.le)
          (arrayTable state.vars state.table) (fun q : Fin draw.positions.size =>
            ⟨draw.positions[q.val]! % 2^(state.vars+state.rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩))
          draw.lambda.toField).weight := by
  have native := (phaseDraw_success count state boundary draw result).2.2.2.2.2
  obtain ⟨weight, equation, size, interpreted⟩ := induce_batch state.vars state.rate hd
    draw.positions draw.lambda (arrayTable state.vars state.table)
  have same : draw.induced = weight := Except.ok.inj (native.symm.trans equation)
  exact same ▸ ⟨size, interpreted⟩

/-- Every native OOD introduction retains a complete equality tensor. -/
theorem ood_size (vars : Nat) (table : Array Scalar) (writer : Keccak.Writer) :
    (ood vars table writer).1.size = 2^vars := by
  simp only [ood, equalityTable_size, sampleMany_size]

/-- Accumulation retains the complete shape of its residual tensor. -/
theorem accumulate_size (weight incoming : Array Scalar) (lambda : Scalar) :
    (accumulate weight incoming lambda).size = weight.size := by
  simp only [accumulate, Vector.size_toArray]

/-- Every complete adjacent native block retains the exact remaining witness and weight shapes. -/
theorem advance_adjacent_sizes (vars count : Nat)
    (boundary : Array Scalar → Array Scalar → Array Scalar) (state : FoldState)
    (tableSize : state.table.size = 2^(count+vars)) (weightSize : state.weight.size = 2^(count+vars)) :
    (advance 1 boundary count state).table.size = 2^vars ∧
      (advance 1 boundary count state).weight.size = 2^vars := by
  induction count generalizing state with
  | zero => simpa only [advance_zero, Nat.zero_add] using And.intro tableSize weightSize
  | succ count ih =>
    rw [advance_succ]
    have shape := nextFold_adjacent_size count vars boundary count state tableSize
    have same : (nextFold 1 boundary count state).weight.size =
        (nextFold 1 boundary count state).table.size := by
      simp only [nextFold, fold, Vector.size_toArray]
    exact ih _ shape (same.trans shape)

/-- A successful nonterminal boundary retains the actual freshly committed tree and sampled OOD data. -/
theorem phaseBoundary_more (level : Nat) (state : PhaseState) (boundary : PhaseBoundary)
    (nonterminal : ¬ state.vars ≤ 5) (result : phaseBoundary level state = .ok boundary) :
    ∃ committed, commitExtension (state.vars-4) (state.rate+3) state.table = .ok committed ∧
      boundary =
        let rooted := writeRoot state.writer committed.tree
        let result := ood state.vars state.table rooted
        ⟨result.1, result.2, committed.tree,
          (state.boundaries.push (s!"root {level+1}", rooted.stream.size)).push
            (s!"OOD {level+1}", result.2.stream.size)⟩ := by
  simp only [phaseBoundary, nonterminal, ↓reduceIte] at result
  cases hc : commitExtension (state.vars-4) (state.rate+3) state.table with
  | error e => simp only [hc, bind, Except.bind, reduceCtorEq] at result
  | ok committed =>
    simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
    exact ⟨committed, rfl, result.symm⟩

/-- A nonterminal native phase restricts the complete accumulated witness and weight by its actual four coins. -/
theorem phaseFinish_more_tables (vars level : Nat) (state : PhaseState)
    (boundary : PhaseBoundary) (draw : PhaseDraw) (dimension : state.vars = 4+vars)
    (nonterminal : ¬ state.vars ≤ 5) (tableSize : state.table.size = 2^(4+vars))
    (weightSize : state.weight.size = 2^(4+vars)) :
    let start : FoldState := ⟨state.table,
      accumulate (accumulate state.weight boundary.incoming draw.lambda) draw.induced (mul draw.lambda draw.lambda),
      draw.writer.writeAll (round state.table draw.induced 1)⟩
    let coins := advanceCoins 1 (fun t w => round t w 1) 4 start
    let next := phaseFinish level state boundary draw
    next.vars = vars ∧ next.rate = state.rate+3 ∧ next.table.size = 2^vars ∧ next.weight.size = 2^vars ∧
      arrayTable vars next.table = Whir.restrict (arrayTable (4+vars) state.table) coins ∧
      arrayTable vars next.weight = Whir.restrict
        (fun u => arrayTable (4+vars) state.weight u + draw.lambda.toField *
          arrayTable (4+vars) boundary.incoming u + draw.lambda.toField^2 *
          arrayTable (4+vars) draw.induced u) coins := by
  dsimp only
  let start : FoldState := ⟨state.table,
    accumulate (accumulate state.weight boundary.incoming draw.lambda) draw.induced (mul draw.lambda draw.lambda),
    draw.writer.writeAll (round state.table draw.induced 1)⟩
  have startSize : start.table.size = 2^(4+vars) := tableSize
  have startWeight : start.weight.size = 2^(4+vars) := by
    simp only [start, accumulate_size, weightSize]
  have sizes := advance_adjacent_sizes vars 4 (fun t w => round t w 1) start startSize startWeight
  have arrays := advance_adjacent_tables vars 4 (fun t w => round t w 1) start startSize
  simp only [arrayTable_cast] at arrays
  have accumulated : arrayTable (4+vars) start.weight =
      fun u => arrayTable (4+vars) state.weight u + draw.lambda.toField *
        arrayTable (4+vars) boundary.incoming u + draw.lambda.toField^2 *
        arrayTable (4+vars) draw.induced u := by
    change arrayTable (4+vars)
      (accumulate (accumulate state.weight boundary.incoming draw.lambda) draw.induced
        (mul draw.lambda draw.lambda)) = _
    rw [arrayTable_accumulate (4+vars) _ _ _ (by simp only [accumulate_size, weightSize]),
      arrayTable_accumulate (4+vars) _ _ _ weightSize, mul_toField]
    simp only [pow_two]
  rw [accumulated] at arrays
  simp only [phaseFinish, nonterminal, ↓reduceIte]
  simp only [dimension, Nat.add_sub_cancel_left]
  exact ⟨True.intro, True.intro, sizes.1, sizes.2, arrays.1, arrays.2⟩

/-- A terminal native phase restricts the witness and full closing batch by every actual closing coin. -/
theorem phaseFinish_last_tables (level : Nat) (state : PhaseState)
    (boundary : PhaseBoundary) (draw : PhaseDraw) (terminal : state.vars ≤ 5)
    (tableSize : state.table.size = 2^state.vars) (weightSize : state.weight.size = 2^state.vars) :
    let start : FoldState := ⟨state.table, accumulate state.weight draw.induced draw.lambda,
      draw.writer.writeAll (round state.table draw.induced 1)⟩
    let coins := advanceCoins 1 (fun _ _ => #[]) state.vars start
    let next := phaseFinish level state boundary draw
    next.table.size = 1 ∧ next.weight.size = 1 ∧
      arrayTable 0 next.table = Whir.restrict (arrayTable (state.vars+0) state.table) coins ∧
      arrayTable 0 next.weight = Whir.restrict
        (fun u => arrayTable (state.vars+0) state.weight u + draw.lambda.toField *
          arrayTable (state.vars+0) draw.induced u) coins := by
  dsimp only
  let start : FoldState := ⟨state.table, accumulate state.weight draw.induced draw.lambda,
    draw.writer.writeAll (round state.table draw.induced 1)⟩
  have startWeight : start.weight.size = 2^(state.vars+0) := by
    simp only [start, accumulate_size, Nat.add_zero, weightSize]
  have sizes := advance_adjacent_sizes 0 state.vars (fun _ _ => #[]) start tableSize startWeight
  have arrays := advance_adjacent_tables 0 state.vars (fun _ _ => #[]) start tableSize
  simp only [arrayTable_cast] at arrays
  have accumulated : arrayTable (state.vars+0) start.weight =
      fun u => arrayTable (state.vars+0) state.weight u + draw.lambda.toField *
        arrayTable (state.vars+0) draw.induced u :=
    arrayTable_accumulate (state.vars+0) state.weight draw.induced draw.lambda weightSize
  rw [accumulated] at arrays
  simp only [phaseFinish, terminal, ↓reduceIte]
  exact ⟨sizes.1, sizes.2, arrays.1, arrays.2⟩



/-- A complete native execution retains the actual boundary data of every tabulated phase. -/
inductive PhaseTrace : Nat → List Nat → PhaseState → PhaseState → Prop
  /-- The empty suffix transmits no further phase. -/
  | nil (level : Nat) (state : PhaseState) : PhaseTrace level [] state state
  /-- A reached boundary retains its exact prepared data, query draws and continuing native suffix. -/
  | cons (level count : Nat) (counts : List Nat) (state : PhaseState)
      (boundary : PhaseBoundary) (draw : PhaseDraw) (final : PhaseState)
      (boundary_ok : phaseBoundary level state = .ok boundary)
      (draw_ok : phaseDraw count state boundary = .ok draw)
      (rest : PhaseTrace (level+1) counts (phaseFinish level state boundary draw) final) :
      PhaseTrace level (count :: counts) state final

/-- The complete successful native recursion has an exact phase trace, with no separately supplied coins. -/
theorem phaseLoop_trace (level : Nat) (counts : List Nat) (state final : PhaseState)
    (result : phaseLoop level counts state = .ok final) : PhaseTrace level counts state final := by
  induction counts generalizing level state with
  | nil =>
    have same : state = final := Except.ok.inj result
    subst final
    exact .nil level state
  | cons count counts ih =>
    rw [phaseLoop_cons] at result
    cases hp : phase level count state with
    | error e => simp only [hp, bind, Except.bind, reduceCtorEq] at result
    | ok next =>
      simp only [hp, bind, Except.bind] at result
      obtain ⟨boundary, draw, hb, hd, same⟩ := phase_success level count state next hp
      rw [same] at result
      exact .cons level count counts state boundary draw final hb hd (ih (level+1) _ result)

end LeanVmSecurity.Prover.PcsNative

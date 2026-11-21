/-
  Recursion.NodeExtractor.Layout

  The verifier's announced sizes, layout and stack commitment, state-passing, the tables' bus
  flushes as data, equal to the run of their programs.
-/

module

public import Recursion.NodeExtractor.Bus
public import Recursion.NodeExtractor.Whir
import all Statement.LeanVmVerifier
public import LeanVM.Protocol.EndToEnd.Complete.Flushes

/-!
# The layout and the stack's commitment, state-passing

The verifier's tables name their columns by strings. Here each table's flushes are built over the
columns' numbers (`flushesArithD`, …, `flushesKeccakD`, each equal to the verifier's), and the
tables' bus data is a list (`tableBusD`, `tableBusD_eq`), from which the bus blocks are built
(`busBlocksD`, `busBlocksD_eq`).

* `readSizesS`: the announced sizes read and checked, and the layout (`readAnnouncedSizes`,
  `vrun_readAnnouncedSizes`);
* `commitStackS`: the stack's root read at the shape of the ladder's first level (`commitStack`,
  `vrun_commitStack`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open VerifierProgram

@[expose] public section

/-! ## The tables' flushes over the columns' numbers -/

/-- **`flushesArith`** over the columns' numbers. -/
def flushesArithD (opcode : ℕ) (multiply : Bool) : Flushes :=
  let va := [5, 6, 7]
  let vb := [8, 9, 10]
  let result : List Form :=
    if multiply then
      towerLanes.map fun lane ↦
        Form.sum (lane.map fun (j, k) ↦ Form.prod (va.getD j 0) (vb.getD k 0))
    else (List.range 3).map fun i ↦ (Form.col (va.getD i 0)).add (Form.col (vb.getD i 0))
  let f : Flushes := {}
  let f := f.stateStep 0 1
  let f := f.bytecode 0 14 opcode
    [Form.col 2, Form.col 3, Form.col 4, Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod 1 2) 11 va
  let f := f.memoryCols (Form.prod 1 3) 12 vb
  f.memory (Form.prod 1 4) 13 result

theorem flushesArithD_eq : flushesArithD = flushesArith := rfl

/-- **`flushesSet`** over the columns' numbers. -/
def flushesSetD : Flushes :=
  let k := [3, 4, 5]
  let f : Flushes := {}
  let f := f.stateStep 0 1
  let f := f.bytecode 0 7 opSet (Form.col 2 :: k.map (Form.col ·) ++ [Form.const 0])
  f.memoryCols (Form.prod 1 2) 6 k

theorem flushesSetD_eq : flushesSetD = flushesSet := rfl

/-- **`flushesDeref`** over the columns' numbers. -/
def flushesDerefD : Flushes :=
  let v3 := [8, 9, 10]
  let gated := fun lane ↦ [Form.col lane, Form.prod 5 lane, Form.prod 6 lane]
  let store : List Form :=
    [Form.sum (gated (v3.getD 0 0) ++ [Form.prod 5 0 2, Form.prod 6 1]),
      Form.sum (gated (v3.getD 1 0)), Form.sum (gated (v3.getD 2 0))]
  let f : Flushes := {}
  let f := f.stateStep 0 1
  let f := f.bytecode 0 14 opDeref [Form.col 2, Form.col 3, Form.col 4, Form.col 5, Form.col 6]
  let f := f.memoryCols (Form.prod 1 2) 11 [7]
  let f := f.memory (Form.prod 7 3) 12 store
  f.memoryCols (Form.prod 1 4) 13 v3

theorem flushesDerefD_eq : flushesDerefD = flushesDeref := rfl

/-- **`flushesJump`** over the columns' numbers. -/
def flushesJumpD : Flushes :=
  let f : Flushes := {}
  let f := f.stateDerived 0 1
    (((Form.prod 13 6).add (Form.prod 13 0 1)).add (Form.col 0 1))
    (((Form.prod 13 7).add (Form.prod 13 1)).add (Form.col 1))
  let f := f.bytecode 0 11 opJump [Form.col 2, Form.col 3, Form.col 4, Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod 1 2) 8 [5]
  let f := f.memoryCols (Form.prod 1 3) 9 [6]
  f.memoryCols (Form.prod 1 4) 10 [7]

theorem flushesJumpD_eq : flushesJumpD = flushesJump := rfl

/-- **Equality of optional column numbers**, as a test. -/
def optBeq : Option ℕ → Option ℕ → Bool
  | none, none => true
  | some a, some b => decide (a = b)
  | _, _ => false

theorem optBeq_iff : ∀ a b : Option ℕ, optBeq a b = true ↔ a = b
  | none, none => by simp [optBeq]
  | some a, some b => by simp [optBeq]
  | none, some b => by simp [optBeq]
  | some a, none => by simp [optBeq]

/-- **`layoutLimb`**, the columns compared by `optBeq`. -/
def layoutLimbD (even odd : Option ℕ) (flag : ℕ) (missing : Option ℕ) : Form :=
  let a := match even with
    | some x => some x
    | none => missing
  let b := match odd with
    | some x => some x
    | none => missing
  if optBeq a b then
    match a with
    | none => Form.const 0
    | some a => Form.col a
  else
    Form.sum ((match a with
      | some a => [Form.col a, Form.prod flag a]
      | none => []) ++
      (match b with
      | some b => [Form.prod flag b]
      | none => []))

theorem layoutLimbD_eq : layoutLimbD = layoutLimb := by
  funext even odd flag missing
  unfold layoutLimbD layoutLimb
  have e1 : (match even with | some x => some x | none => missing) = even.orElse fun _ ↦ missing := by
    cases even <;> rfl
  have e2 : (match odd with | some x => some x | none => missing) = odd.orElse fun _ ↦ missing := by
    cases odd <;> rfl
  simp only [e1, e2]
  generalize (even.orElse fun _ ↦ missing) = a
  generalize (odd.orElse fun _ ↦ missing) = b
  by_cases h : a = b
  · rw [ite_eq_left ((optBeq_iff _ _).2 h), ite_eq_left h]
    cases a <;> rfl
  · rw [ite_eq_right (fun h' ↦ h ((optBeq_iff _ _).1 h')), ite_eq_right h]
    cases a <;> cases b <;> rfl

/-- **`flushesKeccak`** over the columns' numbers. -/
def flushesKeccakD : Flushes :=
  let oM := [2, 3, 4, 5]
  let f : Flushes := {}
  let f := f.stateStep 0 1
  let f := f.bytecode 0 91 opKeccak ((oM ++ [6, 7, 8, 9, 10, 11, 12, 13]).map (Form.col ·))
  let address := fun (cell : ℕ) ↦
    if cell < 4 then Form.prod 1 (oM.getD cell 0)
    else if cell < 8 then Form.prod 1 6 (cell - 4)
    else if cell = 8 then Form.prod 1 7
    else Form.prod 1 8 (cell - 9)
  let sides : List (ℕ × ℕ × Option ℕ) := [(15, 10, some 14), (40, 11, none)]
  sides.zipIdx.foldl (fun f ((lanes, flag, missing), side) ↦
    let lane := fun (l : Option ℕ) ↦ l.map (lanes + ·)
    (List.range 13).foldl (fun f cell ↦
      let values := ([0, 1] : List ℕ).map (fun h ↦
        let pick := fun (p : Option ℕ × Option ℕ) ↦ if h = 0 then p.1 else p.2
        layoutLimbD (lane (pick (cellLanes false cell)))
          (lane (pick (cellLanes true cell))) flag missing) ++ [Form.const 0]
      let count := 65 + 13 * side + cell
      if side = 0 then f.memory (address cell) count values
      else if cell = 0 then f.memory (Form.prod 1 9) count values
      else f.memoryIf (if cell = 1 then 12 else 13) (Form.prod 1 9 cell) count values) f) f

theorem flushesKeccakD_eq : flushesKeccakD = flushesKeccak := by
  have e1 : (["o_m0", "o_m1", "o_m2", "o_m3"].map (columnIndexByName keccakColumns)) = [2, 3, 4, 5] := by
    decide +kernel
  have e2 : (["o_tail", "o_b8", "o_cap", "o_out", "odd_in", "odd_out", "out_two", "out_all"].map
      (columnIndexByName keccakColumns)) = [6, 7, 8, 9, 10, 11, 12, 13] := by decide +kernel
  have e3 : columnIndexByName keccakColumns "pc" = 0 := by decide +kernel
  have e4 : columnIndexByName keccakColumns "fp" = 1 := by decide +kernel
  have e5 : columnIndexByName keccakColumns "cnt_bc" = 91 := by decide +kernel
  have e6 : columnIndexByName keccakColumns "o_tail" = 6 := by decide +kernel
  have e7 : columnIndexByName keccakColumns "o_b8" = 7 := by decide +kernel
  have e8 : columnIndexByName keccakColumns "o_cap" = 8 := by decide +kernel
  have e9 : columnIndexByName keccakColumns "odd_in" = 10 := by decide +kernel
  have e10 : columnIndexByName keccakColumns "free" = 14 := by decide +kernel
  have e11 : columnIndexByName keccakColumns "odd_out" = 11 := by decide +kernel
  have e12 : columnIndexByName keccakColumns "o_out" = 9 := by decide +kernel
  have e13 : columnIndexByName keccakColumns "out_two" = 12 := by decide +kernel
  have e14 : columnIndexByName keccakColumns "out_all" = 13 := by decide +kernel
  have e15 : keccakIn = 15 := by decide +kernel
  have e16 : keccakOut = 40 := by decide +kernel
  have e17 : keccakCnt = 65 := by decide +kernel
  unfold flushesKeccakD flushesKeccak
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    layoutLimbD_eq]

/-! ## The bus blocks -/

/-- **The tables' bus data**: each table's opcode, flushes and count columns. -/
def tableBusD : List (ℕ × Flushes × List ℕ) :=
  [(0, flushesArithD 0 false, [11, 12, 13, 14]), (1, flushesArithD 1 true, [11, 12, 13, 14]),
    (2, flushesSetD, [6, 7]), (3, flushesDerefD, [11, 12, 13, 14]), (4, flushesJumpD, [8, 9, 10, 11]),
    (5, flushesKeccakD, (List.range 27).map (65 + ·))]

/-- **The tables' count columns.** -/
def tableCountsD : List (List ℕ) :=
  [[11, 12, 13, 14], [11, 12, 13, 14], [6, 7], [11, 12, 13, 14], [8, 9, 10, 11],
    (List.range 27).map (65 + ·)]

theorem tableCounts_eq : ∀ t : Fin 6,
    (tables.getD t default).countColumns = tableCountsD.getD t [] := by
  intro t
  rw [EndToEnd.Complete.refCountColumns t]
  revert t
  decide +kernel

theorem tableBusD_eq : tableBusD = tables.map fun t ↦ (t.opcode, t.flushes, t.countColumns) := by
  simp only [tableBusD, tables, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
    flushesArithD_eq, flushesSetD_eq, flushesDerefD_eq, flushesJumpD_eq, flushesKeccakD_eq,
    opXor, opMul, opSet, opDeref, opJump, opKeccak, true_and, and_true]
  refine ⟨(tableCounts_eq 0).symm, (tableCounts_eq 1).symm, (tableCounts_eq 2).symm,
    (tableCounts_eq 3).symm, (tableCounts_eq 4).symm, (tableCounts_eq 5).symm⟩

/-- **The bus blocks of every table** (`busBlocks`) from the tables' bus data. -/
def busBlocksD (tableLogHeights tableRows : List ℕ) :
    List BusBlock × List BusBlock × List BusBlock :=
  let rows := List.zip tableBusD (List.zip tableLogHeights tableRows)
  (rows.flatMap fun ((opcode, flushes, _), h, n) ↦ flushes.push.map fun c ↦ ⟨h, n, c, opcode⟩,
    rows.flatMap fun ((opcode, flushes, _), h, n) ↦ flushes.pull.map fun c ↦ ⟨h, n, c, opcode⟩,
    rows.flatMap fun ((opcode, _, counts), h, n) ↦ counts.map fun l ↦ ⟨h, n, [Form.col l], opcode⟩)

theorem busBlocksD_eq (tableLogHeights tableRows : List ℕ) :
    busBlocksD tableLogHeights tableRows = busBlocks tableLogHeights tableRows := by
  unfold busBlocksD busBlocks
  rw [tableBusD_eq, List.zip_map_left]
  simp only [List.flatMap_map]
  rfl

/-- **The bus blocks are the data form's**, the direction the compiler takes. -/
theorem busBlocks_eq_D (tableLogHeights tableRows : List ℕ) :
    busBlocks tableLogHeights tableRows = busBlocksD tableLogHeights tableRows :=
  (busBlocksD_eq tableLogHeights tableRows).symm

/-! ## The announced sizes and the stack's commitment -/

/-- **The announced sizes** (`readAnnouncedSizes`): read and checked, the layout they give, its
stack's log-size checked; the layout and the rate. -/
def readSizesS (bytecode : List K) (s : VerifierProgramState) :
    Option ((Layout × ℕ) × VerifierProgramState) :=
  match readNS 8 s with
  | none => none
  | some (announced, s1) =>
    if announced.all (fun value ↦ value.limb 1 = 0 ∧ value.limb 2 = 0) then
      let logMemory := kToNat ((announced.headD 0).limb 0)
      let tableRows := ((announced.drop 1).take 6).map fun value ↦ kToNat (value.limb 0)
      let logInverseRate := kToNat ((announced.getLastD 0).limb 0)
      if 1 ≤ logInverseRate ∧ logInverseRate ≤ 4 then
        match buildLayout bytecode logMemory tableRows with
        | none => none
        | some layout =>
          if Whir.minLogStack ≤ layout.stackLog ∧ layout.stackLog ≤ Whir.maxLogStack then
            some ((layout, logInverseRate), s1)
          else none
      else none
    else none

/-- **The stack's commitment** (`commitStack`): its root read at the shape of the ladder's first
level. -/
def commitStackS (logN logInvRate : ℕ) (s : VerifierProgramState) :
    Option VerifierProgramState :=
  match Whir.ladder logN logInvRate with
  | none => none
  | some [] => none
  | some (level :: _) =>
    match levelShape logN level (2 ^ level.fold) with
    | (height, width) => commitS height width s

section Eq

variable (H : Bytes → Option Digest)

theorem vrun_liftOption {α : Type} (o : Option α) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (liftOption o) s = o.map (·, s) := by
  cases o <;> rfl

theorem vrun_readAnnouncedSizes (bytecode : List K) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (readAnnouncedSizes bytecode) s = readSizesS bytecode s := by
  unfold readAnnouncedSizes readSizesS
  simp only [vrun_bind', vrun_readScalars, show tables.length = 6 from rfl]
  rcases readNS (2 + 6) s with _ | ⟨announced, s1⟩
  · rfl
  simp only [Option.bind_some, vrun_require]
  split
  · simp only [Option.bind_some]
    split
    · simp only [Option.bind_some, vrun_liftOption]
      rcases buildLayout bytecode _ _ with _ | layout
      · rfl
      simp only [Option.map_some, Option.bind_some]
      split <;> rfl
    · rfl
  · rfl

theorem vrun_commitStack (logN logInvRate : ℕ) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (commitStack logN logInvRate) s =
      (commitStackS logN logInvRate s).map ((), ·) := by
  unfold commitStack commitStackS
  simp only [vrun_bind', vrun_liftOption]
  rcases Whir.ladder logN logInvRate with _ | _ | ⟨level, rest⟩
  · rfl
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rcases levelShape logN level (2 ^ level.fold) with ⟨height, width⟩
  simp only [vrun_readCommitment]

end Eq

end

end Recursion.NodeExtractor

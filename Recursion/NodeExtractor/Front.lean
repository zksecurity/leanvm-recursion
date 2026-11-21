/-
  Recursion.NodeExtractor.Front

  The verifier's front with a second public digest, the phases composed, state-passing, equal to
  the run of its program.
-/

module

public import Recursion.NodeExtractor.Layout
public import Recursion.NodeExtractor.Ring
public import RecursionStatement.Events

/-!
# The front, state-passing

The verifier's front (`openingFront`) up to the stacked opening's batching challenge, with the
public-input phase for two digests: the announced sizes and the layout, the stack's commitment,
the bus, the table phase, the public input, the Keccak phase, ring switching and the batching
challenge (`frontS`). Its claims on the stack are data (`StackD`): the ring-switching claim, and
each column claim at its column's placement (`columnD`).

The front is cut after each phase (`afterSizesP`, …, `afterKeccakP`, and `afterSizesS`, …,
`afterKeccakS`), each cut equal to the run of the program's (`vrun_afterKeccak`, …,
`vrun_afterSizes`); `vrun_openingFront₂`: the run of the front is `frontS`, its claims the data's
(`frontT`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Claims Recursion.SecondDigest
open VerifierProgram

@[expose] public section

/-- **A column claim on the stack** (`ColumnClaim.stackClaim`), at its column's placement. -/
def columnD (layout : Layout) (c : ColumnClaim) : StackD :=
  .column ((layout.placement c.column).stackPoint c.point layout.stackLog) c.value

theorem columnD_toT (layout : Layout) (c : ColumnClaim) :
    (columnD layout c).toT = c.stackClaim layout := rfl

/-! ## The front's cuts, as programs -/

/-- The front after the Keccak phase: ring switching and the batching challenge. -/
def afterKeccakP (layout : Layout) (R : ℕ) (claims : List ColumnClaim) (point slices : List E) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let (ringTarget, ringWeight) ← ringSwitch point slices
  let ρ ← VerifierProgram.sampleChallenge
  return ((layout, R), ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout),
    ρ)

/-- The front after the public input: the Keccak phase on. -/
def afterPublicP (layout : Layout) (R : ℕ) (claims : List ColumnClaim) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let (claims, point, slices) ← keccakPhaseClaims layout claims
  afterKeccakP layout R claims point slices

/-- The front after the table phase: the public input on. -/
def afterTablesP (publicInput second : Digest) (layout : Layout) (R : ℕ) (claims : List ColumnClaim) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let publicClaims ← publicInputPhase₂ layout publicInput second
  afterPublicP layout R (claims ++ publicClaims)

/-- The front after the bus: the table phase on. -/
def afterBusP (publicInput second : Digest) (layout : Layout) (R : ℕ) (bus : BusResult) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let claims ← tablePhaseClaims layout bus
  afterTablesP publicInput second layout R claims

/-- The front after the stack's commitment: the bus on. -/
def afterCommitP (publicInput second : Digest) (layout : Layout) (R : ℕ) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  let bus ← verifyBusBalance computedBytecodeValue layout
  afterBusP publicInput second layout R bus

/-- The front after the announced sizes: the stack's commitment on. -/
def afterSizesP (publicInput second : Digest) (layout : Layout) (R : ℕ) :
    VerifierProgram ((Layout × ℕ) × List StackClaim × E) := do
  commitStack layout.stackLog R
  afterCommitP publicInput second layout R

theorem openingFront_eq (bytecode : List K) (publicInput second : Digest) :
    openingFront bytecode (publicInputPhase₂ · publicInput second) =
      (readAnnouncedSizes bytecode).bind fun x ↦ afterSizesP publicInput second x.1 x.2 := rfl

/-! ## The front's cuts, state-passing -/

/-- `afterKeccakP`, state-passing. -/
def afterKeccakS (layout : Layout) (R : ℕ) (claims : List ColumnClaim) (point slices : List E)
    (s : VerifierProgramState) : ((Layout × ℕ) × List StackD × E) × VerifierProgramState :=
  match ringSwitchS slices s with
  | ((target, coefficients), s1) =>
    match sampleS s1 with
    | (ρ, s2) =>
      (((layout, R), .ring (layout.placement qkeccak) point coefficients target ::
        claims.map (columnD layout), ρ), s2)

/-- `afterPublicP`, state-passing. -/
def afterPublicS (layout : Layout) (R : ℕ) (claims : List ColumnClaim) (s : VerifierProgramState) :
    Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match keccakPhaseS (layout.tableLogHeights.getD 5 0) claims s with
  | none => none
  | some ((claims', point, slices), s1) => some (afterKeccakS layout R claims' point slices s1)

/-- `afterTablesP`, state-passing. -/
def afterTablesS (publicInput second : Digest) (layout : Layout) (R : ℕ) (claims : List ColumnClaim)
    (s : VerifierProgramState) : Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match publicPhaseS (layout.placement memory0).variableCount publicInput second s with
  | none => none
  | some (publicClaims, s1) => afterPublicS layout R (claims ++ publicClaims) s1

/-- `afterBusP`, state-passing. -/
def afterBusS (publicInput second : Digest) (layout : Layout) (R : ℕ) (bus : BusResult)
    (s : VerifierProgramState) : Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match tablePhaseS layout.tableLogHeights bus s with
  | none => none
  | some (claims, s1) => afterTablesS publicInput second layout R claims s1

/-- `afterCommitP`, state-passing. -/
def afterCommitS (publicInput second : Digest) (layout : Layout) (R : ℕ)
    (s : VerifierProgramState) : Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match busS layout s with
  | none => none
  | some (bus, s1) => afterBusS publicInput second layout R bus s1

/-- `afterSizesP`, state-passing. -/
def afterSizesS (publicInput second : Digest) (layout : Layout) (R : ℕ)
    (s : VerifierProgramState) : Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match commitStackS layout.stackLog R s with
  | none => none
  | some s1 => afterCommitS publicInput second layout R s1

/-- **The front with a second public digest** (`openingFront` at `publicInputPhase₂`): the layout
and the rate, the claims on the stack, the batching challenge. -/
def frontS (bytecode : List K) (publicInput second : Digest) (s : VerifierProgramState) :
    Option (((Layout × ℕ) × List StackD × E) × VerifierProgramState) :=
  match readSizesS bytecode s with
  | none => none
  | some ((layout, R), s1) => afterSizesS publicInput second layout R s1

/-- The front's value from its data: the claims as claims on the stack. -/
def frontT (r : ((Layout × ℕ) × List StackD × E) × VerifierProgramState) :
    ((Layout × ℕ) × List StackClaim × E) × VerifierProgramState :=
  ((r.1.1, r.1.2.1.map StackD.toT, r.1.2.2), r.2)

section Eq

variable (H : Bytes → Option Digest)

theorem ring_toT (layout : Layout) (point coefficients : List E) (target : E) :
    (StackD.ring (layout.placement qkeccak) point coefficients target).toT =
      ringSwitchClaim layout target fun rPrime ↦ ringWeight point rPrime coefficients := by
  unfold StackD.toT StackD.weight StackD.value ringSwitchClaim
  simp only [ringWeightD_eq]

theorem afterKeccakS_eq (layout : Layout) (R : ℕ) (claims : List ColumnClaim) (point slices : List E)
    (s : VerifierProgramState) :
    afterKeccakS layout R claims point slices s =
      (((layout, R), .ring (layout.placement qkeccak) point (ringSwitchS slices s).1.2
          (ringSwitchS slices s).1.1 :: claims.map (columnD layout),
        (sampleS (ringSwitchS slices s).2).1), (sampleS (ringSwitchS slices s).2).2) := by
  unfold afterKeccakS
  generalize ringSwitchS slices s = r
  rcases r with ⟨⟨target, coefficients⟩, s1⟩
  dsimp only

theorem vrun_afterKeccak (layout : Layout) (R : ℕ) (claims : List ColumnClaim)
    (point slices : List E) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterKeccakP layout R claims point slices) s =
      some (frontT (afterKeccakS layout R claims point slices s)) := by
  rw [afterKeccakS_eq]
  unfold afterKeccakP
  rw [vrun_bind', vrun_ringSwitch, Option.bind_some, vrun_bind', vrun_sampleChallenge,
    Option.bind_some, vrun_pure]
  simp only [frontT, List.map_cons, List.map_map, ring_toT]
  rfl

theorem vrun_afterPublic (layout : Layout) (R : ℕ) (claims : List ColumnClaim)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterPublicP layout R claims) s =
      (afterPublicS layout R claims s).map frontT := by
  unfold afterPublicP afterPublicS
  rw [vrun_bind', vrun_keccakPhaseClaims]
  generalize keccakPhaseS (layout.tableLogHeights.getD 5 0) claims s = r
  rcases r with _ | ⟨⟨claims', point, slices⟩, s1⟩
  · rfl
  rw [Option.bind_some, Option.map_some]
  exact vrun_afterKeccak H layout R claims' point slices s1

theorem vrun_afterTables (publicInput second : Digest) (layout : Layout) (R : ℕ)
    (claims : List ColumnClaim) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterTablesP publicInput second layout R claims) s =
      (afterTablesS publicInput second layout R claims s).map frontT := by
  unfold afterTablesP afterTablesS
  rw [vrun_bind', vrun_publicInputPhase₂]
  generalize publicPhaseS (layout.placement memory0).variableCount publicInput second s = r
  rcases r with _ | ⟨publicClaims, s1⟩
  · rfl
  rw [Option.bind_some]
  exact vrun_afterPublic H layout R (claims ++ publicClaims) s1

theorem vrun_afterBus (publicInput second : Digest) (layout : Layout) (R : ℕ) (bus : BusResult)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterBusP publicInput second layout R bus) s =
      (afterBusS publicInput second layout R bus s).map frontT := by
  unfold afterBusP afterBusS
  rw [vrun_bind', vrun_tablePhaseClaims]
  generalize tablePhaseS layout.tableLogHeights bus s = r
  rcases r with _ | ⟨claims, s1⟩
  · rfl
  rw [Option.bind_some]
  exact vrun_afterTables H publicInput second layout R claims s1

theorem vrun_afterCommit (publicInput second : Digest) (layout : Layout) (R : ℕ)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterCommitP publicInput second layout R) s =
      (afterCommitS publicInput second layout R s).map frontT := by
  unfold afterCommitP afterCommitS
  rw [vrun_bind', vrun_verifyBusBalance]
  generalize busS layout s = r
  rcases r with _ | ⟨bus, s1⟩
  · rfl
  rw [Option.bind_some]
  exact vrun_afterBus H publicInput second layout R bus s1

theorem vrun_afterSizes (publicInput second : Digest) (layout : Layout) (R : ℕ)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (afterSizesP publicInput second layout R) s =
      (afterSizesS publicInput second layout R s).map frontT := by
  unfold afterSizesP afterSizesS
  rw [vrun_bind', vrun_commitStack]
  generalize commitStackS layout.stackLog R s = r
  rcases r with _ | s1
  · rfl
  rw [Option.map_some, Option.bind_some]
  exact vrun_afterCommit H publicInput second layout R s1

theorem vrun_openingFront₂ (bytecode : List K) (publicInput second : Digest)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (openingFront bytecode (publicInputPhase₂ · publicInput second)) s =
      (frontS bytecode publicInput second s).map frontT := by
  rw [openingFront_eq, vrun_bind, vrun_readAnnouncedSizes]
  unfold frontS
  generalize readSizesS bytecode s = r
  rcases r with _ | ⟨⟨layout, R⟩, s1⟩
  · rfl
  rw [Option.bind_some]
  exact vrun_afterSizes H publicInput second layout R s1

end Eq

end

end Recursion.NodeExtractor

/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.Fingerprint, Bus, BusSecurity, and TableSumcheck.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Soundness
public import ArkLib.ProofSystem.Sumcheck.Interaction.Knowledge

/-! The logical committed stack, executed-row witness, and current §5–§6 algebra. Virtual Keccak outputs are retained logical columns; their claims are discharged by Keccak GKR. Padding cells are arbitrary witness data, not assumed to be the honest padding row. -/

@[expose] public section

namespace LeanVmSecurity.Protocol

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open OracleComp

noncomputable section

/-- Proof-only finite enumeration of the extension field. -/
instance : Fintype E := Fintype.ofFinite E

/-- Uniform extension-field challenges, independent at each authored verifier prefix. -/
instance : SampleableType E := SampleableType.ofFintype E

/-- An error numerator divided by the cardinality of the extension field. -/
def overE (n : ℕ) : ENNReal := (n : ENNReal) / Fintype.card E

/-- The six instruction tables in specification order. -/
def tableOpcode (t : Fin 6) : Opcode :=
  ![Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak] t

/-- Public row counts and memory size, sent before the stack commitment. -/
structure Layout where
  /-- Executed rows, excluding commitment padding. -/
  executed : Fin 6 → ℕ
  /-- Memory log-size. -/
  memoryLog : ℕ

/-- Least power-of-two height; Keccak packs at least 512 permutations. -/
def Layout.height (l : Layout) (t : Fin 6) : ℕ :=
  max (if t.val = 5 then 9 else 0) (Nat.clog 2 (max 1 (l.executed t)))

/-- The maximum table log-height. -/
@[irreducible] def Layout.maxHeight (l : Layout) : ℕ := (List.ofFn l.height).foldl max 0

/-- Verifier-enforced bounds on announced executed rows and memory. -/
def Layout.Valid (l : Layout) : Prop :=
  (∀ t, l.executed t ≤ 2 ^ maxLogRows) ∧ minLogMem ≤ l.memoryLog ∧ l.memoryLog ≤ maxLogMem

/-- Logical stack data: executed rows and arbitrary committed padding, with Keccak virtual outputs retained for the separate GKR relation. -/
structure Stack (prog : Program) where
  /-- Executed rows, memory limbs, and finalize counts. -/
  execution : Witness prog
  /-- Padding rows following the executed rows of each table. -/
  padding : Fin 6 → List (Array K)

/-- All logical rows of a padded table. -/
def Stack.rows {prog : Program} (q : Stack prog) (t : Fin 6) : List (Array K) :=
  q.execution.rows (tableOpcode t) ++ q.padding t

/-- Prefix consistency with the public layout; this does not assert any AIR or bus relation. -/
def Stack.Fits {prog : Program} (q : Stack prog) (l : Layout) : Prop :=
  l.Valid ∧ WellShapedData q.execution.data ∧
    (imageOf q.execution.data).1 = l.memoryLog ∧
    ∀ t, (q.execution.rows (tableOpcode t)).length = l.executed t ∧
      (q.rows t).length = 2 ^ l.height t ∧
      ∀ row ∈ q.rows t, row.size = opcodeWidth (tableOpcode t)

/-- Equality-kernel factor on two field coordinates. -/
def eqFactor (a b : E) : E := (1 - a) * (1 - b) + a * b

/-- Low-bit-first Boolean coordinate of an integer. -/
def bit (i k : ℕ) : E := if i.testBit k then 1 else 0

/-- Multilinear extension in low-bit-first order; points are stored in coordinate order. -/
def mle (n : ℕ) (values : ℕ → E) (z : List E) : E :=
  ∑ i : Fin (2 ^ n), values i.val * ∏ k : Fin n, eqFactor (z.getD k.val 0) (bit i.val k.val)

/-- Extension of a column of a logical padded table. -/
def column {prog : Program} (q : Stack prog) (l : Layout) (t : Fin 6) (c : ℕ)
    (z : List E) : E :=
  mle (l.height t) (fun i ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0)) z

/-- Clean variable numbers routed to the physical specification column order. -/
def physicalColumn (t : Fin 6) (i : ℕ) : ℕ :=
  if t.val = 4 then jumpCircuitColumn i else i

/-- Extend a Clean expression to an extension-field polynomial in physical columns. -/
def rowPolynomial (t : Fin 6) : Expression K → MvPolynomial ℕ E
  | .var v => .X (physicalColumn t v.index)
  | .const c => .C (ofK c)
  | .add a b => rowPolynomial t a + rowPolynomial t b
  | .mul a b => rowPolynomial t a * rowPolynomial t b

/-- Actual AIR residuals of a table, including JUMP's two local witnesses. -/
def constraints (t : Fin 6) : List (MvPolynomial ℕ E) :=
  ((opcodeOperations (tableOpcode t)).constraints).map (rowPolynomial t)

/-- The number of AIR residuals across all six tables. -/
def constraintCount : ℕ := ((List.finRange 6).map fun t ↦ (constraints t).length).sum

/-- Offset of a table's constraint powers in the batch challenge. -/
def constraintOffset (t : Fin 6) : ℕ :=
  ((List.finRange 6).take t.val |>.map fun j ↦ (constraints j).length).sum

/-- The fingerprint of an extension-field tuple, with four alpha coordinates. -/
def fingerprintE (α : Fin 4 → E) (tuple : Fin 16 → E) : E :=
  ∑ i : Fin 16, tuple i * ∏ k : Fin 4, eqFactor (α k) (bit i.val k.val)

/-- The sixteen-coordinate K-valued bus fingerprint. -/
def fingerprint (α : Fin 4 → E) (tuple : Vector K 16) : E :=
  fingerprintE α (fun i ↦ ofK tuple[i])

/-- Grand product of a natural-multiplicity multiset of bus tuples. -/
def sideProduct (α : Fin 4 → E) (β : E) (tuples : Multiset (Vector K 16)) : E :=
  (tuples.map fun t ↦ β - fingerprint α t).prod

/-- Every tuple has a distinct formal fingerprint; equality of product polynomials retains natural multiplicities. -/
def productPolynomial (tuples : Multiset (Vector K 16)) : MvPolynomial (Fin 5) K :=
  (tuples.map fun tuple ↦ (MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) K) -
    ∑ i : Fin 16, MvPolynomial.C tuple[i] *
      ∏ k : Fin 4, if i.val.testBit k.val then MvPolynomial.X k.castSucc
        else 1 - MvPolynomial.X k.castSucc).prod

/-- Unique factorization recovers the multiset rather than field-valued multiplicities. -/
theorem productPolynomial_injective : Function.Injective productPolynomial := by sorry

/-- Fixed multisets collide at at most the degree-over-field-size probability. -/
theorem fingerprint_collision_le (P Q : Multiset (Vector K 16)) (μ : ℕ)
    (hne : P ≠ Q) (hP : P.card ≤ 2 ^ μ) (hQ : Q.card ≤ 2 ^ μ) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      sideProduct ab.1 ab.2 P = sideProduct ab.1 ab.2 Q] ≤ overE (4 * 2 ^ μ) := by sorry

/-- Padding row used only for the public leaf correction, including Keccak's zero-state output. -/
def paddingRow (t : Fin 6) (c : ℕ) : E :=
  if h : t.val = 5 ∧ 90 ≤ c ∧ c < 115 then
    ofK (wordLane (keccakState (fun _ ↦ 0) ⟨c - 90, by omega⟩)) else 0

/-- Every row-local bus flush, in the actual Clean circuit order. -/
def flushes (t : Fin 6) : List (AbstractInteraction K) :=
  (opcodeOperations (tableOpcode t)).interactions

/-- Coordinates of one flush as polynomials of physical table columns. -/
def flushTuple (t : Fin 6) (f : AbstractInteraction K) (v : ℕ → E) : Fin 16 → E :=
  fun i ↦ if i.val = 0 then ofK (channelSep f.channel)
    else MvPolynomial.eval v (rowPolynomial t (f.msg.toList.getD (i.val - 1) (.const 0)))

/-- Exactly the read-count columns; finalization counts are excluded. -/
def countColumns (t : Fin 6) : List ℕ :=
  if t.val = 0 ∨ t.val = 1 then [11, 12, 13, 14]
  else if t.val = 2 then [6, 7]
  else if t.val = 3 then [11, 12, 13, 14]
  else if t.val = 4 then [10, 11, 12, 13]
  else List.range 27 |>.map (· + 13)

/-- A source block in one of the three product trees. -/
inductive Source where
  /-- One initial/final VM-state tuple. -/
  | state (push : Bool)
  /-- Memory seed or finalize block. -/
  | memory (push : Bool)
  /-- Bytecode seed or finalize block. -/
  | bytecode (push : Bool)
  /-- One flush from every row of a table. -/
  | table (t : Fin 6) (f : AbstractInteraction K)
  /-- One read-count column of a table. -/
  | count (t : Fin 6) (c : ℕ)

/-- Block log-height in the public layout. -/
def Source.height (l : Layout) (prog : Program) : Source → ℕ
  | .state _ => 0
  | .memory _ => l.memoryLog
  | .bytecode _ => prog.logSize
  | .table t _ | .count t _ => l.height t

/-- Blocks ordered by channel boundaries and then by table and flush. -/
def sources (side : Fin 3) : List Source :=
  if side.val = 2 then (List.finRange 6).flatMap fun t ↦ (countColumns t).map (.count t)
  else
    let push := side.val = 0
    [.state push, .memory push, .bytecode push] ++
      (List.finRange 6).flatMap fun t ↦
        ((flushes t).filter fun f ↦ if push then f.direction == .push else f.direction == .pull).map (.table t)

/-- Stable descending-size block layout, so every offset is aligned to its block height. -/
def sortedSources (l : Layout) (prog : Program) (side : Fin 3) : List Source :=
  (sources side).mergeSort fun a b ↦ decide (b.height l prog ≤ a.height l prog)

/-- Number of leaves before the ambient one-padding. -/
def leafCount (l : Layout) (prog : Program) (side : Fin 3) : ℕ :=
  ((sources side).map fun s ↦ 2 ^ s.height l prog).sum

/-- Common product-tree depth, derived from the largest of the three leaf stacks. -/
@[irreducible] def Layout.busDepth (l : Layout) (prog : Program) : ℕ :=
  Nat.clog 2 (max 1 ((List.ofFn (leafCount l prog)).foldl max 0))

/-- A boundary column whose value enters the opening pool. -/
inductive BoundaryColumn where
  /-- One memory limb. -/
  | memory (limb : Fin 3)
  /-- Memory finalize-count column. -/
  | memoryFinalize
  /-- Bytecode finalize-count column. -/
  | bytecodeFinalize
  deriving DecidableEq, Fintype

/-- A logical column claim: physical table column or array-boundary column. -/
inductive ColumnId where
  /-- Table coordinate, including Keccak's virtual output lanes. -/
  | table (t : Fin 6) (c : ℕ)
  /-- Boundary column. -/
  | boundary (c : BoundaryColumn)

/-- Claim pool entry; Keccak output columns route to the separate permutation reduction. -/
structure ColumnClaim where
  /-- Claimed logical column. -/
  column : ColumnId
  /-- Coordinate-order point, low variables first. -/
  point : List E
  /-- Claimed extension-field value. -/
  value : E

/-- The five committed boundary columns, sent once each. -/
abbrev BoundaryValues := BoundaryColumn → E

/-- Interpret boundary columns on the same fixed committed stack. -/
def boundaryValue {prog : Program} (q : Stack prog) (l : Layout) (z : List E) : BoundaryColumn → E
  | .memory j => mle l.memoryLog (fun i ↦ ofK (((imageOf q.execution.data).2
      ⟨i % 2 ^ (imageOf q.execution.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).limb j)) z
  | .memoryFinalize => mle l.memoryLog (fun i ↦ ofK (q.execution.memoryFinalize
      ⟨i % 2 ^ (imageOf q.execution.data).1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) z
  | .bytecodeFinalize => mle prog.logSize (fun i ↦ ofK (q.execution.bytecodeFinalize
      ⟨i % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)) z

/-- The actual polynomial value owed by a pooled logical column claim. -/
def ColumnClaim.Holds {prog : Program} (q : Stack prog) (l : Layout) (c : ColumnClaim) : Prop :=
  c.value = match c.column with
    | .table t j => LeanVmSecurity.Protocol.column q l t j c.point
    | .boundary j => boundaryValue q l c.point j

/-- Logical Keccak column routing into the stack, and out to Keccak GKR. -/
inductive ClaimDestination where
  /-- Ordinary committed metadata/count column. -/
  | committed
  /-- Packed Keccak input/middle state, with its five slot bits. -/
  | keccakSlot (segment : Fin 2) (lane : Fin 25)
  /-- Virtual output, discharged by Keccak GKR. -/
  | keccakOutput (lane : Fin 25)

/-- Current 115-column Keccak routing: 40 metadata, 25 input, 25 middle, 25 virtual output. -/
def claimDestination (t : Fin 6) (c : Fin (opcodeWidth (tableOpcode t))) : ClaimDestination :=
  if h : t.val = 5 ∧ 40 ≤ c.val ∧ c.val < 90 then
    .keccakSlot ⟨(c.val - 40) / 25, by omega⟩ ⟨(c.val - 40) % 25, Nat.mod_lt _ (by decide)⟩
  else if h : t.val = 5 ∧ 90 ≤ c.val ∧ c.val < 115 then
    .keccakOutput ⟨c.val - 90, by omega⟩ else .committed

/-- The committed rows satisfy the public caps on executed rows, including the strict natural-number read cap. -/
theorem Stack.caps {prog : Program} {q : Stack prog} {l : Layout} (hf : q.Fits l) :
    Caps q.execution := by sorry

end
end LeanVmSecurity.Protocol

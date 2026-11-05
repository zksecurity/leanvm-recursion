/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.Bus and BusSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.GrandProduct

/-! Bus fingerprinting, three product trees, shared GKR point, and the leaf-decomposition seam. The witness is the same logical stack at every prefix, bound by equality to `q₀`. Public input and Keccak validity are external obligations, not assumed riders of this protocol. -/

@[expose] public section

namespace LeanVmSecurity.Protocol.Bus

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- Public index-column evaluation, using low-first g-power addresses. -/
def indexColumn (κ : ℕ) (z : List E) : E :=
  ∏ k : Fin κ, ((1 - z.getD k.val 0) + z.getD k.val 0 * ofK (gpow (2 ^ k.val)))

/-- The side's table polynomial, before the public padding correction. -/
def form (α : Fin 4 → E) (β : E) (s : Source) (v : ℕ → E) : E :=
  match s with
  | .table t f => β - fingerprintE α (flushTuple t f v)
  | .count _ c => v c
  | _ => 0

/-- Boundary-block leaf evaluation from public data and the five supplied boundary columns. -/
def boundaryLeaf (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (vals : BoundaryValues) (s : Source) (z : List E) : E :=
  match s with
  | .state push =>
    let r := if push then Regs.initial else Regs.final prog
    β - fingerprintE α (fun i ↦ if i.val = 0 then ofK (gpow 0)
      else if i.val = 1 then ofK r.pc else if i.val = 2 then ofK r.fp else 0)
  | .memory push => β - fingerprintE α (fun i ↦
      if i.val = 0 then ofK (gpow 1)
      else if i.val = 1 then indexColumn l.memoryLog z
      else if i.val = 2 then if push then 1 else vals .memoryFinalize
      else if h : 3 ≤ i.val ∧ i.val < 6 then vals (.memory ⟨i.val - 3, by omega⟩) else 0)
  | .bytecode push => β - fingerprintE α (fun i ↦
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then indexColumn prog.logSize z
      else if i.val = 2 then if push then 1 else vals .bytecodeFinalize
      else if h : 3 ≤ i.val ∧ i.val < 14 then
        mle prog.logSize (fun j ↦ ofK ((entry (prog.code
          ⟨j % 2 ^ prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get ⟨i.val - 3, by omega⟩)) z
      else 0)
  | _ => 0

/-- Public correction for arbitrary padding cells; executed rows receive no correction. -/
def paddingCorrection (l : Layout) (α : Fin 4 → E) (β : E) (s : Source) (z : List E) : E :=
  match s with
  | .table t _ | .count t _ =>
      (1 - form α β s (paddingRow t)) *
        mle (l.height t) (fun i ↦ if l.executed t ≤ i then 1 else 0) z
  | _ => 0

/-- Corrected leaves fixed by the committed stack before GKR's challenges. -/
def sourceLeaf {prog : Program} (l : Layout) (q : Stack prog)
    (α : Fin 4 → E) (β : E) (s : Source) (i : ℕ) : E :=
  let z := List.ofFn fun k : Fin (s.height l prog) ↦ bit i k.val
  match s with
  | .table t _ | .count t _ =>
      form α β s (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0)) +
        if l.executed t ≤ i then 1 - form α β s (paddingRow t) else 0
  | _ => boundaryLeaf prog l α β (boundaryValue q l z) s z

/-- Stack the aligned source blocks and fill every unused ambient leaf with one. -/
def stackLeaves {prog : Program} (l : Layout) (q : Stack prog) (α : Fin 4 → E) (β : E) :
    List Source → ℕ → E
  | [], _ => 1
  | s :: rest, i => if i < 2 ^ s.height l prog then sourceLeaf l q α β s i
      else stackLeaves l q α β rest (i - 2 ^ s.height l prog)

/-- Three common-depth leaf vectors: push, pull, count. -/
def leaves {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E)
    (q : Stack prog) (side : Fin 3) (i : ℕ) : E :=
  stackLeaves l q α β (sortedSources l prog side) i

/-- Every source block's public selector weight at the shared leaf point. -/
def selectorWeight (μ κ offset : ℕ) (ζ : List E) : E :=
  ∏ k : Fin (μ - κ), eqFactor (ζ.getD (κ + k.val) 0) (bit (offset / 2 ^ κ) k.val)

/-- Sum a block expression with its aligned selector weight. -/
def sumBlocks (prog : Program) (l : Layout) (ζ : List E)
    (value : Source → E) : List Source → ℕ → E
  | [], _ => 0
  | s :: rest, offset =>
      selectorWeight (l.busDepth prog) (s.height l prog) offset ζ * value s +
        sumBlocks prog l ζ value rest (offset + 2 ^ s.height l prog)

/-- The contribution of one table to one side, at supplied column evaluations. -/
def tableForm (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E) (ζ : List E)
    (side : Fin 3) (t : Fin 6) (v : ℕ → E) : E :=
  sumBlocks prog l ζ (fun s ↦ match s with
    | .table j _ | .count j _ => if j = t then form α β s v else 0
    | _ => 0) (sortedSources l prog side) 0

/-- Polynomial form of one table-owned source block. -/
def formPolynomial (α : Fin 4 → E) (β : E) : Source → MvPolynomial ℕ E
  | .table t f => MvPolynomial.C β - ∑ i : Fin 16,
      MvPolynomial.C (∏ k : Fin 4, eqFactor (α k) (bit i.val k.val)) *
        (if i.val = 0 then MvPolynomial.C (ofK (channelSep f.channel))
          else rowPolynomial t (f.msg.toList.getD (i.val - 1) (.const 0)))
  | .count _ c => MvPolynomial.X c
  | _ => 0

/-- Public selector-weighted bus form as a quadratic polynomial in one table's columns. -/
def tableFormPolynomial (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (side : Fin 3) (t : Fin 6) : MvPolynomial ℕ E :=
  let blocks := sortedSources l prog side
  ∑ j : Fin blocks.length,
    let s := blocks[j]
    let offset := ((blocks.take j.val).map fun b ↦ 2 ^ b.height l prog).sum
    MvPolynomial.C (selectorWeight (l.busDepth prog) (s.height l prog) offset ζ) *
      match s with
      | .table t' _ | .count t' _ => if t' = t then formPolynomial α β s else 0
      | _ => 0

/-- The row evaluator and formal polynomial describe the same bus debt. -/
theorem tableForm_eq_eval (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (side : Fin 3) (t : Fin 6) (v : ℕ → E) :
    tableForm prog l α β ζ side t v =
      MvPolynomial.eval v (tableFormPolynomial prog l α β ζ side t) := by sorry

/-- Public boundary, per-block correction, and unused-leaf contribution. -/
def publicPart (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (ζ : List E) (vals : BoundaryValues) (side : Fin 3) : E :=
  let blocks := sortedSources l prog side
  sumBlocks prog l ζ (fun s ↦ boundaryLeaf prog l α β vals s (ζ.take (s.height l prog)) +
    paddingCorrection l α β s (ζ.take (s.height l prog))) blocks 0 +
      (1 - sumBlocks prog l ζ (fun _ ↦ 1) blocks 0)

/-- The bus output: one shared point, three table debts, and the boundary claims. -/
structure Output where
  /-- Fingerprint challenge retained for rebuilding all table bus forms. -/
  alpha : Fin 4 → E
  /-- Multiset-product challenge. -/
  beta : E
  /-- The actual GKR terminal point; no new zerocheck point is drawn. -/
  point : List E
  /-- Remainder for push, pull, and count. -/
  remainders : Fin 3 → E
  /-- Boundary column evaluations pooled for the PCS. -/
  boundary : BoundaryValues
  /-- Whether all public checks passed. -/
  active : Bool

/-- Convert the three leaf claims and boundary values into the table-sumcheck debts. -/
def output (prog : Program) (l : Layout) (α : Fin 4 → E) (β : E)
    (c : GrandProduct.Claim) (vals : BoundaryValues) (active : Bool) : Output :=
  ⟨α, β, c.point, fun s ↦ c.values s - publicPart prog l α β c.point vals s, vals, active⟩

/-- The five boundary claims at their own low-coordinate points. -/
def Output.claims (prog : Program) (l : Layout) (o : Output) : List ColumnClaim :=
  ([BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize, .bytecodeFinalize].map fun c ↦
    let κ := match c with | .memory _ | .memoryFinalize => l.memoryLog | .bytecodeFinalize => prog.logSize
    (⟨.boundary c, o.point.take κ, o.boundary c⟩ : ColumnClaim))

/-- Each table's residual MLE is zero at the recycled point. -/
def RidersAt {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  ∀ t, ∀ C ∈ constraints t, GrandProduct.rider l q t C (o.point.take (l.height t)) = 0

/-- The exact leaf-decomposition endpoint: boundary claims and three debts, plus recycled rider claims. -/
def Terminal {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  o.active = true ∧ q.Fits l ∧ o.point.length = l.busDepth prog ∧ RidersAt l o q ∧
    (∀ c ∈ o.claims prog l, c.Holds q l) ∧
    ∀ side, o.remainders side = ∑ t : Fin 6,
      mle (l.height t) (fun i ↦ tableForm prog l o.alpha o.beta o.point side t
        (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (o.point.take (l.height t))

/-- The bus's semantic input obligation, excluding separately proved public input and Keccak validity. -/
def Input {prog : Program} (l : Layout) (q : Stack prog) : Prop :=
  q.Fits l ∧ q.execution.bus.Balanced ∧ q.execution.CountsNonzero ∧ GrandProduct.RidersZero l q

/-- Predicate after the fingerprint challenge, allowing just its fixed product collision. -/
def afterFingerprint {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E) (q : Stack prog) : Prop :=
  q.Fits l ∧ q.execution.CountsNonzero ∧ GrandProduct.RidersZero l q ∧
    (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 0 i.val) =
      ∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 1 i.val

/-- Terminal leaf predicate before sending boundary values. -/
def leafRelation {prog : Program} (l : Layout) (α : Fin 4 → E) (β : E)
    (c : GrandProduct.Claim) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ q.Fits l ∧ c.Holds (l.busDepth prog) (l.busDepth prog) (leaves l α β q) ∧
    ∀ t, ∀ C ∈ constraints t, GrandProduct.rider l q t C (c.point.take (l.height t)) = 0

/-- The boundary evaluations are the last message of the bus phase. -/
def terminalProtocol : Protocol := .public .sender BoundaryValues fun _ ↦ .done

/-- Public-coin bus protocol, sharing one announced root between pushes and pulls. -/
def protocol (prog : Program) (l : Layout) : Protocol :=
  .public .receiver ((Fin 4 → E) × E) fun _ ↦
    .public .sender (E × E) fun _ ↦
      GrandProduct.protocol terminalProtocol (GrandProduct.layers (l.busDepth prog)) 0

/-- Full prefix predicates on the actual transcript tree; every carrier remains `Stack prog`. -/
def labels (prog : Program) (l : Layout) : Retained.Labels (Stack prog) (protocol prog l).tree :=
  ⟨Input l, fun (ab : (Fin 4 → E) × E) ↦ ⟨afterFingerprint l ab.1 ab.2, fun (roots : E × E) ↦
    GrandProduct.labels l (l.busDepth prog) (leaves l ab.1 ab.2) terminalProtocol
      (fun c active ↦ ⟨leafRelation l ab.1 ab.2 c active, fun vals ↦
        Terminal l (output prog l ab.1 ab.2 c vals active)⟩)
      (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
      (decide (roots.2 ≠ 0))⟩⟩

/-- The named bus extractor consists entirely of identity stack maps. -/
def extractor (prog : Program) (l : Layout) (q₀ : Stack prog) := Retained.extractor q₀ (labels prog l)

/-- Concrete schedule: one joint alpha/beta draw, then the GKR's layer draws. -/
def challenges (prog : Program) (l : Layout) :
    RoundExtractor.ChallengeSchedule (protocol prog l).tree (protocol prog l).roles :=
  ⟨⟨$ᵗ ((Fin 4 → E) × E), overE (4 * 2 ^ l.busDepth prog)⟩, fun _ ↦
    ⟨PUnit.unit, fun (roots : E × E) ↦ GrandProduct.challenges terminalProtocol
      ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩ (GrandProduct.layers (l.busDepth prog)) 0
        ⟨[], ![roots.1, roots.1, roots.2]⟩⟩⟩

/-- Parse the bus endpoint from the actual transcript; abort exports no claim. -/
def outputClaim (prog : Program) (l : Layout) (path : (protocol prog l).tree.ExecutionPath) :
    Option Output := do
  let ab : (Fin 4 → E) × E := path.1
  let roots : E × E := path.2.1
  let (c, active, boundaryPath) ← GrandProduct.result terminalProtocol
    (GrandProduct.layers (l.busDepth prog)) 0 ⟨[], ![roots.1, roots.1, roots.2]⟩
    (decide (roots.2 ≠ 0)) path.2.2
  return output prog l ab.1 ab.2 c boundaryPath.1 active

/-- Bus endpoint claim family, with an explicit rejecting branch. -/
def claimFamily : ClaimFamily Unit := ⟨fun _ ↦ Option Output⟩

/-- The exact bound-stack bus terminal problem, ready for table/PCS composition. -/
def terminalProblem (prog : Program) (l : Layout) (q₀ : Stack prog) : Problem claimFamily where
  Witness _ _ := Stack prog
  admissible _ _ := True
  rel _ claim q := q = q₀ ∧ match claim with | none => False | some o => Terminal l o q
  rel_admissible := by sorry

/-- The named extractor's terminal knowledge is precisely the leaf decomposition into column claims and table debts. -/
def terminalRelation (prog : Program) (l : Layout) (q₀ : Stack prog) :
    TerminalRelation (extractor prog l q₀) (terminalProblem prog l q₀) (fun _ ↦ ())
      (outputClaim prog l) where
  witnessEquiv := Retained.terminalEquiv q₀ (labels prog l)
  knowledge_iff := by sorry

/-- Product-polynomial inequality persists with arbitrary padding: padding factors are beta-independent nonzero alpha polynomials (specification §8.3). -/
theorem padding_collision_le {prog : Program} (l : Layout) (q₀ : Stack prog)
    (hf : q₀.Fits l) (hne : ¬ q₀.execution.bus.Balanced) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      (∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 0 i.val) =
        ∏ i : Fin (2 ^ l.busDepth prog), leaves l ab.1 ab.2 q₀ 1 i.val] ≤
      overE (4 * 2 ^ l.busDepth prog) := by sorry

/-- The fingerprint draw's existential bad-witness event is bounded because every witness equals q₀. -/
theorem fingerprint_local_le (prog : Program) (l : Layout) (q₀ : Stack prog) :
    Pr{let ab ← ($ᵗ ((Fin 4 → E) × E))}[
      RoundExtractor.badChallenge (extractor prog l q₀) ab] ≤
        overE (4 * 2 ^ l.busDepth prog) := by sorry

/-- A nonzero count root forces every executed read counter to be nonzero, irrespective of padding. -/
theorem countRoot_nonzero {prog : Program} (l : Layout) (q : Stack prog)
    (hf : q.Fits l) (α : Fin 4 → E) (β : E)
    (hn : (∏ i : Fin (2 ^ l.busDepth prog), leaves l α β q 2 i.val) ≠ 0) :
    q.execution.CountsNonzero := by sorry

/-- The boundary values and public corrections give exactly the three table debts. -/
theorem leaf_decomposition {prog : Program} (l : Layout) (q : Stack prog)
    (hf : q.Fits l) (α : Fin 4 → E) (β : E) (ζ : List E)
    (hz : ζ.length = l.busDepth prog) (side : Fin 3) :
    mle (l.busDepth prog) (leaves l α β q side) ζ =
      publicPart prog l α β ζ (boundaryValue q l ζ) side +
        ∑ t : Fin 6, mle (l.height t) (fun i ↦ tableForm prog l α β ζ side t
          (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0))) (ζ.take (l.height t)) := by sorry

/-- Natural-multiplicity tuple balance is exactly typed state, memory, and bytecode balance. -/
theorem tuple_balance_iff {prog : Program} (q : Stack prog) :
    let encodeState := fun r : Regs K ↦ busTuple StatePull.toRaw [r.pc, r.fp]
    let encodeMem := fun m : MemMsg K ↦ busTuple MemPull.toRaw ([m.addr, m.count] ++ m.v.toList)
    let encodeCode := fun b : BytecodeMsg K ↦ busTuple BytecodePull.toRaw ([b.pc, b.count, b.opcode] ++ b.op.toList)
    ((q.execution.bus.state.pushes.map encodeState ++ q.execution.bus.memory.pushes.map encodeMem ++
      q.execution.bus.bytecode.pushes.map encodeCode).Perm
      (q.execution.bus.state.pulls.map encodeState ++ q.execution.bus.memory.pulls.map encodeMem ++
        q.execution.bus.bytecode.pulls.map encodeCode)) ↔ q.execution.bus.Balanced := by sorry

/-- Prover messages cannot create knowledge under the named identity maps. -/
theorem prover_preserving (prog : Program) (l : Layout) (q₀ : Stack prog) :
    (extractor prog l q₀).IsProverPreserving (protocol prog l).roles := by sorry

/-- All authored prefixes satisfy the fingerprint, combiner, normalized-round, and interpolation bounds. -/
theorem locally_bounded (prog : Program) (l : Layout) (q₀ : Stack prog) :
    (extractor prog l q₀).IsLocallyBounded (protocol prog l).roles (challenges prog l) := by sorry

/-- Bus knowledge certificate, retaining the fixed logical committed stack. -/
def certificate (prog : Program) (l : Layout) (q₀ : Stack prog) :
    KnowledgeCertificate (protocol prog l).tree (protocol prog l).roles
      (Retained.state q₀ (Input l)) where
  extractor := extractor prog l q₀
  challenges := challenges prog l
  prover_preserving := by sorry
  local_bound := by sorry

/-- Fingerprint plus all GKR local errors, with riders charged on the same GKR coordinates. -/
def error (prog : Program) (l : Layout) : ENNReal :=
  overE (4 * 2 ^ l.busDepth prog +
    GrandProduct.errorNumerator (GrandProduct.layers (l.busDepth prog)) 0)

/-- Bus extraction failure against every adaptive prover, with private coins fixed. -/
theorem knowledgeSoundness (prog : Program) (l : Layout) (q₀ : Stack prog)
    (prover : Retained.Strategy (protocol prog l).tree (protocol prog l).roles) :
    Pr{let path ← Retained.play (protocol prog l).roles (challenges prog l) prover}[
      Retained.Failure (extractor prog l q₀) path] ≤ error prog l := by sorry

/-- Unequal natural-multiplicity bus multisets cannot yield a true leaf-decomposition endpoint except with the fingerprint and GKR errors. The table phase and PCS discharge that endpoint. -/
theorem unbalanced_acceptance_le (prog : Program) (l : Layout) (q₀ : Stack prog)
    (hne : ¬ q₀.execution.bus.Balanced)
    (prover : Retained.Strategy (protocol prog l).tree (protocol prog l).roles) :
    Pr{let path ← Retained.play (protocol prog l).roles (challenges prog l) prover}[
      ∃ w : ((extractor prog l q₀).terminalState path).Witness,
        ((extractor prog l q₀).terminalState path).holds w] ≤ error prog l := by sorry

end
end LeanVmSecurity.Protocol.Bus

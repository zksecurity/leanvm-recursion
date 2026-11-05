/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.TableSumcheck.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Bus

/-! Back-loaded cubic sumcheck for the six current tables. Xi batches all AIR residuals and the three bus debts, at the bus point without sampling a new zerocheck point. Columns are logical: Keccak outputs go to Keccak GKR, input/middle lanes to packed committed-state claims. -/

@[expose] public section

namespace LeanVmSecurity.Protocol.TableSumcheck

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- One evaluation per logical column of every table, in specification column order. -/
abbrev Values := (t : Fin 6) → Fin (opcodeWidth (tableOpcode t)) → E

/-- Three transmitted coefficients: constant, quadratic, and cubic. -/
abbrev Message := Sumcheck.CompressedMessage E 2

/-- Degree-three operations; the running sum determines the omitted linear coefficient. -/
def messageOps : Sumcheck.MessageOps E Message := Sumcheck.compressedOps 2

/-- Boolean domain of the table sumcheck. -/
def booleanDomain : Fin 2 ↪ E := ⟨![0, 1], by sorry⟩

/-- The compressed cubic message model on that exact Boolean domain. -/
def messageModel : Sumcheck.MessageModel (Finset.univ.map booleanDomain) messageOps 3 where
  interpret := Sumcheck.compressed
  evaluate_eq := by sorry
  accept_iff := by sorry

/-- A table joins when the descending-variable sumcheck reaches its highest used variable. -/
def joinRound (l : Layout) (t : Fin 6) : ℕ := l.maxHeight - l.height t

/-- Physical column values supplied for a table; outside its width the expression evaluator sees zero. -/
def valuesAt (vals : Values) (t : Fin 6) (c : ℕ) : E :=
  if h : c < opcodeWidth (tableOpcode t) then vals t ⟨c, h⟩ else 0

/-- Batched quadratic row formula for one table. -/
def rowValue (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (t : Fin 6) (v : ℕ → E) : E :=
  (∑ i : Fin (constraints t).length,
    ξ ^ (constraintOffset t + i.val) * MvPolynomial.eval v (constraints t)[i]) +
      ∑ s : Fin 3, ξ ^ (constraintCount + s.val) *
        Bus.tableForm prog l o.alpha o.beta o.point s t v

/-- Equality weights below a table's height, and the monomial in all unused high coordinates. -/
def tableWeight (l : Layout) (o : Bus.Output) (t : Fin 6) (z : List E) : E :=
  (∏ k : Fin (l.height t), eqFactor (o.point.getD k.val 0) (z.getD k.val 0)) *
    ∏ k : Fin (l.maxHeight - l.height t), z.getD (l.height t + k.val) 0

/-- The verifier's terminal formula, rebuilt entirely from one supplied value per column. -/
def formula (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E)
    (z : List E) (vals : Values) : E :=
  ∑ t : Fin 6, tableWeight l o t z * rowValue prog l o ξ t (valuesAt vals t)

/-- Full summand, in coordinate order before reversing for ArkLib's challenge order. -/
def summandValue {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (z : List E) : E :=
  ∑ t : Fin 6, tableWeight l o t z * rowValue prog l o ξ t
    (fun c ↦ column q l t c (z.take (l.height t)))

/-- Polynomial extension of a logical column, reversed so the first sumcheck variable is the highest physical coordinate. -/
def columnPolynomial {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (c : ℕ) : MvPolynomial (Fin l.maxHeight) E :=
  ∑ i : Fin (2 ^ l.height t),
    MvPolynomial.C (ofK (((q.rows t)[i.val]?.getD #[])[c]?.getD 0)) *
      ∏ k : Fin (l.height t),
        let X : MvPolynomial (Fin l.maxHeight) E :=
          .X ⟨l.maxHeight - 1 - k.val, by sorry⟩
        if i.val.testBit k.val then X else 1 - X

/-- The actual cubic summand polynomial, including the back-loading monomial in unused high variables. -/
def polynomial {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : MvPolynomial (Fin l.maxHeight) E :=
  ∑ t : Fin 6,
    ((∏ k : Fin (l.height t),
      let X : MvPolynomial (Fin l.maxHeight) E := .X ⟨l.maxHeight - 1 - k.val, by sorry⟩
      (1 - MvPolynomial.C (o.point.getD k.val 0)) * (1 - X) +
        MvPolynomial.C (o.point.getD k.val 0) * X) *
      ∏ k : Fin (l.maxHeight - l.height t),
        MvPolynomial.X ⟨k.val, by omega⟩) *
      ((∑ i : Fin (constraints t).length,
        MvPolynomial.C (ξ ^ (constraintOffset t + i.val)) *
          MvPolynomial.bind₁ (columnPolynomial l q t) (constraints t)[i]) +
        ∑ side : Fin 3, MvPolynomial.C (ξ ^ (constraintCount + side.val)) *
          -- The bus form is quadratic in row columns; coefficients are public at this prefix.
          MvPolynomial.bind₁ (columnPolynomial l q t)
            (Bus.tableFormPolynomial prog l o.alpha o.beta o.point side t))

/-- Individual degree is three: quadratic AIR/bus formulas times one equality factor. -/
theorem polynomial_degree {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : polynomial l o ξ q ∈ MvPolynomial.restrictDegree (Fin l.maxHeight) E 3 := by sorry

/-- ArkLib's bounded polynomial determined by the retained stack. -/
def summand {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) : Sumcheck.Spec.OracleStatement E l.maxHeight 3 () :=
  ⟨polynomial l o ξ q, by sorry⟩

/-- Reversing the challenges agrees with the physical low-variable-first summand. -/
theorem summand_eval {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q : Stack prog) (r : Fin l.maxHeight → E) :
    (summand l o ξ q).val.eval r = summandValue l o ξ q (List.ofFn r).reverse := by sorry

/-- The verifier-derived target contains only the three bus remainders. -/
def target (o : Bus.Output) (ξ : E) : E :=
  ∑ s : Fin 3, ξ ^ (constraintCount + s.val) * o.remainders s

/-- Witness binding fixes the summand before any sumcheck challenge. -/
theorem bindsSummand {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q₀ : Stack prog) :
    Sumcheck.Interaction.Knowledge.BindsSummand (fun q ↦ q = q₀)
      (summand l o ξ) (summand l o ξ q₀) := by sorry

/-- Initial statement for the existing ArkLib cubic certificate. -/
def initialStatement (l : Layout) (o : Bus.Output) (ξ : E) :
    Sumcheck.Spec.StatementRound E l.maxHeight ⟨0, by omega⟩ :=
  ⟨target o ξ, Fin.elim0⟩

/-- The actual ArkLib sumcheck knowledge certificate, with the logical stack retained and `BindsSummand` discharged. -/
def coreCertificate {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) (q₀ : Stack prog) :=
  Sumcheck.Interaction.Knowledge.certificate messageOps booleanDomain messageModel
    (fun q ↦ q = q₀) (summand l o ξ) (summand l o ξ q₀) (bindsSummand l o ξ q₀)
    l.maxHeight 0 (by omega) (initialStatement l o ξ) o.active

/-- Each column claim is evaluated at the final sumcheck point's low coordinates. -/
def finalClaims (l : Layout) (r : List E) (vals : Values) : List ColumnClaim :=
  (List.finRange 6).flatMap fun t ↦
    (List.finRange (opcodeWidth (tableOpcode t))).map fun c ↦
      ⟨.table t c.val, r.take (l.height t), vals t c⟩

/-- The table output extends the claim pool after reducing the bus endpoint's riders and debts. -/
structure Output where
  /-- Actual original bus endpoint. -/
  bus : Bus.Output
  /-- Batched-sumcheck column claims, including virtual Keccak outputs. -/
  columns : List ColumnClaim
  /-- Public checks, including the terminal formula check. -/
  active : Bool

/-- Exact table endpoint: all old boundary claims and all newly exported logical column claims. -/
def Terminal {prog : Program} (l : Layout) (o : Output) (q : Stack prog) : Prop :=
  o.active = true ∧ q.Fits l ∧ o.bus.point.length = l.busDepth prog ∧
    (∀ c ∈ o.bus.claims prog l, c.Holds q l) ∧ (∀ c ∈ o.columns, c.Holds q l)

/-- Truth of the reduced scalar sumcheck claim after a concrete challenge prefix. -/
def reduced {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (χ : List E) (current : E) (q : Stack prog) : Prop :=
  current = ∑ i : Fin (2 ^ (l.maxHeight - χ.length)),
    summandValue l o ξ q
      ((χ ++ List.ofFn (fun k : Fin (l.maxHeight - χ.length) ↦ bit i.val k.val)).reverse)

/-- Boundary claims and public shape retained through xi and all sumcheck rounds; riders are included in the xi batch. -/
def sideRelation {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) : Prop :=
  q.Fits l ∧ o.point.length = l.busDepth prog ∧ ∀ c ∈ o.claims prog l, c.Holds q l

/-- Knowledge state at a cubic round; the committed object is additionally fixed by `Retained.state`. -/
def roundRelation {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (χ : List E) (current : E) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ sideRelation l o q ∧ reduced l o ξ χ current q

/-- Final column-value message. -/
def terminalProtocol : Protocol := .public .sender Values fun _ ↦ .done

/-- Cubic rounds on the existing claim-aware oracle-message interface, followed by column values. -/
def roundsProtocol : ℕ → Protocol
  | 0 => terminalProtocol
  | n + 1 => .oracleWith Message (Sumcheck.Interaction.Knowledge.messageInterface messageOps)
      (.public .receiver (Option E) fun | none => .done | some _ => roundsProtocol n)

/-- Xi batching followed by a single maximum-height sumcheck; no zerocheck-point draw. -/
def protocol (l : Layout) : Protocol := .public .receiver E fun _ ↦ roundsProtocol l.maxHeight

/-- Complete table round annotations with identity stack maps. -/
def roundsLabels {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E) :
    (n : ℕ) → List E → E → Bool → Retained.Labels (Stack prog) (roundsProtocol n).tree
  | 0, χ, current, active =>
      ⟨roundRelation l o ξ χ current active, fun vals ↦
        Terminal l ⟨o, finalClaims l χ.reverse vals,
          active && decide (formula prog l o ξ χ.reverse vals = current)⟩⟩
  | n + 1, χ, current, active =>
      ⟨roundRelation l o ξ χ current active, fun message ↦
        ⟨roundRelation l o ξ χ current active, fun
          | none => fun _ ↦ False
          | some r => roundsLabels l o ξ n (χ ++ [r])
              (messageOps.evaluate current message r) (active && messageOps.accept current message)⟩⟩

/-- Input is precisely the bus leaf-decomposition endpoint. -/
def labels {prog : Program} (l : Layout) (o : Bus.Output) :
    Retained.Labels (Stack prog) (protocol l).tree :=
  ⟨Bus.Terminal l o, fun ξ ↦ roundsLabels l o ξ l.maxHeight [] (target o ξ) o.active⟩

/-- Named table extractor, retaining the committed stack rather than a scalar or an existential polynomial. -/
def extractor {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :=
  Retained.extractor q₀ (labels l o)

/-- Cubic round samplers are exactly those of the ArkLib certificate. -/
def roundsChallenges : (n : ℕ) → E → RoundExtractor.ChallengeSchedule
    (roundsProtocol n).tree (roundsProtocol n).roles
  | 0, _ => ⟨PUnit.unit, fun _ ↦ PUnit.unit⟩
  | n + 1, current => fun message ↦
      ⟨⟨Sumcheck.Interaction.Knowledge.nextChallenge messageOps current message, overE 3⟩, fun
        | none => PUnit.unit
        | some r => roundsChallenges n (messageOps.evaluate current message r)⟩

/-- Degree `B + 2` for the `B + 3` xi-batched claims, then degree-three rounds. -/
def challenges (l : Layout) (o : Bus.Output) :
    RoundExtractor.ChallengeSchedule (protocol l).tree (protocol l).roles :=
  ⟨⟨$ᵗ E, overE (constraintCount + 2)⟩, fun ξ ↦ roundsChallenges l.maxHeight (target o ξ)⟩

/-- Parse the table endpoint from its actual compressed messages and final column values. -/
def roundsOutput (prog : Program) (l : Layout) (o : Bus.Output) (ξ : E) :
    (n : ℕ) → List E → E → Bool → (roundsProtocol n).tree.ExecutionPath → Option Output
  | 0, χ, current, active, path => some
      ⟨o, finalClaims l χ.reverse path.1,
        active && decide (formula prog l o ξ χ.reverse path.1 = current)⟩
  | n + 1, χ, current, active, path => match path with
    | ⟨_, none, _⟩ => none
    | ⟨message, some r, rest⟩ => roundsOutput prog l o ξ n (χ ++ [r])
        (messageOps.evaluate current message r) (active && messageOps.accept current message) rest

/-- Complete parsed table claim, with public rejection represented by none. -/
def outputClaim (prog : Program) (l : Layout) (o : Bus.Output)
    (path : (protocol l).tree.ExecutionPath) : Option Output :=
  roundsOutput prog l o path.1 l.maxHeight [] (target o path.1) o.active path.2

/-- Table endpoint claim family. -/
def claimFamily : ClaimFamily Unit := ⟨fun _ ↦ Option Output⟩

/-- The actual table/claim-pool endpoint, bound to the fixed committed stack. -/
def terminalProblem (prog : Program) (l : Layout) (q₀ : Stack prog) : Problem claimFamily where
  Witness _ _ := Stack prog
  admissible _ _ := True
  rel _ claim q := q = q₀ ∧ match claim with | none => False | some o => Terminal l o q
  rel_admissible := by sorry

/-- Explicit identification of terminal stack knowledge with the table column-claim pool. -/
def terminalRelation (prog : Program) (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    TerminalRelation (extractor l o q₀) (terminalProblem prog l q₀) (fun _ ↦ ())
      (outputClaim prog l o) where
  witnessEquiv := Retained.terminalEquiv q₀ (labels l o)
  knowledge_iff := by sorry

/-- A false vector of AIR and bus debts survives xi batching only at a root of degree at most B+2. -/
theorem xi_local_le {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    Pr{let ξ ← ($ᵗ E)}[RoundExtractor.badChallenge (extractor l o q₀) ξ] ≤
      overE (constraintCount + 2) := by sorry

/-- Every compressed cubic round has fixed-prefix error 3/card E, with the same retained stack. -/
theorem round_local_le {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (ξ : E) (n : ℕ) (χ : List E) (current : E) (active : Bool) (message : Message)
    (hlen : χ.length + (n + 1) = l.maxHeight) :
    Pr{let r ← Sumcheck.Interaction.Knowledge.nextChallenge messageOps current message}[
      RoundExtractor.badChallenge
        ((Retained.extractor q₀ (roundsLabels l o ξ (n + 1) χ current active) message).2.2) r] ≤
        overE 3 := by sorry

/-- The initial cubic state agrees with ArkLib's closed-relation state, retaining the boundary side relation. -/
theorem core_state_iff {prog : Program} (l : Layout) (o : Bus.Output) (ξ : E)
    (q₀ q : Stack prog) :
    (Retained.state q₀ (roundRelation l o ξ [] (target o ξ) o.active)).holds q ↔
      sideRelation l o q ∧
        (Sumcheck.Interaction.Knowledge.claimState booleanDomain (fun w ↦ w = q₀)
          (summand l o ξ) ⟨0, by omega⟩ (initialStatement l o ξ) o.active).holds q := by sorry

/-- The final value message creates no knowledge under identity backward maps. -/
theorem prover_preserving {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    (extractor l o q₀).IsProverPreserving (protocol l).roles := by sorry

/-- All authored table prefixes satisfy the xi and compressed-cubic local bounds. -/
theorem locally_bounded {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    (extractor l o q₀).IsLocallyBounded (protocol l).roles (challenges l o) := by sorry

/-- Named six-table certificate with an equality-bound committed-stack witness. -/
def certificate {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog) :
    KnowledgeCertificate (protocol l).tree (protocol l).roles
      (Retained.state q₀ (Bus.Terminal l o)) where
  extractor := extractor l o q₀
  challenges := challenges l o
  prover_preserving := by sorry
  local_bound := by sorry

/-- Total table error: xi batching plus one degree-three error per maximum-height round. -/
def error (l : Layout) : ENNReal := overE (constraintCount + 2 + 3 * l.maxHeight)

/-- The local certificate bounds extraction failure against every adaptive prover with its private coins fixed. -/
theorem knowledgeSoundness {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (prover : Retained.Strategy (protocol l).tree (protocol l).roles) :
    Pr{let path ← Retained.play (protocol l).roles (challenges l o) prover}[
      Retained.Failure (extractor l o q₀) path] ≤ error l := by sorry

/-- Execute the two public-coin phases in order, using the actual bus output to seed the table phase. -/
def combinedPlay (prog : Program) (l : Layout)
    (busProver : Retained.Strategy (Bus.protocol prog l).tree (Bus.protocol prog l).roles)
    (tableProver : Bus.Output → Retained.Strategy (protocol l).tree (protocol l).roles) :
    ProbComp (Option ((Bus.protocol prog l).tree.ExecutionPath × (protocol l).tree.ExecutionPath)) := do
  let busPath ← Retained.play (Bus.protocol prog l).roles (Bus.challenges prog l) busProver
  match Bus.outputClaim prog l busPath with
  | none => return none
  | some o =>
      let tablePath ← Retained.play (protocol l).roles (challenges l o) (tableProver o)
      return some (busPath, tablePath)

/-- Both phases accepted and their final claim pool is true of the fixed committed stack. -/
def CombinedAccepted (prog : Program) (l : Layout) (q₀ : Stack prog)
    (paths : Option ((Bus.protocol prog l).tree.ExecutionPath × (protocol l).tree.ExecutionPath)) : Prop :=
  match paths with
  | none => False
  | some (busPath, tablePath) => ∃ o final,
      Bus.outputClaim prog l busPath = some o ∧ outputClaim prog l o tablePath = some final ∧
        Terminal l final q₀

/-- Current §8 bus soundness: unequal executed-row multisets pass only with the fingerprint, GKR, and table errors. The final PCS/Keccak claim pool is represented by its true terminal relation. -/
theorem unbalanced_combined_acceptance_le (prog : Program) (l : Layout) (q₀ : Stack prog)
    (hne : ¬ q₀.execution.bus.Balanced)
    (busProver : Retained.Strategy (Bus.protocol prog l).tree (Bus.protocol prog l).roles)
    (tableProver : Bus.Output → Retained.Strategy (protocol l).tree (protocol l).roles) :
    Pr{let paths ← combinedPlay prog l busProver tableProver}[
      CombinedAccepted prog l q₀ paths] ≤ Bus.error prog l + error l := by sorry

/-- Bus and table input knowledge supply all arithmetization hypotheses except the separately certified Keccak and public-input relations. -/
theorem inputs_to_satisfiedBy {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ q : Stack prog) (o : Bus.Output)
    (hbus : (Retained.state q₀ (Bus.Input l)).holds q)
    (htable : (Retained.state q₀ (Bus.Terminal l o)).holds q)
    (hk : q.execution.KeccakRowsValid) (hb : q.execution.PublicBoundary input) :
    SatisfiedBy prog input q.execution := by sorry

/-- The same extracted stack recovers a valid execution through the existing constraints-to-execution theorem. -/
theorem inputs_to_execution {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ q : Stack prog) (o : Bus.Output) (hwf : WellFormedBytecode prog)
    (hbus : (Retained.state q₀ (Bus.Input l)).holds q)
    (htable : (Retained.state q₀ (Bus.Terminal l o)).holds q)
    (hk : q.execution.KeccakRowsValid) (hb : q.execution.PublicBoundary input) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents q.execution trace := by sorry

/-- Accepted bus and table endpoints recover the same semantic witness unless an actual named-extractor bad challenge occurred. PCS/Keccak supply the terminal column witness and permutation relation. -/
theorem paths_to_execution_or_bad {prog : Program} {input : PublicInput} (l : Layout)
    (q₀ : Stack prog) (busPath : (Bus.protocol prog l).tree.ExecutionPath)
    (o : Bus.Output) (hout : Bus.outputClaim prog l busPath = some o)
    (tablePath : (protocol l).tree.ExecutionPath)
    (w : ((extractor l o q₀).terminalState tablePath).Witness)
    (known : ((extractor l o q₀).terminalState tablePath).holds w)
    (hwf : WellFormedBytecode prog) (hk : q₀.execution.KeccakRowsValid)
    (hb : q₀.execution.PublicBoundary input) :
    (∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents q₀.execution trace) ∨
      Retained.Failure (Bus.extractor prog l q₀) busPath ∨
      Retained.Failure (extractor l o q₀) tablePath := by sorry

end
end LeanVmSecurity.Protocol.TableSumcheck

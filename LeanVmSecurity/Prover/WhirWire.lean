/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.WhirBoundary
public import CompStark.Pcs.HonestWhir

/-! Honest production WHIR messages with separate residual, OOD and query introductions. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

@[expose] public section
namespace LeanVmSecurity.Prover.Pcs
open LeanVmSecurity.Field Interaction Interaction.Oracle CompStark.Pcs

/-- The first quadratic of a block; an empty block has no transmitted first message. -/
def blockHead {vars : Nat} : (count : Nat) → Whir.Table E (count + vars) →
    Whir.Table E (count + vars) → Whir.Quadratic E
  | 0, _, _ => (0, fun _ => 0)
  | _ + 1, weight, table => honestRound weight table

/-- A level's first quadratic uses the level's interleaving split. -/
def levelHead : {n : Nat} → (schedule : Whir.Schedule K n) →
    Whir.Table E n → Whir.Table E n → Whir.Quadratic E
  | _, .last lanes _ _ _, weight, table => blockHead lanes weight table
  | _, .more lanes _ _ _, weight, table => blockHead lanes weight table

/-- Three separate introductions combine to the first quadratic of the full weight. -/
theorem blockHead_combine {vars : Nat} (count : Nat)
    (residual ood query table : Whir.Table E (count + vars)) (lambda : E) :
    Compiled.combineQuadratic (blockHead count residual table) (blockHead count ood table)
      (blockHead count query table) lambda =
      blockHead count (fun u => residual u + lambda * ood u + lambda ^ 2 * query u) table := by
  cases count with
  | zero => simp only [blockHead, Compiled.combineQuadratic, mul_zero, add_zero]
  | succ count => exact boundaryIntroduction_eq residual ood query table lambda

/-- Two separate terminal introductions combine to the first quadratic of the full weight. -/
theorem blockHead_combineLast {vars : Nat} (count : Nat)
    (residual query table : Whir.Table E (count + vars)) (lambda : E) :
    Compiled.combineLastQuadratic (blockHead count residual table)
      (blockHead count query table) lambda =
      blockHead count (fun u => residual u + lambda * query u) table := by
  cases count with
  | zero => simp only [blockHead, Compiled.combineLastQuadratic, mul_zero, add_zero]
  | succ count => exact lastIntroduction_eq residual query table lambda

/-- A level's three separate introductions combine in production order. -/
theorem levelHead_combine {n : Nat} (schedule : Whir.Schedule K n)
    (residual ood query table : Whir.Table E n) (lambda : E) :
    Compiled.combineQuadratic (levelHead schedule residual table) (levelHead schedule ood table)
      (levelHead schedule query table) lambda =
      levelHead schedule (fun u => residual u + lambda * ood u + lambda ^ 2 * query u) table := by
  cases schedule <;> exact blockHead_combine _ _ _ _ _ _

/-- Send a separate introduction first, then fold the full accumulated weight after each coin. -/
def separatedRounds (rest : Protocol) {vars : Nat} : (count : Nat) → Whir.Quadratic E →
    Whir.Table E (count + vars) → Whir.Table E (count + vars) → (Fin count → E) →
    (Whir.Table E vars → Whir.Table E vars → rest.tree.ExecutionPath) →
    (Whir.scalarRounds E count rest).tree.ExecutionPath
  | 0, _, weight, table, _, next =>
      next (Whir.castTable (Nat.zero_add vars) weight) (Whir.castTable (Nat.zero_add vars) table)
  | count + 1, first, weight, table, rs, next =>
      let weight' := Whir.foldMessageOne weight (rs 0)
      let table' := Whir.foldMessageOne table (rs 0)
      ⟨first, rs 0, separatedRounds rest count (blockHead count weight' table')
        weight' table' (Fin.tail rs) next⟩

/-- Ordinary introductions produce the complete honest scalar-round block. -/
theorem separatedRounds_honest (rest : Protocol) {vars : Nat} (count : Nat)
    (weight table : Whir.Table E (count + vars)) (rs : Fin count → E)
    (next : Whir.Table E vars → Whir.Table E vars → rest.tree.ExecutionPath) :
    separatedRounds rest count (blockHead count weight table) weight table rs next =
      honestRounds rest count weight table rs next := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change (⟨honestRound weight table, rs 0,
        separatedRounds rest count (blockHead count (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)))
            (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)) (Fin.tail rs) next⟩ :
          (Whir.scalarRounds E (count + 1) rest).tree.ExecutionPath) = _
      erw [ih]
      rfl

/-- Project a separated fold block and its retained lookahead to honest ideal messages. -/
theorem foldProjection_separated {source target : Protocol} {vars : Nat} (count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E)
    (projection : Whir.Quadratic E → Compiled.Projection source target)
    (first : Whir.Quadratic E) (weight table : Whir.Table E (count + vars))
    (rs : Fin count → E)
    (next : Whir.Table E vars → Whir.Table E vars →
      (Protocol.public .sender (Whir.Quadratic E) fun _ => source).tree.ExecutionPath)
    (head : combine first = blockHead count weight table) :
    (Compiled.foldProjection combine projection count).path
        (separatedRounds (.public .sender (Whir.Quadratic E) fun _ => source)
          count first weight table rs next) =
      honestRounds target count weight table rs (fun w f =>
        (projection (next w f).1).path (next w f).2) := by
  induction count generalizing combine first with
  | zero => rfl
  | succ count ih =>
      change combine first = honestRound weight table at head
      change (⟨combine first, rs 0,
        (Compiled.foldProjection id projection count).path
          (separatedRounds (.public .sender (Whir.Quadratic E) fun _ => source)
            count (blockHead count (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)))
            (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)) (Fin.tail rs) next)⟩ :
              (Whir.scalarRounds E (count + 1) target).tree.ExecutionPath) = _
      rw [head]
      exact congrArg (fun suffix =>
        (⟨honestRound weight table, rs 0, suffix⟩ :
          (Whir.scalarRounds E (count + 1) target).tree.ExecutionPath))
        (ih id (blockHead count _ _) (Whir.foldMessageOne weight (rs 0))
          (Whir.foldMessageOne table (rs 0)) (Fin.tail rs) rfl)

/-- Project a terminal separated introduction to the complete honest closing block. -/
theorem scalarProjection_separated {vars : Nat} (count : Nat)
    (combine : Whir.Quadratic E → Whir.Quadratic E) (first : Whir.Quadratic E)
    (weight table : Whir.Table E (count + vars)) (rs : Fin count → E)
    (head : combine first = blockHead count weight table) :
    (Compiled.scalarProjection combine count).path
        (separatedRounds .done count first weight table rs (fun _ _ => PUnit.unit)) =
      honestRounds .done count weight table rs (fun _ _ => PUnit.unit) := by
  induction count generalizing combine first with
  | zero => rfl
  | succ count ih =>
      change combine first = honestRound weight table at head
      change (⟨combine first, rs 0,
        (Compiled.scalarProjection id count).path
          (separatedRounds .done count (blockHead count (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)))
            (Whir.foldMessageOne weight (rs 0)) (Whir.foldMessageOne table (rs 0)) (Fin.tail rs)
            (fun _ _ => PUnit.unit))⟩ :
              (Whir.scalarRounds E (count + 1) .done).tree.ExecutionPath) = _
      rw [head]
      exact congrArg (fun suffix =>
        (⟨honestRound weight table, rs 0, suffix⟩ :
          (Whir.scalarRounds E (count + 1) .done).tree.ExecutionPath))
        (ih id (blockHead count _ _) (Whir.foldMessageOne weight (rs 0))
          (Whir.foldMessageOne table (rs 0)) (Fin.tail rs) rfl)

/-- The leading boundary claim takes coefficient one and shifts all query powers once. -/
theorem boundaryBatch_weight {n : Nat} (claim : Whir.Claim E n)
    (claims : List (Whir.Claim E n)) (lambda : E) :
    (Whir.batch (claim :: claims) lambda).weight =
      fun u => claim.weight u + lambda * (Whir.batch claims lambda).weight u := by
  funext u
  simp only [Whir.batch, List.zipIdx_cons', List.map_cons, List.map_map,
    Function.comp_def, Prod.map, pow_zero, one_mul, List.sum_cons]
  congr 1
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  simp only [id_eq, pow_succ]
  ring

/-- Honest encoding-query claims, in sampled order including repeated positions. -/
def encodingClaims {tail queries : Nat} (enc : Whir.Encoding K tail)
    (table : Whir.Table E tail) (xs : Fin queries → enc.Columns) : List (Whir.Claim E tail) :=
  List.ofFn fun q => ⟨fun u => ofK (enc.weight (xs q) u),
    enc.encode (algebraMap K E) table (xs q)⟩

/-- The full next-level batch gives residual, OOD and query weights disjoint power ranges. -/
theorem nextClaims_batch_weight {tail queries : Nat} (enc : Whir.Encoding K tail)
    (weight table : Whir.Table E tail) (z : Fin tail → E)
    (xs : Fin queries → enc.Columns) (lambda : E) :
    (Whir.batch (Whir.nextClaims enc (algebraMap K E) ⟨weight, dot weight table⟩ z
      (Whir.mle table z) xs (enc.encode (algebraMap K E) table)) lambda).weight =
    fun u => weight u + lambda * Whir.eqWeight z u +
      lambda ^ 2 * (Whir.batch (encodingClaims enc table xs) lambda).weight u := by
  change (Whir.batch (⟨weight, dot weight table⟩ ::
    ⟨Whir.eqWeight z, Whir.mle table z⟩ :: encodingClaims enc table xs) lambda).weight = _
  rw [boundaryBatch_weight, boundaryBatch_weight]
  funext u
  dsimp only
  ring

/-- The terminal batch gives the residual coefficient one and starts query powers at lambda. -/
theorem finalClaims_batch_weight {tail queries : Nat} (enc : Whir.Encoding K tail)
    (weight table : Whir.Table E tail) (xs : Fin queries → enc.Columns) (lambda : E) :
    (Whir.batch (finalClaims enc (algebraMap K E) weight table xs) lambda).weight =
    fun u => weight u + lambda * (Whir.batch (encodingClaims enc table xs) lambda).weight u :=
  boundaryBatch_weight _ _ _

/-- Construct the production message tree, retaining the full weight for every subsequent fold. -/
def honestWireAux : {n : Nat} → (schedule : Whir.Schedule K n) → Whir.Table E n →
    List (Whir.Claim E n) → (E → Whir.Table E n) → WhirCoins K E schedule →
    (Compiled.whirWireProtocol schedule).tree.ExecutionPath
  | _, .last lanes tail enc queries, table, claims, introduction, coins =>
      let batched := Whir.batch claims coins.1
      ⟨coins.1, separatedRounds
        (.public .sender (Whir.Quadratic E) fun _ =>
          Compiled.whirWireTransition (.last lanes tail enc queries))
        lanes (blockHead lanes (introduction coins.1) table) batched.weight table coins.2.1
        fun weight folded =>
          let closing := Whir.batch (finalClaims enc (algebraMap K E) weight folded coins.2.2.1)
            coins.2.2.2.1
          let query := Whir.batch (encodingClaims enc folded coins.2.2.1) coins.2.2.2.1
          ⟨blockHead (vars := 0) tail weight folded, folded, coins.2.2.1, coins.2.2.2.1,
            separatedRounds .done (vars := 0) tail (blockHead (vars := 0) tail query.weight folded)
              closing.weight folded coins.2.2.2.2 (fun _ _ => PUnit.unit)⟩⟩
  | _, .more lanes enc queries rest, table, claims, introduction, coins =>
      let batched := Whir.batch claims coins.1
      ⟨coins.1, separatedRounds
        (.public .sender (Whir.Quadratic E) fun _ =>
          Compiled.whirWireTransition (.more lanes enc queries rest))
        lanes (blockHead lanes (introduction coins.1) table) batched.weight table coins.2.1
        fun weight folded =>
          let answer := Whir.mle (F := E) folded coins.2.2.1
          let claims' := Whir.nextClaims enc (algebraMap K E) ⟨weight, dot weight folded⟩
            coins.2.2.1 answer coins.2.2.2.1 (enc.encode (algebraMap K E) folded)
          ⟨levelHead rest weight folded, encodeLevel (algebraMap K E) rest folded,
            coins.2.2.1, answer, levelHead rest (Whir.eqWeight coins.2.2.1) folded,
            coins.2.2.2.1, honestWireAux rest folded claims'
              (fun lambda => (Whir.batch (encodingClaims enc folded coins.2.2.2.1) lambda).weight)
              coins.2.2.2.2⟩⟩

/-- Every separated wire message projects to the honest ArkLib message at the same coins. -/
theorem honestWireAux_projects {n : Nat} (schedule : Whir.Schedule K n)
    (table : Whir.Table E n) (claims : List (Whir.Claim E n))
    (introduction : E → Whir.Table E n) (coins : WhirCoins K E schedule)
    (combine : E → Whir.Quadratic E → Whir.Quadratic E)
    (compatible : ∀ lambda, combine lambda (levelHead schedule (introduction lambda) table) =
      levelHead schedule (Whir.batch claims lambda).weight table) :
    (Compiled.whirProjection schedule combine).path
      (honestWireAux schedule table claims introduction coins) =
      honestWhir (algebraMap K E) schedule table claims coins := by
  induction schedule generalizing combine with
  | last lanes tail enc queries =>
      change E × (Fin lanes → E) × (Fin queries → enc.Columns) × E × (Fin tail → E) at coins
      unfold honestWireAux honestWhir
      change (⟨coins.1,
        (Compiled.foldProjection (combine coins.1)
          (Compiled.whirBoundaryProjection (.last lanes tail enc queries)) lanes).path
          (separatedRounds _ lanes _ _ _ _ _)⟩ :
            (Whir.opening E (.last lanes tail enc queries)).tree.ExecutionPath) = _
      erw [foldProjection_separated (head := compatible coins.1)]
      congr 2
      funext weight folded
      change (⟨folded, coins.2.2.1, coins.2.2.2.1,
        (Compiled.scalarProjection
          (fun query => Compiled.combineLastQuadratic (blockHead (vars := 0) tail weight folded)
            query coins.2.2.2.1) tail).path
          (separatedRounds .done tail _ _ _ _ _)⟩ :
            (Whir.transition E (.last lanes tail enc queries)).tree.ExecutionPath) = _
      have compatibleClosing :
          Compiled.combineLastQuadratic (blockHead (vars := 0) tail weight folded)
            (blockHead (vars := 0) tail
              (Whir.batch (encodingClaims enc folded coins.2.2.1) coins.2.2.2.1).weight folded)
            coins.2.2.2.1 =
          blockHead (vars := 0) tail
            (Whir.batch (finalClaims enc (algebraMap K E) weight folded coins.2.2.1)
              coins.2.2.2.1).weight folded := by
        rw [finalClaims_batch_weight]
        exact blockHead_combineLast tail _ _ _ _
      erw [scalarProjection_separated (vars := 0) (head := compatibleClosing)]
  | @more tail lanes enc queries rest ih =>
      change E × (Fin lanes → E) × (Fin tail → E) × (Fin queries → enc.Columns) ×
        WhirCoins K E rest at coins
      unfold honestWireAux honestWhir
      change (⟨coins.1,
        (Compiled.foldProjection (combine coins.1)
          (Compiled.whirBoundaryProjection (.more lanes enc queries rest)) lanes).path
          (separatedRounds _ lanes _ _ _ _ _)⟩ :
            (Whir.opening E (.more lanes enc queries rest)).tree.ExecutionPath) = _
      erw [foldProjection_separated (head := compatible coins.1)]
      congr 2
      funext weight folded
      change (⟨encodeLevel (algebraMap K E) rest folded, coins.2.2.1,
        Whir.mle (F := E) folded coins.2.2.1, coins.2.2.2.1,
        (Compiled.whirProjection rest
          (fun lambda query => Compiled.combineQuadratic (levelHead rest weight folded)
            (levelHead rest (Whir.eqWeight coins.2.2.1) folded) query lambda)).path
          (honestWireAux rest folded _ _ coins.2.2.2.2)⟩ :
            (Whir.transition E (.more lanes enc queries rest)).tree.ExecutionPath) = _
      have compatibleNext (lambda : E) :
          Compiled.combineQuadratic (levelHead rest weight folded)
            (levelHead rest (Whir.eqWeight coins.2.2.1) folded)
            (levelHead rest
              (Whir.batch (encodingClaims enc folded coins.2.2.2.1) lambda).weight folded)
            lambda =
          levelHead rest
            (Whir.batch (Whir.nextClaims enc (algebraMap K E) ⟨weight, dot weight folded⟩
              coins.2.2.1 (Whir.mle (F := E) folded coins.2.2.1) coins.2.2.2.1
              (enc.encode (algebraMap K E) folded)) lambda).weight folded := by
        rw [nextClaims_batch_weight]
        exact levelHead_combine rest _ _ _ _ _
      erw [ih (compatible := compatibleNext)]

/-- Construct honest separated production messages against explicit verifier coins. -/
def honestWire {n : Nat} (schedule : Whir.Schedule K n) (table : Whir.Table E n)
    (claims : List (Whir.Claim E n)) (coins : WhirCoins K E schedule) :
    (Compiled.whirWireProtocol schedule).tree.ExecutionPath :=
  honestWireAux schedule table claims (fun lambda => (Whir.batch claims lambda).weight) coins

/-- The honest production path refines the complete honest ArkLib opening, message for message. -/
theorem honestWire_projects {n : Nat} (schedule : Whir.Schedule K n) (table : Whir.Table E n)
    (claims : List (Whir.Claim E n)) (coins : WhirCoins K E schedule) :
    (Compiled.whirProjection schedule (fun _ => id)).path
      (honestWire schedule table claims coins) =
      honestWhir (algebraMap K E) schedule table claims coins := by
  apply honestWireAux_projects
  intro lambda
  rfl

/-- Separated production messages preserve completeness under the existing causal projection. -/
theorem honestWire_accepts {n : Nat} (schedule : Whir.Schedule K n) (table : Whir.Table E n)
    (claims : List (Whir.Claim E n)) (coins : WhirCoins K E schedule)
    (holds : ∀ claim ∈ claims, claim.Holds table) :
    Whir.accepts (algebraMap K E) schedule (encodeLevel (algebraMap K E) schedule table) claims
      ((Compiled.whirProjection schedule (fun _ => id)).path
        (honestWire schedule table claims coins)) = true := by
  rw [honestWire_projects]
  exact honestWhir_accepts _ _ _ _ _ holds

end LeanVmSecurity.Prover.Pcs

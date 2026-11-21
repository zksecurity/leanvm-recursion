/-
  Recursion.NodeExtractor.Table

  The verifier's table sumcheck on the claim list, state-passing, the tables as data, equal to the
  run of its program.
-/

module

public import Recursion.NodeExtractor.Gkr
public import LeanVM.Protocol.Verifier.Claims

/-!
# The table sumcheck, state-passing

The verifier's tables (`tables`) hold their constraints as functions; only the `JUMP` table has
any. Here a table is its opcode, width and number of constraints (`tablesD`, `tablesD_eq`), its
constraints a function of its opcode (`constraintsOf`, `constraints_tables`), and the tables' first
global columns a list (`globalColumnBasesD`).

* `tableTermsS`: every table's evaluations read, its weighted terms summed, its column claims
  collected (`tableTermsClaims`, `vrun_tableTermsClaims`);
* `tableSumcheckS`: the table sumcheck at the bus point (`tableSumcheckClaims`,
  `vrun_tableSumcheckClaims`);
* `tablePhaseS`: the table phase, the bus's and the tables' column claims (`tablePhaseClaims`,
  `vrun_tablePhaseClaims`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Claims
open VerifierProgram

@[expose] public section

/-! ## The tables as data -/

/-- **The tables' opcodes, widths and numbers of constraints.** -/
def tablesD : List (ℕ × ℕ × ℕ) :=
  [(0, 15, 0), (1, 15, 0), (2, 8, 0), (3, 15, 0), (4, 14, 2), (5, 92, 0)]

theorem tablesD_eq : tablesD = tables.map fun t ↦ (t.opcode, t.width, t.nConstraints) := by
  decide

/-- **The `JUMP` table's constraints** at a row's evaluations (`jumpConstraints`). -/
def jumpConstraintsD (columns : List E) : List E :=
  let condition := columns.getD 5 0
  let inverse := columns.getD 12 0
  let flag := columns.getD 13 0
  let product := condition * inverse
  let flag1 := flag + 1
  [flag + product, condition * flag1]

theorem jumpConstraintsD_eq : jumpConstraintsD = jumpConstraints := by
  funext columns
  have e1 : columnIndexByName jumpColumns "v_cond" = 5 := by decide
  have e2 : columnIndexByName jumpColumns "w" = 12 := by decide
  have e3 : columnIndexByName jumpColumns "b" = 13 := by decide
  simp only [jumpConstraintsD, jumpConstraints, e1, e2, e3]

/-- **A table's constraints** from its opcode. -/
def constraintsOf (opcode : ℕ) (evaluations : List E) : List E :=
  if opcode = 4 then jumpConstraintsD evaluations else []

theorem constraints_tables : ∀ t ∈ tables, t.constraints = constraintsOf t.opcode := by
  intro t ht
  simp only [tables, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> funext e <;>
    simp [constraintsOf, jumpConstraintsD_eq, opXor, opMul, opSet, opDeref, opJump, opKeccak]

/-- **The tables' first global columns.** -/
def globalColumnBasesD : List ℕ := [6, 21, 36, 44, 59, 73]

theorem globalColumnBasesD_eq : globalColumnBasesD = globalColumnBases := by decide

/-! ## The table terms and the table sumcheck -/

/-- **The tables' terms** (`tableTermsClaims`), each table as its data: its evaluations read, its
constraints and forms summed with the powers, its column claims at the table's point. -/
def tableTermsS (constraintPowers formPowers point : List E) :
    List ((ℕ × ℕ × ℕ) × ℕ × List Form × E) → ℕ → E → List ColumnClaim → VerifierProgramState →
      Option ((E × List ColumnClaim) × VerifierProgramState)
  | [], _, final, claims, s => some ((final, claims), s)
  | ((opcode, width, nC), height, forms, weight) :: rest, cursor, final, claims, s =>
    match readNS width s with
    | none => none
    | some (evaluations, s1) =>
      let summand := dot ((constraintPowers.drop cursor).take nC) (constraintsOf opcode evaluations)
      let formSum := dot formPowers (forms.map (·.evaluate (evaluations.getD · 0)))
      let total := summand + formSum
      let term := weight * total
      let final' := final + term
      let claims' := claims ++ evaluations.zipIdx.map fun (value, column) ↦
        (⟨globalColumnBasesD.getD opcode 0 + column, point.take height, value⟩ : ColumnClaim)
      tableTermsS constraintPowers formPowers point rest (cursor + nC) final' claims' s1

/-- **The table sumcheck** (`tableSumcheckClaims`) at the tables' log-heights, the bus's forms, the
powers and the bus point, from the target: the tables' column claims. -/
def tableSumcheckS (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) (s : VerifierProgramState) :
    Option (List ColumnClaim × VerifierProgramState) :=
  match sumcheckS target 4 (List.replicate (heights.foldl max 0) none) s with
  | none => none
  | some ((challenges, claim), s1) =>
    let point := challenges.reverse
    let weights := tableWeights heights equalityPoint point
    match tableTermsS constraintPowers formPowers point
        (tablesD.zip (heights.zip (busForms.zip weights))) 0 0 [] s1 with
    | none => none
    | some ((final, claims), s2) => if final = claim then some (claims, s2) else none

/-- **The table phase** (`tablePhaseClaims`) at the tables' log-heights and the bus's result: the
challenge, its powers, the target, the table sumcheck; the bus's and the tables' column claims. -/
def tablePhaseS (heights : List ℕ) (bus : BusResult) (s : VerifierProgramState) :
    Option (List ColumnClaim × VerifierProgramState) :=
  match sampleS s with
  | (xi, s1) =>
    let xiPowers := powers xi (2 + 3)
    let constraintPowers := xiPowers.take 2
    let formPowers := xiPowers.drop 2
    let target := dot formPowers bus.totals
    (tableSumcheckS heights bus.forms constraintPowers formPowers bus.point target s1).map
      fun r ↦ (bus.claims ++ r.1, r.2)

/-! ## The equalities -/

section Eq

variable (H : Bytes → Option Digest)

theorem vrun_tableTermsClaims (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E) (claims : List ColumnClaim)
      (s : VerifierProgramState), (∀ r ∈ rows, r.1.constraints = constraintsOf r.1.opcode) →
      vrun H keccakPermAnswers (tableTermsClaims constraintPowers formPowers point rows cursor final claims) s =
        tableTermsS constraintPowers formPowers point
          (rows.map fun r ↦ ((r.1.opcode, r.1.width, r.1.nConstraints), r.2)) cursor final claims s
  | [], _, _, _, _, _ => rfl
  | (table, height, forms, weight) :: rest, cursor, final, claims, s, hc => by
    simp only [tableTermsClaims, tableTermsS, List.map_cons, vrun_bind', vrun_readScalars]
    rcases readNS table.width s with _ | ⟨evaluations, s1⟩
    · rfl
    · simp only [Option.bind_some]
      rw [vrun_tableTermsClaims constraintPowers formPowers point rest _ _ _ s1
        (fun r hr ↦ hc r (List.mem_cons_of_mem _ hr)), hc _ List.mem_cons_self, ← globalColumnBasesD_eq]

theorem tableRows_eq (heights : List ℕ) (busForms : List (List Form)) (weights : List E) :
    (List.zip tables (List.zip heights (List.zip busForms weights))).map
        (fun r ↦ ((r.1.opcode, r.1.width, r.1.nConstraints), r.2)) =
      tablesD.zip (heights.zip (busForms.zip weights)) := by
  rw [tablesD_eq, List.zip_map_left]
  rfl

theorem vrun_tableSumcheckClaims (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) (s : VerifierProgramState) :
    vrun H keccakPermAnswers
        (tableSumcheckClaims heights busForms constraintPowers formPowers equalityPoint target) s =
      tableSumcheckS heights busForms constraintPowers formPowers equalityPoint target s := by
  simp only [tableSumcheckClaims, tableSumcheckS, vrun_bind', vrun_sumcheck]
  rcases sumcheckS target 4 (List.replicate (heights.foldl max 0) none) s with _ | ⟨⟨challenges, claim⟩, s1⟩
  · rfl
  · simp only [Option.bind_some]
    rw [vrun_tableTermsClaims H constraintPowers formPowers challenges.reverse _ 0 0 [] s1
      (fun r hr ↦ constraints_tables r.1 (List.of_mem_zip hr).1), tableRows_eq]
    rcases tableTermsS constraintPowers formPowers challenges.reverse
      (tablesD.zip (heights.zip (busForms.zip (tableWeights heights equalityPoint challenges.reverse)))) 0 0 []
      s1 with _ | ⟨⟨final, claims⟩, s2⟩
    · rfl
    · simp only [Option.bind_some, vrun_require]
      split <;> rfl

theorem nConstraints_sum : (tables.map Table.nConstraints).sum = 2 := by decide

theorem vrun_tablePhaseClaims (layout : Layout) (bus : BusResult) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (tablePhaseClaims layout bus) s = tablePhaseS layout.tableLogHeights bus s := by
  simp only [tablePhaseClaims, tablePhaseS, vrun_bind', vrun_sampleChallenge, Option.bind_some,
    nConstraints_sum, vrun_tableSumcheckClaims]
  cases tableSumcheckS layout.tableLogHeights bus.forms ((powers (sampleS s).1 (2 + 3)).take 2)
    ((powers (sampleS s).1 (2 + 3)).drop 2) bus.point (dot ((powers (sampleS s).1 (2 + 3)).drop 2) bus.totals)
    (sampleS s).2 <;> rfl

end Eq

end

end Recursion.NodeExtractor

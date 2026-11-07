/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeSchedule

/-! Typed protocol paths for the actual native boundary ladder. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field Interaction Interaction.Oracle CompStark.Pcs

/-- Verifier moves remaining after one native lane block and its residual lookahead. -/
@[reducible] def BoundaryCoins : {vars rate : Nat} → BoundarySchedule vars rate → Type
  | _, _, .last vars rate count _ _ =>
      (Fin count → Fin (2^(vars+rate))) × E × (Fin vars → E)
  | _, _, .more vars rate count _ _ _ rest =>
      (Fin (4+vars) → E) × (Fin count → Fin (2^(4+vars+rate))) × WhirCoins K E (rest.full 4)

/-- Prepend the actual batching challenge and lane-fold coins to a boundary's remaining moves. -/
def BoundaryCoins.prepend {vars rate : Nat} (schedule : BoundarySchedule vars rate) (lanes : Nat)
    (lambda : E) (folds : Fin lanes → E) (coins : BoundaryCoins schedule) :
    WhirCoins K E (schedule.full lanes) := by
  cases schedule <;> exact (lambda, folds, coins)

/-- The honest residual lookahead for the boundary's next block. -/
def BoundarySchedule.head {vars rate : Nat} (schedule : BoundarySchedule vars rate)
    (weight table : Whir.Table E vars) : Whir.Quadratic E :=
  match schedule with
  | .last vars _ _ _ _ => Pcs.blockHead (vars := 0) vars weight table
  | .more _ _ _ _ _ _ rest => Pcs.levelHead (rest.full 4) weight table

/-- A nonterminal native residual is the head of its four-variable successor block. -/
theorem BoundarySchedule.head_more (vars rate count : Nat) (lower : 2 ≤ vars)
    (nonterminal : 5 < 4+vars) (dimension : 4+vars+rate < 64)
    (rest : BoundarySchedule vars (rate+3)) (weight table : Whir.Table E (4+vars)) :
    (BoundarySchedule.more vars rate count lower nonterminal dimension rest).head weight table =
      Pcs.blockHead 4 weight table := by
  cases rest <;> rfl

/-- The complete honest transition after the retained native residual lookahead. -/
def boundaryPath : {vars rate : Nat} → (schedule : BoundarySchedule vars rate) → (lanes : Nat) →
    Whir.Table E vars → Whir.Table E vars → BoundaryCoins schedule →
    (Compiled.whirWireTransition (schedule.full lanes)).tree.ExecutionPath
  | _, _, .last vars rate _ _ hd, _, weight, table, coins =>
      let enc := LeanVmSecurity.Pcs.encoding vars rate hd.le
      let closing := Whir.batch (finalClaims enc (algebraMap K E) weight table coins.1) coins.2.1
      let query := Whir.batch (Pcs.encodingClaims enc table coins.1) coins.2.1
      ⟨table, coins.1, coins.2.1, Pcs.separatedRounds .done (vars := 0) vars
        (Pcs.blockHead (vars := 0) vars query.weight table) closing.weight table coins.2.2
        (fun _ _ => PUnit.unit)⟩
  | _, _, .more vars rate _ _ _ hd rest, _, weight, table, coins =>
      let enc := LeanVmSecurity.Pcs.encoding (4+vars) rate hd.le
      let answer := Whir.mle table coins.1
      let claims := Whir.nextClaims enc (algebraMap K E) ⟨weight, dot weight table⟩ coins.1
        answer coins.2.1 (enc.encode (algebraMap K E) table)
      ⟨encodeLevel (algebraMap K E) (rest.full 4) table, coins.1, answer,
        Pcs.levelHead (rest.full 4) (Whir.eqWeight coins.1) table, coins.2.1,
        Pcs.honestWireAux (rest.full 4) table claims
          (fun lambda => (Whir.batch (Pcs.encodingClaims enc table coins.2.1) lambda).weight)
          coins.2.2⟩

/-- Bind a full native lane block after its shared batching challenge. -/
def BoundarySchedule.assemble {vars rate : Nat} (schedule : BoundarySchedule vars rate) (lanes : Nat)
    (lambda : E) (rounds : (Whir.scalarRounds E lanes
      (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (schedule.full lanes))).tree.ExecutionPath) :
    (Compiled.whirWireProtocol (schedule.full lanes)).tree.ExecutionPath := by
  cases schedule <;> exact ⟨lambda, rounds⟩

/-- The typed native boundary is exactly the continuation of the existing honest wire strategy. -/
theorem honestWireAux_boundary {vars rate : Nat} (schedule : BoundarySchedule vars rate) (lanes : Nat)
    (table : Whir.Table E (lanes+vars)) (claims : List (Whir.Claim E (lanes+vars)))
    (introduction : E → Whir.Table E (lanes+vars)) (lambda : E) (folds : Fin lanes → E)
    (coins : BoundaryCoins schedule) :
    Pcs.honestWireAux (schedule.full lanes) table claims introduction
      (BoundaryCoins.prepend schedule lanes lambda folds coins) =
      schedule.assemble lanes lambda (Pcs.separatedRounds
        (.public .sender (Whir.Quadratic E) fun _ => Compiled.whirWireTransition (schedule.full lanes))
        lanes (Pcs.blockHead lanes (introduction lambda) table) (Whir.batch claims lambda).weight table folds
        (fun weight folded => ⟨schedule.head weight folded,
          boundaryPath schedule lanes weight folded coins⟩)) := by
  cases schedule <;> rfl

end LeanVmSecurity.Prover.PcsNative

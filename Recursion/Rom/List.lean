/-
  Recursion.Rom.List

  The event of a list of records that some record is accepted with every query answered by the
  final log while an event of the log holds of it.
-/

module

public import LeanVM.Protocol.Compile.Rom.Sound

/-!
# Records accepted on the log

`AcceptedWith σ P bad`: some record of a list is accepted by its seeded verifier with every query
answered by the final log, while the event `bad` of the log holds of it.
-/

namespace Recursion.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {X : Type}

/-- The record accepted with every query answered by the log, with the event of the log. -/
def AcceptedWith (σ : Seeds X) (P : VerifierProgram Bool) (bad : X × Proof → Log → Prop)
    (z : X × Proof) (ℓ : Log) : Prop :=
  verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true ∧ bad z ℓ

end
end Recursion.Rom

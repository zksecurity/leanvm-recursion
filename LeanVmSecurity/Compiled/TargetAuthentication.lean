/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.TargetExtraction
public import LeanVmSecurity.Compiled.WitnessAuthentication

/-! Concrete authentication for the target-only specialization of the theorem extractor. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration

/-- Materialize each authentication root before any function-valued operation is read. -/
@[noinline, nospecialize] def targetAuthenticationRoots
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (c : Coins) : Array Commit.Digest :=
  Array.ofFn fun slot : Fin (treeShapes params.schedule params.semanticRowWords).length =>
    (merkleAdversary params A slot c).1

/-- Read shared target-only authentication operations, with an empty operation beyond the commitment list. -/
@[macro_inline] def targetAuthenticationOperations
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) (c : Coins) :
    ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest :=
  let roots := targetAuthenticationRoots params A c
  fun slot => if bound : slot < roots.size then
    fun v => predict (targetAt predict [roots[slot]] 0 (fun _ => false) v)
  else fun _ => .inl []

/-- Target-only authentication retains every operation of the original same-coins reduction. -/
theorem targetAuthenticationOperations_eq
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) (c : Coins) :
    targetAuthenticationOperations params A predict c =
      authenticationOperations params A (targetMap predict) c := by
  funext slot
  simp only [targetAuthenticationOperations, targetAuthenticationRoots, authenticationOperations,
    Array.size_ofFn, Array.getElem_ofFn]
  split_ifs with bound
  · funext v
    exact targetOperation_eq predict _ 0 (fun _ => false)
      (Commit.mixedAdversary _ _ _ (merkleAdversary params A ⟨slot, bound⟩)) v c
  · rfl

/-- Every selected target-only prefix authenticates as the identical VCVio extraction. -/
theorem targetMessages_authenticate {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (predict : Commit.Digest → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest)
    (c : Coins) (rank : ℕ)
    (selected : (pre : Prefix PUnit (compiledCoin Commit.Digest (coin params))) × PrefixMessages (coin params) pre)
    (hs : selectedPrefix (coin params) (A c).2.1 (targetMessages params A predict c) rank = some selected) :
    (presentation params).authenticatePrefix selected.1 selected.2
      ((presentation params).prefixAuthentication selected.1
        (targetAuthenticationOperations params A predict c) 0) = true := by
  rw [targetAuthenticationOperations_eq]
  rw [targetMessages_eq] at hs
  exact messages_authenticate params A (targetMap predict) c rank selected hs

end LeanVmSecurity.Compiled

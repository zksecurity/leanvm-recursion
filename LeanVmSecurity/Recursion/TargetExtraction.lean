/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Application
public import LeanVmSecurity.Recursion.TargetTree

/-! Target extraction that reads each node's guest records once for both traversal and signature
readout. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open MixedMerkleTree.Knowledge
/-- Extract each node and read its guest records once for both traversal and application output. -/
def targetTreeReadWith (setup : Setup) (read : Witness setup → GuestData setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :
    Nat → NodeStatement setup × Proof setup →
      Generic.WitnessTree (NodeStatement setup) (Witness setup) ×
        (List RawSignature × List RawSignature)
  | 0, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    let data := read witness
    (.node witness [], (data.xmss, data.sphincs))
  | depth + 1, current =>
    let witness := targetFamily setup predict (fun _ : PUnit => current) PUnit.unit
    let data := read witness
    let jobs := (if witness.debt then [] else childPairs data).map fun child =>
      (child.1, Task.spawn fun _ => targetTreeReadWith setup read predict depth child)
    let children := jobs.map fun job => (job.1, job.2.get)
    let signatures := children.foldl (fun signatures next =>
      (signatures.1 ++ next.2.2.1, signatures.2 ++ next.2.2.2)) ([], [])
    (.node witness (children.map fun child => (child.1, child.2.1)),
      (data.xmss ++ signatures.1, data.sphincs ++ signatures.2))

/-- Read an extracted tree through the supplied guest interface. -/
def targetTreeRead (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) :=
  targetTreeReadWith setup (fun witness => guest.read witness.interpret) predict

/-- Sharing guest records preserves the exact witness tree and both ordered signature lists. -/
theorem targetTreeRead_eq (setup : Setup) (guest : GuestInterface setup)
    (predict : Commit.Digest → Op (List K) Commit.Digest) (depth : Nat)
    (current : NodeStatement setup × Proof setup) :
    targetTreeRead setup guest predict depth current =
      (targetTree setup guest predict depth current,
        Application.readSignatures setup guest depth (targetTree setup guest predict depth current)) := by
  unfold targetTreeRead
  induction depth generalizing current with
  | zero => simp only [targetTreeReadWith.eq_1, targetTree.eq_1, Application.readSignatures.eq_1, List.append_nil]
  | succ depth ih =>
    simp only [targetTreeReadWith.eq_2, targetTree.eq_2, argument, Application.readSignatures.eq_2,
      List.map_map, Function.comp_def, List.foldl_map]
    simp only [Task.spawn, ih]

end LeanVmSecurity.Recursion

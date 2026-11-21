/-
  Recursion.NodeExtractor.Extractor

  The node extractor of a salted guest, at a bound on the size of the proofs the deferring
  verifier accepts.
-/

module

public import Recursion.NodeExtractor.NodeProgram

/-!
# The node extractor

`AcceptedWithin G S`: every proof the deferring verifier with a second public digest accepts under
a seed's keyed hash, for any statement digest and claim on the bytecode, has size at most `S`.

`nodeExtractorOf G S`: the program `nodeProgramOf G.program`, its price `nodeBudget` at an index of
`D` levels and a proof's size, its accepted price the price at the size `S`, its accepted size
`S`. **`nodeExtractorOf_extracts`**: at a bound `S` on the accepted proofs' sizes, it extracts for
`G` (`NodeExtractor.Extracts`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier Recursion.Salted

@[expose] public section

attribute [local irreducible] nodeProgramOf nodeBudget

/-- **The proofs the deferring verifier accepts have size at most `S`**: under a seed's keyed hash,
for any statement digest and claim on the bytecode. -/
def AcceptedWithin (G : SaltedGuest) (S : ℕ) : Prop :=
  ∀ (seed d : Digest) (claim : BytecodeClaim) (π : Proof),
    Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
      G.bytecode seed d seed claim π) = true → (encodeValue π).size ≤ S

/-- **The node extractor of `G`** at the accepted size `S`. -/
def nodeExtractorOf (G : SaltedGuest) (S : ℕ) : NodeExtractor where
  program := nodeProgramOf G.program
  price D size := nodeBudget G.program D size
  price_mono := fun _ _ h ↦ nodeBudget_mono _ h.1 h.2
  acceptedPrice D := nodeBudget G.program D S
  acceptedPrice_mono := fun _ _ h ↦ nodeBudget_mono _ h le_rfl
  acceptedSize := S

theorem nodeExtractorOf_program (G : SaltedGuest) (S : ℕ) :
    (nodeExtractorOf G S).program = nodeProgramOf G.program := rfl

theorem nodeExtractorOf_price (G : SaltedGuest) (S D size : ℕ) :
    (nodeExtractorOf G S).price D size = nodeBudget G.program D size := rfl

theorem nodeExtractorOf_acceptedPrice (G : SaltedGuest) (S D : ℕ) :
    (nodeExtractorOf G S).acceptedPrice D = nodeBudget G.program D S := rfl

theorem nodeExtractorOf_acceptedSize (G : SaltedGuest) (S : ℕ) :
    (nodeExtractorOf G S).acceptedSize = S := rfl

theorem outputWithinBudget_mono {P : MachineProgram} {b b' : ℕ} {x v : MachineValue}
    (h : P.outputWithinBudget b x = some v) (hb : b ≤ b') : P.outputWithinBudget b' x = some v := by
  obtain ⟨c, hr, hc⟩ := runsBody_of_outputWithinBudget h
  exact outputWithinBudget_of_runsBody hr (hc.trans hb)

/-- **The node extractor extracts for `G`**, the proofs the deferring verifier accepts having size
at most `S`. -/
theorem nodeExtractorOf_extracts (G : SaltedGuest) (S : ℕ) (hS : AcceptedWithin G S) :
    (nodeExtractorOf G S).Extracts G := by
  intro seed d L D idx π hidx
  rw [nodeExtractorOf_program, nodeExtractorOf_price, nodeExtractorOf_acceptedPrice,
    nodeExtractorOf_acceptedSize]
  have ho := nodeProgram_output G seed d L D idx π hidx
  refine ⟨ho, fun claim hacc ↦ ?_⟩
  have hs := hS seed d claim π hacc
  exact ⟨outputWithinBudget_mono ho (nodeBudget_mono _ le_rfl hs), hs⟩

end

end Recursion.NodeExtractor

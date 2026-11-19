/-
  Recursion.Count.Doom.Returns

  The values the counted doom takes at the sizes, the bus phase and the public input are the ones
  the verifier's walk returns.
-/

module

public import Recursion.Count.Doom.Cert
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
public import LeanVM.Protocol.EndToEnd.Front.PubPhase

/-!
# The doom's values are the walk's

The counted doom (`Steps.leanVmDoom`) writes three values of the verifier's walk by their
definitions; the counted programs that compute them charge for them in the walk. Each is the
value the walk returns:

* `readAnnouncedSizesC_layout`: where the walk of the announced sizes returns `a` and the sizes
  read off its layout are `s` (`sizesOf`), the layout is `verifierLayout prog s`, the layout the
  doom takes at `s` (`Steps.leanVmB`, `Steps.realB`);
* `verifyBusBalanceC_retSplit`: the walk of the bus phase returns `w.result layout`, where `w` is
  what the bus phase's reads return (`busReads`: the fingerprint challenges, the grand product at
  the push side's depth and the boundary values, the programs `Steps.busThenB4` walks), the result
  the doom takes after them (`Steps.tablePhaseB`);
* `publicInputPhaseC_retSplit`: the walk of the public-input phase returns
  `pubClaims layout publicInput r` at its challenge `r`, the claims the doom takes there
  (`Steps.pubPhaseB`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa Recursion.Doom

@[expose] public section

/-- **The layout the doom takes is the one the walk returns**: where the walk of the announced
sizes returns `a` and the sizes read off its layout are `s`, the layout is
`verifierLayout prog s`. -/
theorem readAnnouncedSizesC_layout (prog : LeanIsaProgram) {l l₁ l₂ : List Ev}
    {a : Verifier.Layout × ℕ} {s : Sizes}
    (h : (Steps.retSplit (CV.readAnnouncedSizesC (bytecodeWords prog)) l).val = some (a, l₁, l₂))
    (hs : sizesOf a.1 = some s) : a.1 = verifierLayout prog s := by
  rw [retSplit_val, CV.erase_readAnnouncedSizesC] at h
  obtain ⟨-, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 h
  obtain ⟨s', -, -, hl, -⟩ := readSizes_ret_sizes prog ha
  rw [hl, sizesOf_verifierLayout, Option.some.injEq] at hs
  rw [hl, hs]

/-- **The bus phase's reads**: the fingerprint challenges, the grand product at the push side's
depth, and the count root's check and the boundary values. -/
def busReads (layout : Verifier.Layout) : VerifierProgram BusWit :=
  abProg.bind fun ab ↦ (verifyGkrGrandProducts
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth).bind
      (busTailK VerifierProgram.ret ab.1 ab.2)

theorem busTailK_ret {β : Type} (f : BusWit → β) (alphas : List E) (beta : E)
    (r : E × List E × List E) :
    busTailK (fun w ↦ VerifierProgram.ret (f w)) alphas beta r =
      (busTailK VerifierProgram.ret alphas beta r).bind fun w ↦ VerifierProgram.ret (f w) := by
  obtain ⟨countRoot, point, values⟩ := r
  simp only [busTailK, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **The result the doom takes after the bus phase is the one the walk returns**: walking the
bus phase along a history returns `w.result layout`, for `w` what its reads return. -/
theorem verifyBusBalanceC_retSplit (layout : Verifier.Layout) (l : List Ev) :
    (Steps.retSplit (CV.verifyBusBalanceC layout) l).val =
      ((busReads layout).retSplit l).map fun r ↦ (r.1.result layout, r.2) := by
  have e : verifyBusBalance computedBytecodeValue layout =
      (busReads layout).bind fun w ↦ VerifierProgram.ret (w.result layout) := by
    rw [← VerifierProgram.bind_ret (verifyBusBalance computedBytecodeValue layout),
      verifyBusBalance_bind_eq, busReads, VerifierProgram.bind_assoc]
    congr 1; funext ab
    rw [VerifierProgram.bind_assoc]
    congr 1; funext r
    exact busTailK_ret _ _ _ r
  rw [retSplit_val, CV.erase_verifyBusBalanceC, e]
  exact retSplit_bind_ret _ _ l

/-- **The claims the doom takes in the public-input phase are the ones the walk returns**:
walking the phase along a history returns `pubClaims layout publicInput r` at its challenge
`r`. -/
theorem publicInputPhaseC_retSplit (layout : Verifier.Layout) (publicInput : Digest)
    (l : List Ev) :
    (Steps.retSplit (CV.publicInputPhaseC layout publicInput) l).val =
      (VerifierProgram.sampleChallenge.retSplit l).map fun r ↦
        (pubClaims layout publicInput r.1, r.2) := by
  rw [retSplit_val, CV.erase_publicInputPhaseC, publicInputPhase_eq]
  exact retSplit_bind_ret _ _ l

end
end Recursion.Steps

/-
  Recursion.Extractor.Reduce

  Without an unlisted input or a collision, the extractor is the backward pass and the stack's run
  on the values of the listed history's WHIR opening.
-/

module

public import Recursion.Extractor.Replay
public import Recursion.Extractor.Shape

/-!
# The extractor on the listed history

Let the verifier accept with the hash's answers, and let there be no unlisted input
(`Unlisted`) and no collision among the listed inputs (`Collision`). Then the verifier accepts
with the answers the list explains, the replay through the list's index is the listed history
(`replayHistory_eq`), the listed history is a run that accepts
(`after_extractedHistory`), and the values of its WHIR opening exist (`openingRun_of_accepts`).
So (**`extractE_eq_backward`**) the extractor returns what the backward pass and the stack's run
return on those values and the listed history's words.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The extractor on the listed history**: without an unlisted input or a collision, the values
of the listed history's opening exist, and the extractor is the backward pass on them and the
listed history's words, then the run of the stack of level `0`'s lanes. -/
theorem extractE_eq_backward {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L : List Bytes} {π : Proof}
    (hacc : Accepted (seededLeanVm prog input) hash perm π) (hU : ¬ Unlisted (seededLeanVm prog input) hash perm L π)
    (hC : ¬ Collision prog hash L) :
    ∃ o, openingRun (seededLeanVm prog input) (listedHistory (seededLeanVm prog input) hash perm L π) = some o ∧
      o.mids.length + 1 = o.levels.length ∧
      Whir.ladder o.layout.stackLog o.rate = some o.levels ∧
      extractE (seededLeanVm prog input) hash (listIndex hash L) perm π =
        (o.levels.head?.bind fun level₀ ↦
          (backward o.layout.stackLog (commits (listedHistory (seededLeanVm prog input) hash perm L π)) 0 0
              o.levels (o.mids.map (·.1.2) ++ [o.last.1.2]) o.last.2.residual).bind fun g ↦
            Extraction.candidateExecutionIn (Extraction.powIndex o.layout.logMemory)
              (Extraction.powIndex prog.logSize) prog input o.layout
              (stackOfLanes o.layout.stackLog (o.layout.stackLog - level₀.fold) g)) := by
  have hl : Accepted (seededLeanVm prog input) (listedTable prog hash L) perm π := by
    by_contra h
    exact hU ⟨hacc, h⟩
  have hinj := answersInj_of_not_collision hC
  have hafter := (EndToEnd.Sound.after_extractedHistory _ _ hl).1
  obtain ⟨o, ho, hlen, hlad⟩ := openingRun_of_accepts prog input hafter
  have ho' : openingRun (seededLeanVm prog input) (listedHistory (seededLeanVm prog input) hash perm L π) = some o := ho
  refine ⟨o, ho', hlen, hlad, ?_⟩
  simp only [extractE, replayHistory_eq perm π hinj hl, Option.bind_eq_bind, Option.bind_some]
  rw [ho', Option.bind_some]

end
end Recursion

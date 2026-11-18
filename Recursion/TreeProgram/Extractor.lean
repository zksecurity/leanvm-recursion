/-
  Recursion.TreeProgram.Extractor

  leanVM's extractor on evaluations, its top recompiled at indices of its own.
-/

module

public import LeanVM.Cost.EvaluationsExtractor
public import LeanVM.Cost.DecoderSpec
import all LeanVM.Protocol.Extraction.Fast.Evaluations
import all LeanVM.Protocol.Extraction.Fast.Compiled
import all LeanVM.Protocol.Extraction.Extractor
import all Statement.LeanIsa

/-!
# The extractor on evaluations, its top at indices of its own

leanVM compiles its extractor on evaluations (`Cost/Extractor/Evaluations.lean`) and its guest
decoder (`Cost/Decoder/`) on two branches over the compiled extractor (`Cost/Extractor/Top.lean`,
indices up to `712`): both allocate the indices from `713` on, so no program holds both. The
extractor on evaluations' top is eight bodies at `713` to `720` (the evaluations' index, the
leaves, the stage, the top and three closures); here they are compiled again, each definition
restated under a name of its own, so that they take indices after the decoder's and call the
compiled extractor's bodies below `713` as leanVM's do. The first answers' lookup is a function of
its own (`lookupFirst`), so that its closure is not leanVM's at `714`.

* `extractorEvaluationsT_eq`: the restated top is `extractorEvaluations`.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Extraction LeanVM.Extraction.Fast

public section

attribute [local instance] lexOrd

/-- A lookup in the first answers. -/
@[expose] def lookupFirst (m : SortedMap Bytes Digest) (x : Bytes) : Option Digest := m.get? x

/-- `evaluationsIndex`, the lookup through `lookupFirst`. -/
@[expose] def evaluationsIndexT (P : List (Bytes × Digest)) : SortedMap (List UInt64 × ℕ) Hits :=
  preimageIndex (answerPairs (lookupFirst (firstAnswers P)) (P.map (·.1)))

/-- `leavesOfEvaluations`. -/
@[expose] def leavesOfEvaluationsT (P : List (Bytes × Digest)) (w h : ℕ) (root : Digest) :
    Array (List K) :=
  subtreeLeavesWith (preimageIn (evaluationsIndexT P)) w h root

/-- `stageE`. -/
@[expose] def stageET (prog : LeanIsaProgram) (input : PublicInput) (layout : LayoutLite) (R : ℕ)
    (P : List (Bytes × Digest)) (t : Digest × ℕ × ℕ) : Option (Execution prog) :=
  runFromLeaves prog input layout R (leavesOfEvaluationsT P t.2.2 t.2.1 t.1) t.2.1 t.2.2

/-- `afterRootStageE`. -/
@[expose] def afterRootStageET (prog : LeanIsaProgram) (input : PublicInput)
    (P : List (Bytes × Digest)) (r : (LayoutLite × ℕ) × VerifierProgramState) :
    Option (Execution prog) :=
  r.2.roots.head?.bind (stageET prog input r.1.1 r.1.2 P)

/-- `extractorEvaluations`. -/
@[expose] def extractorEvaluationsT (prog : LeanIsaProgram) (input : PublicInput)
    (P : List (Bytes × Digest)) (π : Proof) : Option (Execution prog) :=
  (afterRootLite (bytecodeWords prog) π).bind (afterRootStageET prog input P)

theorem evaluationsIndexT_eq (P : List (Bytes × Digest)) : evaluationsIndexT P = evaluationsIndex P :=
  rfl

/-- **The restated top is leanVM's extractor on evaluations.** -/
theorem extractorEvaluationsT_eq (prog : LeanIsaProgram) (input : PublicInput)
    (P : List (Bytes × Digest)) (π : Proof) :
    extractorEvaluationsT prog input P π = extractorEvaluations prog input P π :=
  rfl

cost_compile evaluationsIndexTC := evaluationsIndexT
cost_compile leavesOfEvaluationsTC := leavesOfEvaluationsT
cost_compile stageETC := stageET
cost_compile afterRootStageETC := afterRootStageET
cost_compile extractorEvaluationsTC := extractorEvaluationsT

end

end Recursion.TreeProgram

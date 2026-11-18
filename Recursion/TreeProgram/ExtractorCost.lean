/-
  Recursion.TreeProgram.ExtractorCost

  The prices of the extractor on evaluations, its top at the indices of `Extractor.lean`.
-/

module

public import Recursion.TreeProgram.Extractor
public import LeanVM.Cost.Bounds.Evaluations
import all Statement.LeanIsa
import all LeanVM.Protocol.Extraction.Extractor
import all LeanVM.Protocol.Extraction.Fast.Compiled
import all LeanVM.Protocol.Extraction.Fast.Evaluations
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The prices of the extractor on evaluations, its top recompiled

leanVM's bounds of its extractor on evaluations (`Cost/Bounds/Evaluations.lean`), their proofs at
the top's bodies of `Extractor.lean` (`evaluationsIndexTC`, …, `extractorEvaluationsTC`), which
call the compiled extractor's bodies as leanVM's do:

* **`extractorEvaluationsTC_within`**: with the entry's `14`, within
  `leanVmKnowledgeExtractorBudget` at the announced stack size and the evaluations' count,
  wherever `afterRoot` announces a shape; `extractorEvaluationsTC_cost`: at most `replayPrice` where
  the replay fails.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Extractor LeanVM.Cost.Library
open LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Extraction.Fast
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

public section

attribute [local instance] lexOrd

variable (P : LeanVM.Cost.MachineProgram)

/-- **The evaluations' index** (`evaluationsIndex Ev`, compiled as `evaluationsIndexTC`), `N`
evaluations of at most `L` bytes, `N + 2 ≤ 2^D`: per evaluation an amortized first-answer
insertion (`firstAnswers_cost`), a lookup in the first answers (`D` binary searches of `D + 2`
probes of `40 + 26·L + 9·W`) and an amortized preimage-index insertion (`preimageIndex_cost`). -/
theorem evaluationsIndexT_cost (hP : Includes P evaluationsIndexTC.costDeps) (D L W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hL : L < 2 ^ 61)
    (Ev : List (Bytes × LeanVM.Protocol.Digest)) (hN : Ev.length + 2 ≤ 2 ^ D)
    (hmem : ∀ e ∈ Ev, e.1.length ≤ L) :
    machineCost P evaluationsIndexTC.costIdx [encodeValue Ev] ≤
      (Ev.length + 1) * ((firstAnswersStepPrice L D W + 11) + (preimageStepPrice L D W + 11) +
        D * (20 + (40 + 26 * L + 9 * W) * (D + 2)) + 67) + 44 := by
  rw [evaluationsIndexTC.costEq P hP]
  have hFA := firstAnswers_cost P (by includes) L D W hW Ev (by omega) hmem
  have hmap := map_cost P (by includes) _ (.closure transcriptIndexC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (transcriptIndexC.lam1.costSpec P (by includes) a)) 2 Ev
    (fun a _ ↦ by rw [appCost_fn, List.nil_append, transcriptIndexC.lam1.costEq P (by includes),
      List.length_nil])
  have hinv : BytesInv L D (firstAnswers Ev) 1 := bytesInv_firstAnswers P (by includes) L D W hW 1 Ev
    SortedMap.empty hmem
    ⟨smGood_empty, fun _ h ↦ by simp [SortedMap.empty] at h, by simp [smWeightSum_empty]; omega⟩
  obtain ⟨hg, -, hw⟩ := hinv
  obtain ⟨hlv, hsz⟩ := smGood_levels_le hg (by omega : smWeightSum (firstAnswers Ev) < 2 ^ D)
  set G := D * (20 + (40 + 26 * L + 9 * W) * (D + 2)) with hG
  have hget : ∀ x : List UInt8, x.length ≤ L →
      machineCost P getBytesC.costIdx [encodeValue (firstAnswers Ev), encodeValue x] ≤ G + 9 := by
    intro x hx
    have := getBytes_cost P (by includes) (firstAnswers Ev) (2 ^ D) W hW
      (fun l hl ↦ (hsz l hl).1.trans (hsz l hl).2) x
    rw [Nat.log2_two_pow] at this
    have h1 : (firstAnswers Ev).levels.length * (20 + (40 + 26 * x.length + 9 * W) * (D + 2)) ≤ G :=
      Nat.mul_le_mul hlv (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    omega
  have hAP : machineCost P answerPairsC.costIdx
      [.closure evaluationsIndexTC.lam0.costIdx [encodeValue (firstAnswers Ev)], encodeValue (Ev.map (·.1))] ≤
      (G + 52) * (Ev.length + 1) + 8 := by
    rw [answerPairsC.costEq P (by includes) (lookupFirst (firstAnswers Ev)) _
      (fun a ↦ RunsApp.of_spec (evaluationsIndexTC.lam0.costSpec P (by includes) _ a))]
    have := filterMap_cost P (by includes) _
      (.closure answerPairsC.lam0.costIdx [.closure evaluationsIndexTC.lam0.costIdx [encodeValue (firstAnswers Ev)]])
      (fun a ↦ RunsApp.of_spec (answerPairsC.lam0.costSpec P (by includes) (lookupFirst (firstAnswers Ev)) _
        (fun a ↦ RunsApp.of_spec (evaluationsIndexTC.lam0.costSpec P (by includes) _ a)) a))
      (G + 36) (Ev.map (·.1)) (fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [answerPairsC.lam0.costEq P (by includes) (lookupFirst (firstAnswers Ev)) _
          (fun a ↦ RunsApp.of_spec (evaluationsIndexTC.lam0.costSpec P (by includes) _ a)),
          appCost_fn, List.cons_append, List.nil_append,
          evaluationsIndexTC.lam0.costEq P (by includes)]
        simp only [List.length_cons, List.length_nil]
        have := hget e.1 (hmem e he)
        generalize (lookupFirst (firstAnswers Ev)) e.1 = o
        cases o with
        | none =>
          rw [Auto.Option.map.c194.costEq_none P (by includes) _
            (.closure answerPairsC.lam0.lam0.costIdx [encodeValue e.1])
            (fun a ↦ RunsApp.of_spec (answerPairsC.lam0.lam0.costSpec P (by includes) e.1 a))]
          omega
        | some d =>
          rw [Auto.Option.map.c194.costEq_some P (by includes) _
            (.closure answerPairsC.lam0.lam0.costIdx [encodeValue e.1])
            (fun a ↦ RunsApp.of_spec (answerPairsC.lam0.lam0.costSpec P (by includes) e.1 a)),
            appCost_fn, List.cons_append, List.nil_append, answerPairsC.lam0.lam0.costEq P (by includes)]
          simp only [List.length_cons, List.length_nil]
          omega)
    rw [List.length_map] at this
    have : (G + 36 + 16) * Ev.length ≤ (G + 52) * (Ev.length + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hPI := preimageIndex_cost P (by includes) D L W hW (by omega)
    (answerPairs (lookupFirst (firstAnswers Ev)) (Ev.map (·.1)))
    (by have := answerPairs_length_le (lookupFirst (firstAnswers Ev)) (Ev.map (·.1))
        simp only [List.length_map] at this; omega)
    (fun p hp ↦ by
      obtain ⟨e, he, h⟩ := List.mem_map.1 (mem_answerPairs_fst hp)
      rw [← h]; exact hmem e he)
  have hPl : (answerPairs (lookupFirst (firstAnswers Ev)) (Ev.map (·.1))).length ≤ Ev.length + 1 := by
    have := answerPairs_length_le (lookupFirst (firstAnswers Ev)) (Ev.map (·.1))
    simp only [List.length_map] at this; omega
  have e1 : (Ev.length + 1) * ((firstAnswersStepPrice L D W + 11) + (preimageStepPrice L D W + 11) + G + 67) =
      (Ev.length + 1) * (firstAnswersStepPrice L D W + 11) + (Ev.length + 1) * (preimageStepPrice L D W + 11) +
        (Ev.length + 1) * G + 67 * (Ev.length + 1) := by
    ring
  have e2 : (G + 52) * (Ev.length + 1) = (Ev.length + 1) * G + 52 * (Ev.length + 1) := by ring
  have f1 : Ev.length * (firstAnswersStepPrice L D W + 11) ≤
      (Ev.length + 1) * (firstAnswersStepPrice L D W + 11) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have f2 : (answerPairs (lookupFirst (firstAnswers Ev)) (Ev.map (·.1))).length * (preimageStepPrice L D W + 11) ≤
      (Ev.length + 1) * (preimageStepPrice L D W + 11) := Nat.mul_le_mul_right _ hPl
  omega

/-! ## The committed leaves and the stages -/

/-- **A preimage lookup** in the evaluations' index (`leavesOfC.lam0`, `preimageIn.c705`): a
binary search per level, at most `D·(20 + (162 + 9·W)·(D + 2)) + 42`. -/
theorem preimageLookupT_cost (hP : Includes P leavesOfC.lam0.costDeps)
    (Ev : List (Bytes × LeanVM.Protocol.Digest)) (hEv : ∀ e ∈ Ev, e.1.length < 2 ^ 64) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : Ev.length + 2 ≤ 2 ^ D)
    (d : LeanVM.Protocol.Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    appCost P (.closure leavesOfC.lam0.costIdx [encodeValue (evaluationsIndex Ev)])
        [encodeValue d, encodeValue len] ≤
      D * (20 + (162 + 9 * W) * (D + 2)) + 42 := by
  simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [leavesOfC.lam0.costEq P hP,
    Auto.LeanVM.Extraction.Fast.preimageIn.c705.costEq P (by includes)]
  obtain ⟨hg, hw⟩ := evaluationsIndex_bounds Ev
  obtain ⟨hlev, hsz⟩ := smGood_levels_le hg (D := D)
    (lt_of_le_of_lt hw (by omega))
  have hget := getPre_cost P (by includes) (evaluationsIndex Ev) (2 ^ D) W hW
    (fun l hl ↦ (hsz l hl).1.trans (hsz l hl).2) (evaluationsIndex_keys Ev hEv)
    (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hget
  have hlv : (evaluationsIndex Ev).levels.length * (20 + (162 + 9 * W) * (D + 2)) ≤
      D * (20 + (162 + 9 * W) * (D + 2)) := Nat.mul_le_mul_right _ hlev
  simp only [Vector.size_toArray]
  generalize (evaluationsIndex Ev).get? (d.toList, len) = o1
  generalize (evaluationsIndex Ev).getD (d.toList, len) Hits.none = o2
  cases o1 <;> cases o2 <;> dsimp only <;> omega

/-- **The committed leaves** from the evaluations (`leavesOfEvaluationsTC`, width `64`), evaluations
of at most `512` bytes: the index, then the subtree. -/
theorem leavesOfEvaluationsTC_cost (hP : Includes P leavesOfEvaluationsTC.costDeps)
    (Ev : List (Bytes × LeanVM.Protocol.Digest)) (hEv : ∀ e ∈ Ev, e.1.length ≤ 512) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : Ev.length + 2 ≤ 2 ^ D) (h : ℕ) (root : LeanVM.Protocol.Digest) :
    machineCost P leavesOfEvaluationsTC.costIdx
        [encodeValue Ev, encodeValue 64, encodeValue h, encodeValue root] ≤
      19 + transcriptIndexPrice D 512 Ev.length W + committedLeavesPrice D h W := by
  rw [leavesOfEvaluationsTC.costEq P hP, evaluationsIndexT_eq]
  have hT := evaluationsIndexT_cost P (by includes) D 512 W hW (by norm_num) Ev hN hEv
  have hT' := evaluationsIndexPrice_le D 512 Ev.length W
  have hS := subtreeLeavesWithC_cost P (by includes) _
    (.closure leavesOfC.lam0.costIdx [encodeValue (evaluationsIndex Ev)])
    (fun d n ↦ RunsApp.of_spec (leavesOfC.lam0.costSpec P (by includes) _ d n))
    (D * (20 + (162 + 9 * W) * (D + 2)) + 42)
    (fun d n hn ↦ preimageLookupT_cost P (by includes) Ev
      (fun e he ↦ by have := hEv e he; omega) D W hW hN d n hn)
    64 (by norm_num) h root
  have e : D * (20 + (162 + 9 * W) * (D + 2)) + 42 + 15 * 64 + 30725 +
      (D * (20 + (162 + 9 * W) * (D + 2)) + 42 + 453 * 64 + 35) + 5 * h =
      2 * (D * (20 + (162 + 9 * W) * (D + 2)) + 42) + 60712 + 5 * h := by ring
  rw [e] at hS
  unfold committedLeavesPrice
  omega

/-- **A stage** from the evaluations (`stageETC`) at the root `afterRootLite` returns. -/
theorem stageETC_cost (hP : Includes P stageETC.costDeps) (prog : Semantics.LeanIsaProgram)
    (input : PublicInput) (Ev : List (Bytes × LeanVM.Protocol.Digest))
    (hEv : ∀ e ∈ Ev, e.1.length ≤ 512)
    (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : Ev.length + 2 ≤ 2 ^ D)
    {bytecode : List K} {π : Proof}
    {L : LayoutLite} {R : ℕ} {st : VerifierProgramState} (har : afterRootLite bytecode π = some ((L,
        R), st))
    (root : LeanVM.Protocol.Digest) :
    machineCost P stageETC.costIdx [encodeValue prog, encodeValue input, encodeValue L, encodeValue R,
        encodeValue Ev, encodeValue (root, L.stackLog - 6 + R, 64)] ≤
      afterRootStagePrice L.stackLog R L.logMemory prog.logSize D Ev.length (L.stackLog - 6 + R) W := by
  obtain ⟨hf, hμ1, hμ2, hR1, hR2, -⟩ := afterRootLite_facts har
  have hadm := admissible_of_afterRootLite har
  rw [stageETC.costEq P hP]
  dsimp only
  have hL := leavesOfEvaluationsTC_cost P (by includes_sub) Ev hEv D W hW hN (L.stackLog - 6 + R) root
  have hR := runFromLeavesC_cost P (by includes_sub) prog input L R hf hadm
    (leavesOfEvaluationsT Ev 64 (L.stackLog - 6 + R) root) (L.stackLog - 6 + R) (by omega)
    (fun l hl ↦ (subtreeLeavesWith_mem_length _ _ _ _ l hl).le)
  unfold afterRootStagePrice
  omega

/-- **After the replay** (`afterRootStageETC`): the root, then the stage. -/
theorem afterRootStageETC_cost (hP : Includes P afterRootStageETC.costDeps) (prog :
    Semantics.LeanIsaProgram)
    (input : PublicInput) (Ev : List (Bytes × LeanVM.Protocol.Digest))
    (hEv : ∀ e ∈ Ev, e.1.length ≤ 512)
    (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : Ev.length + 2 ≤ 2 ^ D)
    {bytecode : List K} {π : Proof}
    {L : LayoutLite} {R : ℕ} {st : VerifierProgramState} (har : afterRootLite bytecode π = some ((L,
        R), st)) :
    machineCost P afterRootStageETC.costIdx [encodeValue prog, encodeValue input, encodeValue Ev,
        encodeValue ((L, R), st)] ≤
      afterRootStagePrice L.stackLog R L.logMemory prog.logSize D Ev.length (L.stackLog - 6 + R) W + 43 := by
  obtain ⟨root, hroots⟩ := afterRootLite_roots har
  have hk : ∀ t : LeanVM.Protocol.Digest × ℕ × ℕ, RunsApp P
      (.closure afterRootStageETC.lam0.costIdx [encodeValue prog, encodeValue input, encodeValue Ev,
        encodeValue R, encodeValue L]) [encodeValue t]
      (encodeValue (stageET prog input L R Ev t)) := fun t ↦
    RunsApp.of_spec (us := [encodeValue prog, encodeValue input, encodeValue Ev, encodeValue R,
      encodeValue L]) (vs := [encodeValue t])
      (afterRootStageETC.lam0.costSpec P (by includes_sub) prog input Ev R L t)
  have hb := Auto.Option.bind.c154.costEq P (by includes_sub) st.roots.head? (stageET prog input L R Ev)
    _ hk
  have hlam := afterRootStageETC.lam0.costEq P (by includes_sub) prog input Ev R L
    (root, L.stackLog - 6 + R, 64)
  have hst := stageETC_cost P (by includes_sub) prog input Ev hEv D W hW hN har root
  rw [afterRootStageETC.costEq P hP]
  simp only [hroots, List.head?_cons] at hb ⊢
  simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hb
  omega

/-! ## The extractor -/

/-- **The price of the extractor on evaluations** (`extractorEvaluationsTC`), on every input of
evaluations of at most `512` bytes: at most `extractorPrice` at the shape `afterRootLite`
announces, the evaluations' count in place of the permutation queries', or `replayPrice` when the
replay fails. -/
theorem extractorEvaluationsTC_cost (hP : Includes P extractorEvaluationsTC.costDeps)
    (prog : Semantics.LeanIsaProgram) (input : PublicInput)
    (Ev : List (Bytes × LeanVM.Protocol.Digest)) (hEv : ∀ e ∈ Ev, e.1.length ≤ 512) (π : Proof) :
    machineCost P extractorEvaluationsTC.costIdx
        [encodeValue prog, encodeValue input, encodeValue Ev, encodeValue π] ≤
      match afterRootLite (bytecodeWords prog) π with
      | none => replayPrice prog.logSize
      | some ((L, R), _) => extractorPrice L.stackLog R L.logMemory prog.logSize Ev.length := by
  have hls : prog.logSize ≤ 30 := prog.logSize_le
  have hbc := bytecodeWords_length prog
  have hW := bytecodeWordsC_cost P (by includes_sub) prog
  have hA := afterRootLite_cost P (by includes_sub) (bytecodeWords prog) π (by
    rw [hbc]
    have : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hls
    omega)
  rw [hbc] at hA
  have hk : ∀ r : (LayoutLite × ℕ) × VerifierProgramState, RunsApp P
      (.closure extractorEvaluationsTC.lam0.costIdx [encodeValue prog, encodeValue input, encodeValue Ev])
      [encodeValue r] (encodeValue (afterRootStageET prog input Ev r)) := fun r ↦
    RunsApp.of_spec (us := [encodeValue prog, encodeValue input, encodeValue Ev]) (vs := [encodeValue r])
      (extractorEvaluationsTC.lam0.costSpec P (by includes_sub) prog input Ev r)
  rw [extractorEvaluationsTC.costEq P hP, Auto.Option.bind.c154.costEq P (by includes_sub)
    (afterRootLite (bytecodeWords prog) π) (afterRootStageET prog input Ev) _ hk]
  cases har : afterRootLite (bytecodeWords prog) π with
  | none =>
    show _ ≤ bytecodeWordsPrice prog.logSize + (128 * 2 ^ prog.logSize + 977128522) + 15
    dsimp only
    omega
  | some r =>
    obtain ⟨⟨L, R⟩, st⟩ := r
    show _ ≤ bytecodeWordsPrice prog.logSize + (128 * 2 ^ prog.logSize + 977128522) +
      afterRootStagePrice L.stackLog R L.logMemory prog.logSize (Nat.log2 (Ev.length + 2) + 1)
        Ev.length (L.stackLog - 6 + R) (limbsBelowTwoPow (Nat.log2 (Ev.length + 2) + 1 + 1)) + 69
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    have hl := extractorEvaluationsTC.lam0.costEq P (by includes_sub) prog input Ev ((L, R), st)
    have hN : Ev.length + 2 ≤ 2 ^ (Nat.log2 (Ev.length + 2) + 1) := Nat.le_of_lt Nat.lt_log2_self
    have hs := afterRootStageETC_cost P (by includes_sub) prog input Ev hEv _ _
      limbs_le_wl_two hN har
    omega

/-- **The price within the budget**: wherever `afterRoot` announces a shape, the price of the
extractor on evaluations and the entry's `14` are within `leanVmKnowledgeExtractorBudget` at the
announced stack size, the evaluations' count in place of the permutation queries'. -/
theorem extractorEvaluationsTC_within (hP : Includes P extractorEvaluationsTC.costDeps)
    (prog : Semantics.LeanIsaProgram) (input : PublicInput)
    (Ev : List (Bytes × LeanVM.Protocol.Digest)) (hEv : ∀ e ∈ Ev, e.1.length ≤ 512) (π : Proof)
    (layout : Layout) (logInverseRate : ℕ) (st : VerifierProgramState)
    (ha : afterRoot (bytecodeWords prog) π = some ((layout, logInverseRate), st)) :
    machineCost P extractorEvaluationsTC.costIdx
        [encodeValue prog, encodeValue input, encodeValue Ev, encodeValue π] + 14 ≤
      leanVmKnowledgeExtractorBudget (announcedStackLog prog π) Ev.length := by
  have h := extractorEvaluationsTC_cost P hP prog input Ev hEv π
  have hl : afterRootLite (bytecodeWords prog) π = some ((layoutLite layout, logInverseRate), st) := by
    rw [afterRootLite_eq, ha]; rfl
  rw [hl] at h
  dsimp only at h
  obtain ⟨hf, -, hμ, -, hR, -⟩ := afterRootLite_facts hl
  have hb := extractorPrice_le_budget Ev.length hμ hR hf.logMemory_le prog.logSize_le
  rw [announcedStackLog_of_afterRoot ha]
  exact le_trans (Nat.add_le_add_right h _) hb

end

end Recursion.TreeProgram

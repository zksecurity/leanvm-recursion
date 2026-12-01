/-
  Recursion.ErasureTree.DecodeRun

  A node's decoding in the salted tree extractor's program, run.
-/

module

public import Recursion.ErasureTree.TopLayout
public import Recursion.ErasureTree.ShiftFixed
public import Recursion.ErasureTree.KeyedCost
public import Recursion.SecondDigest.Facts
public import Recursion.Salted.Reduction
public import Recursion.Extractor.StepCap

/-!
# A node's decoding, run

* `extractE_valid₂`: an execution the extractor of the verifier with a second public digest
  returns is valid for both digests (the run's validity for the first, the extractor's test for
  the second);
* `isListIndex_keyedIndexOf`: the index of the list under the keyed hash is an index of the list
  under the seed's answers;
* **`decodeAt_runs`**: in the tree extractor's program, for a knowledge-sound guest whose decoder
  decodes within `B` (on the extracted executions, of at most `2^30` steps) and a node extractor
  that extracts for it, the decoding at the digest under the seed of a statement with a node count,
  on the statement and a proof, returns the node's decoding under the seed (`nodeDecodingAt`),
  within the node extractor's price, `B` and `25`; within its accepted price where the deferring
  verifier accepts the proof;
* **`decodeBody_runs`**: a node's decoding, the digest of the statement with its count and the
  decoding at it, within the digest's price and `15` more.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Extraction LeanVM.Extraction.Fast
open Recursion.Salted

public section

attribute [local instance] lexOrd

/-! ## Validity and the index -/

/-- **The extractor of the verifier with a second public digest returns executions valid for both
digests.** -/
theorem extractE_valid₂ {prog : LeanIsaProgram} {input : SecondDigest.PublicInput₂}
    {hash : Bytes → Option Digest} {pre : Digest → ℕ → Option Bytes}
    {perm : KeccakState → Option KeccakState} {π : Proof} {t : Execution prog}
    (h : extractE (SecondDigest.seededSecondDigest prog input) hash pre perm π = some t) :
    SecondDigest.ValidExecution₂ prog input t := by
  simp only [extractE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, ht⟩ := h
  rw [Option.filter_eq_some_iff] at ht
  have hv := Halting.candidateExecutionIn_valid ht.1
  refine ⟨hv, (SecondDigest.holdsSecondDigest_iff prog _ t ?_).1 ht.2⟩
  have := hv.1.2.1
  unfold maxLogMem at this
  omega

/-- **The index of the list under the keyed hash is an index of the list** under the seed's
answers, of at most `2^D − 2` entries for `|L| + 2 ≤ 2^D`. -/
theorem isListIndex_keyedIndexOf (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    {D : ℕ} (hD : L.length + 2 ≤ 2 ^ D) :
    IsListIndex (keyedAnswers prog seed) L D (keyedIndexOf (ivInput prog) seed L) := by
  obtain ⟨h1, h2, h3⟩ := oneLevel_keyedIndexOf (ivInput prog) seed L hD
  refine ⟨h1, h2, fun l hl e he ↦ h3 l hl e he, fun d len hlen ↦ ?_⟩
  rw [keyedIndexOf, ErasureCost.buildIndex_getD,
    hitsOf_keyedEvaluationsOf prog seed L d ((readLength_iff len).2 hlen)]

/-! ## Runs -/

theorem runsBody_of_outputWithin {P : MachineProgram} {s b : ℕ} {x v : MachineValue}
    (h : outputWithin P s b x = some v) : ∃ c, RunsBody P 0 [x] v c ∧ c ≤ b := by
  unfold outputWithin at h
  split at h
  · split at h
    · next v' c hrun =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨c, ⟨_, hrun⟩, hc⟩
      · cases h
    · cases h
  · cases h

theorem shift_nodeExtractorInput (k : ℕ) (seed d : Digest) (idx : SortedMap (List UInt64 × ℕ) Hits)
    (π : Proof) : MachineValue.shift k (nodeExtractorInput seed d idx π) =
      nodeExtractorInput seed d idx π := by
  unfold nodeExtractorInput
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed]

theorem shift_decoderInput (k : ℕ) (prog : LeanIsaProgram) (t : Execution prog) :
    MachineValue.shift k (.constructor 0 [encodeValue prog, encodeValue t]) =
      .constructor 0 [encodeValue prog, encodeValue t] := by
  rw [shift_constructor]
  simp only [List.map_cons, List.map_nil, ShiftFixed.fixed]

variable (G : SaltedGuest) (X : NodeExtractor)

/-- **The decoding at a statement's digest, run**: on the seed, the digest under the seed of a
statement `s` with the node count `n`, the index of the list `L`, the statement and a proof `π`, the
node's decoding under the seed, within the node extractor's price and the decoder's bound `B`, and
`25`; within the accepted price where the deferring verifier accepts `π` for the digest. -/
theorem decodeAt_runs (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    (hX : X.Extracts G) (seed : Digest) (L : List Bytes) {D : ℕ} (hD : L.length + 2 ≤ 2 ^ D)
    (s : NodeStatement) (n : ℕ) (π : Proof) :
    ∃ c, RunsBody (treeProgramOf G X) decodeAtIdx
        [encodeValue seed, encodeValue (saltedStatementDigest seed s n),
          encodeValue (keyedIndexOf (ivInput G.program) seed L), encodeValue s, encodeValue π]
        (encodeValue (nodeDecodingAt G seed L s n π)) c ∧
      c ≤ X.price D (encodeValue π).size + B + 25 ∧
      ∀ claim : LeanVM.Protocol.Verifier.BytecodeClaim,
        Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
          G.bytecode seed (saltedStatementDigest seed s n) seed claim π) = true →
        c ≤ X.acceptedPrice D + B + 25 := by
  have hidx := isListIndex_keyedIndexOf G.program seed L hD
  obtain ⟨hXo, hXacc⟩ := hX seed (saltedStatementDigest seed s n) L D
    (keyedIndexOf (ivInput G.program) seed L) π hidx
  obtain ⟨cX, hrX, hcX⟩ := runsBody_of_outputWithinBudget hXo
  have hrX' := runsBody_shift (treeProgram_holdsNodeExtractor G X) hrX
  rw [List.map_cons, List.map_nil, shift_nodeExtractorInput, ShiftFixed.fixed, Nat.zero_add] at hrX'
  -- the case on the node extractor's output
  have hcase : ∃ cc, Runs (treeProgramOf G X)
      (encodeValue (nodeExtractionAt G seed (saltedStatementDigest seed s n) L π) ::
        encodeValue seed :: encodeValue (saltedStatementDigest seed s n) ::
        encodeValue (keyedIndexOf (ivInput G.program) seed L) ::
        encodeValue s :: encodeValue π :: [])
      (.case (.position 0) [.constructor 0 [],
        .constructor 1 [.call (decoderIdx X) [.constructor 0 [.literal (encodeValue G.program),
          .position 0]]]])
      (encodeValue (nodeDecodingAt G seed L s n π)) cc ∧ cc ≤ B + 12 := by
    have hne_def : nodeExecutionAt G seed L s n π =
        nodeExtractionAt G seed (saltedStatementDigest seed s n) L π := rfl
    rcases hne : nodeExtractionAt G seed (saltedStatementDigest seed s n) L π with _ | t
    · have hval : nodeDecodingAt G seed L s n π = none := by
        unfold nodeDecodingAt; rw [hne_def, hne]; rfl
      rw [hval]
      exact ⟨_, Runs.case (alts := [.constructor 0 [], _]) (k := 0) (fs := []) (Runs.var rfl) rfl
        (Runs.ctor RunsList.nil), by simp⟩
    · have hv := extractE_valid₂ (by unfold nodeExtractionAt at hne; exact hne)
      obtain ⟨dec, hout, -⟩ := hKS _ t hv
      obtain ⟨hB, -⟩ := hdec _ t hv
      have hB := hB (extractE_stepCount_le _ (by unfold nodeExtractionAt at hne; exact hne))
      obtain ⟨cD, hrD, hcD⟩ := runsBody_of_outputWithin hout
      have hrD' := runsBody_shift (treeProgram_holdsDecoder G X) hrD
      rw [List.map_cons, List.map_nil, encodeGuestWitnessDecoderInput, shift_decoderInput,
        DecodeFixed.fixed _ (decodeValue_encodeValue dec), Nat.zero_add] at hrD'
      have hval : nodeDecodingAt G seed L s n π = some dec := by
        unfold nodeDecodingAt
        rw [hne_def, hne, Option.bind_some]
        dsimp only
        rw [hout, Option.bind_some, decodeValue_encodeValue]
      rw [hval]
      refine ⟨_, Runs.case (k := 1) (fs := [encodeValue t]) (Runs.var rfl) rfl
        (Runs.ctor (RunsList.cons (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons
          (Runs.val _) (RunsList.cons (Runs.var rfl) RunsList.nil))) RunsList.nil) hrD')
          RunsList.nil)), ?_⟩
      simp only [List.length_cons, List.length_nil]
      omega
  obtain ⟨cc, hcc, hccB⟩ := hcase
  have hrun := RunsBody.intro (treeProgram_decodeAt G X)
    (vs := [encodeValue seed, encodeValue (saltedStatementDigest seed s n),
      encodeValue (keyedIndexOf (ivInput G.program) seed L), encodeValue s, encodeValue π])
    (Runs.letIn (Runs.call (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl)
        (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
          RunsList.nil))))) RunsList.nil) hrX') hcc)
  refine ⟨_, hrun, ?_, fun claim hacc ↦ ?_⟩
  · simp only [List.length_cons, List.length_nil] at *
    omega
  · obtain ⟨cX', hrX2, hcX'⟩ := runsBody_of_outputWithinBudget (hXacc claim hacc).1
    have := (RunsBody.unique hrX hrX2).2
    simp only [List.length_cons, List.length_nil] at *
    omega

/-- **A node's decoding, run**: on a statement `s`, a node count `n` and a proof `π`, over the
seed, the key's state and the index of the list `L`, the node's decoding under the seed, within the
digest of the statement with its count, the node extractor's price and the decoder's bound `B`, and
`40`; within the accepted price where the deferring verifier accepts `π` for the digest. -/
theorem decodeBody_runs (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    (hX : X.Extracts G) (seed : Digest) (L : List Bytes) {D : ℕ} (hD : L.length + 2 ≤ 2 ^ D)
    (s : NodeStatement) (n : ℕ) (π : Proof) :
    ∃ c, RunsBody (treeProgramOf G X) decodeIdx
        [encodeValue seed, encodeValue (keyState seed),
          encodeValue (keyedIndexOf (ivInput G.program) seed L), encodeValue s, encodeValue n,
          encodeValue π]
        (encodeValue (nodeDecodingAt G seed L s n π)) c ∧
      c ≤ machineCost (treeProgramOf G X) saltedDigestOfC.costIdx
          [encodeValue seed, encodeValue (keyState seed), encodeValue s, encodeValue n] +
        X.price D (encodeValue π).size + B + 40 ∧
      ∀ claim : LeanVM.Protocol.Verifier.BytecodeClaim,
        Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
          G.bytecode seed (saltedStatementDigest seed s n) seed claim π) = true →
        c ≤ machineCost (treeProgramOf G X) saltedDigestOfC.costIdx
            [encodeValue seed, encodeValue (keyState seed), encodeValue s, encodeValue n] +
          X.acceptedPrice D + B + 40 := by
  have hP : Includes (treeProgramOf G X) treePartsC.costDeps := treeProgram_includes G X
  have hdig := saltedDigestOfC.costSpec (treeProgramOf G X) (by includes) seed (keyState seed) s n
  rw [saltedDigestOf_eq] at hdig
  obtain ⟨c, hrun, hc1, hc2⟩ := decodeAt_runs G X hKS hdec hX seed L hD s n π
  have hrun' := RunsBody.intro (treeProgram_decode G X)
    (vs := [encodeValue seed, encodeValue (keyState seed),
      encodeValue (keyedIndexOf (ivInput G.program) seed L), encodeValue s, encodeValue n,
      encodeValue π])
    (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.call (RunsList.cons
      (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.var rfl) RunsList.nil))))
        hdig) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.var rfl) RunsList.nil))))) hrun)
  refine ⟨_, hrun', ?_, fun claim hacc ↦ ?_⟩
  · unfold saltedDigestOfC.costIdx at *
    omega
  · have := hc2 claim hacc
    unfold saltedDigestOfC.costIdx at *
    omega

end

end Recursion.ErasureTree

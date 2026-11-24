/-
  Recursion.Bounded.Event

  On the event of the end statement, the oracle reduction's checked records win a game against
  Keccak-f[1600] within the reduction's time.
-/

module

public import Recursion.Bounded.Simulation
public import Recursion.Bounded.Extraction
public import Recursion.Bounded.Weight
public import Recursion.NodeExtractor.Accepted
public import Recursion.NodeExtractor.Extractor
public import Recursion.ErasureTree.Extracts
public import Recursion.Salted.Records
public import Recursion.Salted.Ideal.Keccak
public import RecursionStatement.Salted.Comparison

/-!
# The event at Keccak-f[1600]

The reduction for an adversary `A`, a number of proofs and a part of the records
(`aggregationReduction`) is the oracle reduction at the preparation's program, the record reader
and the aggregation tree extractor (the salted tree extractor at the node extractor of the guest,
the guest decoder's bound `decoderBound` and `2^20` claims), at depth `proofs` and the part.

**`event_wins`**: at a call price `c` and a time with `time / (c + 1) < 2^124`, on a salt where
the adversary's output within `time` steps against Keccak-f[1600] has an accepted root, is aware,
its tree has at most `proofs < 2^92` distinct nodes, its size is at most `size` and the extracted
witnesses are not valid, one of the four games is won against Keccak-f[1600] by the checked output,
within
`reductionTime G c time proofs size` steps, of the reduction at that game's part of the records.
The adversary's run records at most `time / (c + 1)` calls, each answered with the permutation's
value (`RecContinues.calls_le`, `RecContinues.answers`). The reduction forwards the run
(`forward_run`), then finishes on its output and record (`finish_records`): the preparation,
asking for Keccak-f[1600], the reader, at most `readCallPrice D` steps a recorded call at an index
of `D = indexLevels (time / (c + 1))` levels, and the extractor and writer, within the extraction
time (`preparationPrice_le`, `preparationCalls_le`, `extraction_le`). Checking a game's part
takes the seed's evaluations, the list's keyed hashes in the collision and proof games, at most
`6` a recorded call (`listEvaluations_le`), and at most the weight of the records with an empty
list (`evaluations_treeRecords_le`), at most the records' bound (`treeRecords_weight_le`). The
tree holds its root (`one_le_proofCount`), so there `1 ≤ proofs`.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion.Salted Recursion.NodeExtractor
open Recursion.ErasureTree

@[expose] public section

attribute [local irreducible] instFintypeDigest

/-! ## The reduction -/

/-- **The aggregation tree extractor**: the salted tree extractor at the node extractor of the guest,
the guest decoder's bound and `2^20` claims. -/
noncomputable abbrev aggregationTree (G : SaltedGuest) : TreeExtractor :=
  saltedTreeExtractor G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20)

/-- **The reduction** for the adversary `A` at `proofs` proofs and a part of the records: the oracle
reduction at the preparation's program, the record reader, the aggregation tree extractor, the
depth `proofs` and the part. -/
noncomputable abbrev aggregationReduction (G : SaltedGuest) (A : OracleProgram)
    (proofs part : ℕ) : OracleProgram :=
  oracleReductionProgram A Prepare.preparationProgram Record.readerProgram
    (aggregationTree G).program proofs part

/-- **The reduction's time** for the guest `G` at `callPrice` steps a call, with at most
`calls = time / (callPrice + 1)` recorded calls: `(callPrice + 34) / (callPrice + 1)` steps a step
of the adversary's (each of its calls costs it at least `callPrice + 1` steps, and the reduction
`33` more to forward and record it); the record reader's `readCallPrice D` a recorded call at an
index of `D = indexLevels calls` levels; the extraction time; and `callPrice` steps for each
evaluation of checking a game's part of the records, `6` a recorded call for the list's keyed
hashes, at most the records' bound and the seed's evaluations for the rest, and for each of the
preparation's calls, at most `preparationCallsBound size`. -/
def reductionTime (G : SaltedGuest) (callPrice time proofs size : ℕ) : ℕ :=
  let calls := time / (callPrice + 1)
  (callPrice + 34) * time / (callPrice + 1) + Record.readCallPrice (indexLevels calls) * calls +
    extractionTime proofs size + callPrice * (6 * calls + recordsBound proofs size +
      seedEvaluations G + preparationCallsBound size)

/-! ## The games at Keccak-f -/

theorem won_keccak (G : SaltedGuest) (salt : Salt) (records : Records) :
    ((collisionGameFor G).Wins keccakF salt records.collisions ↔
        WinsCollision G salt records.collisions) ∧
      ((proofChallengeGameFor G).Wins keccakF salt records.proofs ↔
        WinsProof G salt records.proofs) ∧
      ((batchingGameFor G).Wins keccakF salt records.batchings ↔
        WinsBatching G salt records.batchings) ∧
      ((membershipGameFor G).Wins keccakF salt records.matrices ↔
        WinsMembership G salt records.matrices) := by
  obtain ⟨h1, h2, h3, h4⟩ := saltedGamesWithAnswersAtKeccak G salt records
  exact ⟨h1, h4, h2, h3⟩

/-! ## The seed's evaluations -/

theorem length_K_toBytes (k : K) : k.toBytes.length = 8 := by simp [K.toBytes]

/-- **The seed's evaluations of a guest of at most `2^19` bytecode rows** are at most `2^21`. -/
theorem seedEvaluations_le_of_logSize (G : SaltedGuest) (h : G.program.logSize ≤ 19) :
    seedEvaluations G ≤ 2 ^ 21 := by
  have h9 : Verifier.versionTag.length = 9 := by
    simp [Verifier.versionTag]
    decide +kernel
  have hiv : (ivInput G.program).length = 9 + 8 * G.bytecode.length := by
    simp only [ivInput, List.length_append, h9, List.length_flatMap, length_K_toBytes,
      List.map_const', List.sum_replicate, smul_eq_mul, SaltedGuest.bytecode]
    ring
  have hb : G.bytecode.length = 16 * 2 ^ G.program.logSize := by
    rw [SaltedGuest.bytecode, Bounds.bytecodeWords_length]
  have hp : 2 ^ G.program.logSize ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) h
  unfold seedEvaluations keccakBlocks
  omega

theorem payloads_evaluations (L : List Bytes) :
    (CollisionRecord.payloads L).evaluations = listEvaluations L := by
  simp only [CollisionRecord.evaluations, CollisionRecord.strings, List.map_map, Nat.add_zero,
    Function.comp_def]
  unfold listEvaluations
  rw [List.map_congr_left (g := fun x ↦ keccakBlocks (272 + x.length))
    fun x _ ↦ by rw [length_keyedInput]]

/-- **Checking a game's part of records with a list** takes the seed's evaluations, the list's in
the collision and proof games, and at most the weight of the records with an empty list. -/
theorem evaluations_part_le (G : SaltedGuest) (L : List Bytes) (rest : List CollisionRecord)
    (pairs : List (NodeStatement × Proof)) (b : List BatchingRecord) (m : List MatrixRecord) :
    let w := (Records.mk (.payloads [] :: rest) ⟨[], pairs⟩ b m).weight
    (collisionGameFor G).evaluations (.payloads L :: rest) ≤
        seedEvaluations G + listEvaluations L + w ∧
      (proofChallengeGameFor G).evaluations ⟨L, pairs⟩ ≤
        seedEvaluations G + listEvaluations L + w ∧
      (batchingGameFor G).evaluations b ≤ seedEvaluations G + w ∧
      (membershipGameFor G).evaluations m ≤ seedEvaluations G + w := by
  intro w
  have h := evaluations_le_weight G (Records.mk (.payloads [] :: rest) ⟨[], pairs⟩ b m)
  rw [evaluations_parts] at h
  have h0 := payloads_evaluations L
  have h1 := payloads_evaluations []
  have h2 : listEvaluations [] = 0 := rfl
  dsimp only [collisionGameFor, proofChallengeGameFor, batchingGameFor, membershipGameFor]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at h ⊢
  unfold listEvaluations at h0 h1 h2 ⊢
  omega

/-- **Checking a game's part of a tree's records** takes the seed's evaluations, the list's in the
collision and proof games, and at most the weight of the records with an empty list. -/
theorem evaluations_treeRecords_le (G : SaltedGuest) (o : TreeOutput) (distinct : List TreeNode) :
    let r := treeRecords o distinct
    let w := (treeRecords { o with list := [] } distinct).weight
    (collisionGameFor G).evaluations r.collisions ≤ seedEvaluations G + listEvaluations o.list + w ∧
      (proofChallengeGameFor G).evaluations r.proofs ≤
        seedEvaluations G + listEvaluations o.list + w ∧
      (batchingGameFor G).evaluations r.batchings ≤ seedEvaluations G + w ∧
      (membershipGameFor G).evaluations r.matrices ≤ seedEvaluations G + w :=
  evaluations_part_le G o.list _ _ _ _

/-! ## The recorded calls -/

/-- **The forward calls of a record of the permutation's answers** are the permutation's. -/
theorem forwardCalls_answers {record : PermutationTranscript}
    (h : ∀ e ∈ record, e.2 = permutationAnswer keccakF e.1) :
    ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1 := by
  induction record with
  | nil => simp [forwardCalls]
  | cons e record ih =>
    obtain ⟨q, y⟩ := e
    have ih' := ih fun e he ↦ h e (List.mem_cons_of_mem _ he)
    cases q with
    | forward x =>
      intro c hc
      simp only [forwardCalls, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h _ List.mem_cons_self
      · exact ih' c hc
    | inverse x => exact ih'

/-! ## The event -/

/-- **A part of the records in the reduction's checked output**: where the reduction at the part
`k` runs on the salt's input against Keccak-f[1600] to the field `k` of a value read as records
`r`, within `tR` steps, and checking the game's part takes at most `time - tR` steps at `c` steps an
evaluation, the checked output in the game is that part. -/
theorem checkedOutput_part {R : OracleProgram} {game : Game} {G : SaltedGuest} {c : ℕ}
    {salt : Salt} {time tR : ℕ} {v : MachineValue} {output : game.Output}
    (hrun : ∀ time', tR ≤ time' →
      OracleProgram.run R c keccakF time' (encodeValue (salt, seedUnder G keccakF salt)) =
        some (v, tR))
    (hdec : decodeValue v = some output) (ht : tR + c * game.evaluations output ≤ time) :
    R.checkedOutputFor G game c keccakF salt time = some output := by
  unfold OracleProgram.checkedOutputFor
  dsimp only
  rw [hrun _ (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, hdec]
  simp only [guard, ht, ↓reduceIte]
  rfl

/-! ## The tree has a root -/

theorem one_le_proofCount (G : SaltedGuest) (salt : Salt) (output : AdversaryOutput) :
    1 ≤ proofCountFor G salt output := by
  unfold proofCountFor
  rw [Set.one_le_encard_iff_nonempty]
  refine ⟨⟨0, output.statement, output.proof, nodeDecodingAt G (seedOfSalt G.program salt)
    (recordList (seedOfSalt G.program salt) output.calls) output.statement output.proof⟩, 0, ?_⟩
  simp [saltedTree, extractNodes, AdversaryOutput.treeOutput]

/-- **On the event, one of the four games is won** against Keccak-f[1600] by the checked output of
the reduction at that game's part of the records, within the reduction's time. -/
theorem event_wins (G : SaltedGuest) (hG : G.Correct) (A : OracleProgram)
    {c time proofs size : ℕ} (hp : proofs < 2 ^ 92) (ht : time / (c + 1) < 2 ^ 124)
    (salt : Salt)
    (hevent : ∃ output ∈ (A.outputFor G c keccakF salt time : Option AdversaryOutput),
      RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output) :
    let time' := reductionTime G c time proofs size
    (∃ r ∈ (aggregationReduction G A proofs 0).checkedOutputFor G (collisionGameFor G) c
        keccakF salt time', (collisionGameFor G).Wins keccakF salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs 1).checkedOutputFor G (proofChallengeGameFor G)
        c keccakF salt time', (proofChallengeGameFor G).Wins keccakF salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs 2).checkedOutputFor G (batchingGameFor G) c
        keccakF salt time', (batchingGameFor G).Wins keccakF salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs 3).checkedOutputFor G (membershipGameFor G) c
        keccakF salt time', (membershipGameFor G).Wins keccakF salt r) := by
  intro time'
  obtain ⟨output, hout, hacc, haware, hcount, hsize, hnot⟩ := hevent
  have hp1 : 1 ≤ proofs := by
    have := (one_le_proofCount G salt output).trans hcount
    exact_mod_cast this
  -- The adversary's run.
  have hout' : (OracleProgram.outputFor G A c keccakF salt time : Option AdversaryOutput) =
      some output := hout
  unfold OracleProgram.outputFor at hout'
  obtain ⟨⟨res, tA, record⟩, hrun, hout'⟩ := Option.bind_eq_some_iff.mp hout'
  obtain ⟨u, hu, hout'⟩ := Option.bind_eq_some_iff.mp hout'
  have htA : tA ≤ time := by
    by_contra h
    simp [guard, h] at hu
  obtain ⟨root, hdec, hout'⟩ := Option.bind_eq_some_iff.mp hout'
  simp only [Option.pure_def, Option.some.injEq] at hout'
  subst hout'
  set σ := seedOfSalt G.program salt
  -- The record.
  obtain ⟨v₀, p₀, -, hrec⟩ := recContinues_of_recordedRun hrun
  have hcalls := forwardCalls_answers (hrec.answers (by simp))
  have hlenR : (c + 1) * record.length ≤ time := by
    have := hrec.calls_le.1
    simp only [List.length_nil, Nat.sub_zero] at this
    omega
  set N := time / (c + 1) with hNdef
  have hN : record.length ≤ N :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mpr (by rw [Nat.mul_comm]; exact hlenR)
  have hNt : N ≤ time := Nat.div_le_self _ _
  set D := indexLevels N with hDdef
  have hD125 : D ≤ 125 := indexLevels_le_deep (by omega)
  have hD : record.length + 2 ≤ 2 ^ D := by
    have := Nat.lt_log2_self (n := N + 2)
    rw [hDdef]
    unfold indexLevels
    omega
  have h126 : record.length < 2 ^ 126 := by
    have : (2 : ℕ) ^ 124 ≤ 2 ^ 126 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  set L := recordList σ record
  have hLlen : L.length ≤ record.length := Record.length_recordList_le σ record
  -- The tree.
  obtain ⟨hacc', hnh, hna, hn⟩ := event_at_depth G salt _ proofs hacc hnot haware hcount
  have hT : (aggregationTree G).Extracts G :=
    saltedTreeExtractor_extracts G _ hG.knowledgeSound hG.decodesWithin
      (nodeExtractorOf_extracts G _ (acceptedWithin G))
  obtain ⟨rr, rfl, hrs, hrp⟩ := raw_of_decode _ _ hdec
  have hres : (encodeValue rr).size ≤ size := hsize
  set o : TreeOutput := ⟨root.statement, root.proof, L, root.daRoot⟩ with ho
  have hroot : (encodeValue o.statement).size + (encodeValue o.proof).size ≤
      (encodeValue rr).size := sz_root_le _ _ hdec
  have hidx := isListIndex_keyedIndexOf G.program σ L (D := D) (by omega)
  obtain ⟨distinct, hext, hdist⟩ := hT σ proofs proofs D (encodeValue rr).size o _ hidx hroot hn
  have hlen : distinct.length ≤ proofs := by
    obtain ⟨l, hl, hln⟩ := hn
    rw [length_eq_of_distinctNodes hdist hl]
    exact hln
  have hwd : (treeRecords { o with list := [] } distinct).weight ≤ recordsBound proofs size := by
    have := treeRecords_weight_le G hG salt proofs hdist hlen
    unfold recordsBound
    simp only [sz] at this
    omega
  obtain ⟨e0, e1, e2, e3⟩ := evaluations_treeRecords_le G o distinct
  set records := treeRecords o distinct
  have hlist : listEvaluations o.list ≤ 6 * N := by
    have := listEvaluations_le (L := L) fun x hx ↦ by
      rcases Record.length_of_mem_recordList hx with h | h | h <;> omega
    show listEvaluations L ≤ 6 * N
    omega
  have hx : MachineValue.shift (oracleAdversaryIndex Prepare.preparationProgram
      Record.readerProgram (aggregationTree G).program)
        (encodeValue (salt, seedUnder G keccakF salt)) =
        encodeValue (salt, seedUnder G keccakF salt) :=
    DecodeFixed.fixed _ (decodeValue_encodeValue _)
  have hresfix : MachineValue.shift (oracleAdversaryIndex Prepare.preparationProgram
      Record.readerProgram (aggregationTree G).program) (encodeValue rr) = encodeValue rr :=
    DecodeFixed.fixed _ hdec
  -- The preparation.
  have hprep := Prepare.preparationPrice_le rr root hdec hrs
  have hpcalls : Prepare.preparationCalls rr ≤ preparationCallsBound size := by
    have := Prepare.preparationCalls_le rr root hdec hrs
    unfold preparationCallsBound
    simp only [sz] at this
    omega
  have hx' := extraction_le G rr hp1 hp hD125 hres hprep
  have hRN : Record.readCallPrice D * record.length ≤ Record.readCallPrice D * N :=
    Nat.mul_le_mul_left _ hN
  -- The reduction at a part, run.
  have hpart : ∀ (part : ℕ) (game : Game) (sel : Records → game.Output),
      game.evaluations (sel records) ≤ seedEvaluations G + 6 * N + recordsBound proofs size →
      (∀ fs, decodeValue (α := Records) (.constructor 0 fs) = some records →
        ∃ v, fs[part]? = some v ∧ decodeValue v = some (sel records)) →
      (aggregationReduction G A proofs part).checkedOutputFor G game c keccakF salt time' =
        some (sel records) := by
    intro part game sel hsel hfield
    obtain ⟨fs, hfs, hfin⟩ := finish_records (T := aggregationTree G) (part := part)
      (callPrice := c) (depth := proofs) (nodes := proofs) (size := (encodeValue rr).size)
      (salt := salt) A hdec hrs hrp hcalls hD h126 hext hlen
    obtain ⟨v, hv, hdv⟩ := hfield fs hfs
    obtain ⟨cF, hfinv, hcF⟩ := hfin v hv
    obtain ⟨tR, hineq, hrunR⟩ := forward_run A Prepare.preparationProgram Record.readerProgram
      (aggregationTree G).program proofs part c keccakF (out := (encodeValue rr, tA, record)) hx
      hrun (by rw [hresfix]; exact hfinv)
    have hcF' : cF + 30 ≤ extractionTime proofs size + c * preparationCallsBound size +
        Record.readCallPrice D * N := by
      have hm : c * Prepare.preparationCalls rr ≤ c * preparationCallsBound size :=
        Nat.mul_le_mul_left _ hpcalls
      have : cF ≤ Prepare.preparationPrice rr + c * Prepare.preparationCalls rr +
          Record.readCallPrice D * record.length + Record.readFixedPrice D +
          saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20)
          proofs proofs D (encodeValue rr).size + writerBudget proofs + 60 := hcF
      clear hcF
      omega
    refine checkedOutput_part hrunR hdv ?_
    have hF : tR ≤ (c + 34) * time / (c + 1) + (cF + 30) := by
      have h1 : (c + 1) * tR ≤ (c + 34) * time + (c + 1) * (cF + 30) := by
        have : (c + 34) * tA ≤ (c + 34) * time := Nat.mul_le_mul_left _ htA
        change (c + 1) * tR ≤ (c + 34) * tA + (c + 1) * (cF + 30) at hineq
        omega
      have h2 : (c + 1) * (tR - (cF + 30)) ≤ (c + 34) * time := by
        rw [Nat.mul_sub]
        omega
      have h3 : tR - (cF + 30) ≤ (c + 34) * time / (c + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mpr (by rw [Nat.mul_comm]; exact h2)
      omega
    have hchk : c * game.evaluations (sel records) + c * preparationCallsBound size ≤
        c * (6 * N + recordsBound proofs size + seedEvaluations G +
          preparationCallsBound size) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    show _ ≤ reductionTime G c time proofs size
    unfold reductionTime
    simp only [← hNdef, ← hDdef]
    omega
  have hdecs : ∀ fs, decodeValue (α := Records) (.constructor 0 fs) = some records →
      ∃ vc vp vb vm, fs = [vc, vp, vb, vm] ∧ decodeValue vc = some records.collisions ∧
        decodeValue vp = some records.proofs ∧ decodeValue vb = some records.batchings ∧
        decodeValue vm = some records.matrices := by
    intro fs h
    obtain ⟨vc, vp, vb, vm, he, h1, h2, h3, h4⟩ := records_decode_inv h
    cases he
    exact ⟨vc, vp, vb, vm, rfl, h1, h2, h3, h4⟩
  have r0 := hpart 0 (collisionGameFor G) Records.collisions (by omega) fun fs h ↦ by
    obtain ⟨vc, -, -, -, rfl, h1, -⟩ := hdecs fs h; exact ⟨vc, rfl, h1⟩
  have r1 := hpart 1 (proofChallengeGameFor G) Records.proofs (by omega) fun fs h ↦ by
    obtain ⟨-, vp, -, -, rfl, -, h2, -⟩ := hdecs fs h; exact ⟨vp, rfl, h2⟩
  have r2 := hpart 2 (batchingGameFor G) Records.batchings (by omega) fun fs h ↦ by
    obtain ⟨-, -, vb, -, rfl, -, -, h3, -⟩ := hdecs fs h; exact ⟨vb, rfl, h3⟩
  have r3 := hpart 3 (membershipGameFor G) Records.matrices (by omega) fun fs h ↦ by
    obtain ⟨-, -, -, vm, rfl, -, -, -, h4⟩ := hdecs fs h; exact ⟨vm, rfl, h4⟩
  -- The games.
  have hwin := saltedTreeRecordsWin G hG.knowledgeSound salt proofs o hacc' hnh hna distinct hdist
  obtain ⟨k1, k2, k3, k4⟩ := won_keccak G salt records
  rcases hwin with h | h | h | h
  · exact Or.inl ⟨_, r0, k1.mpr h⟩
  · exact Or.inr (Or.inl ⟨_, r1, k2.mpr h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, r2, k3.mpr h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, r3, k4.mpr h⟩))

end

end Recursion.Bounded

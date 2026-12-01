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
public import Recursion.Bounded.HalvesEvent
public import Recursion.Seg.Perm

/-!
# The event at Keccak-f[1600]

The reduction for an adversary `A`, a number of proofs, a size and a part of the records
(`aggregationReduction`) is the oracle reduction at the preparation's program and the aggregation
tree extractor (the salted tree extractor at the node extractor of the guest, the guest decoder's
bound `decoderBound` and `2^20` claims), for `proofs` nodes, the records' bound
`recordsBound proofs size` and the part.

**`event_wins`**: at a call price `c`, on a salt where the adversary's output within `time` steps
against Keccak-f[1600] has an accepted root, is aware, its root's node count is at most
`proofs < 2^64 - 2`, its size is at most `size < 2^124` and the extracted witnesses are not valid,
one of the four games is won by the checked output, within `reductionTime G c time proofs size`
steps, of the reduction at that game's part of the records: the collision, batching and membership
games against Keccak-f[1600], the proof-challenge game over Keccak's halves (`keccakHalves`), where
the reduction's run is its run against Keccak-f[1600] (`pairOutputFor_of_run`) and a won proof
game is won over the pair (`winsProofAt_of_winsProof`). The
reduction forwards the adversary's run (`forward_run`), then finishes on its output, the preparation
asking for Keccak-f[1600], within the extraction time and `c` steps for each of the preparation's
calls (`finish_records`, `preparationPrice_le`, `preparationCalls_le`, `extraction_le`); the records
it writes weigh at most the records' bound (`treeRecords_weight_le`), and checking a part of them
takes at most their weight and the seed's evaluations (`evaluations_le_weight`,
`evaluations_part_le`). The root's node count, positive as the root is accepted, is at most
`proofs` and below `2^64 - 1`, so the records of the first `proofs` nodes of the tree win a game
(`saltedTreeRecordsWin`).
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

/-- **The reduction** for the adversary `A` at `proofs` proofs, size `size` and a part of the
records: the oracle reduction at the preparation's program, the aggregation tree extractor, for
`proofs` nodes, the records' bound and the part. -/
noncomputable abbrev aggregationReduction (G : SaltedGuest) (A : OracleProgram)
    (proofs size part : ℕ) : OracleProgram :=
  oracleReductionProgram A Prepare.preparationProgram (aggregationTree G).program proofs
    (recordsBound proofs size) part

/-- **The reduction's time** for the guest `G` at `callPrice` steps a call:
`(callPrice + 18) / (callPrice + 1)` steps a step of the adversary's (each of its calls costs it at
least `callPrice + 1` steps, and the reduction `17` more); the extraction time, the steps of the
preparation besides its calls' charges and of the extractor, the records writer and the records
checker, which make no calls, and `17` steps of the reduction's entry and finish; and `callPrice`
steps for each evaluation of checking the records, at most the records' bound and the seed's
evaluations, and for each of the preparation's calls, at most `preparationCallsBound size`. -/
def reductionTime (G : SaltedGuest) (callPrice time proofs size : ℕ) : ℕ :=
  (callPrice + 18) * time / (callPrice + 1) + extractionTime proofs size + 17 +
    callPrice * (recordsBound proofs size + seedEvaluations G + preparationCallsBound size)

/-! ## The games at Keccak-f -/

theorem won_keccak (G : SaltedGuest) (salt : Salt) (records : Records) :
    ((collisionGameFor G).Wins keccakF salt records.collisions ↔
        WinsCollision G salt records.collisions) ∧
      ((batchingGameFor G).Wins keccakF salt records.batchings ↔
        WinsBatching G salt records.batchings) ∧
      ((membershipGameFor G).Wins keccakF salt records.matrices ↔
        WinsMembership G salt records.matrices) := by
  obtain ⟨h1, h2, h3⟩ := saltedGamesWithAnswersAtKeccak G salt records
  exact ⟨h1, h2, h3⟩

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

/-- **Checking a game's part of the records takes at most checking the records.** -/
theorem evaluations_part_le (G : SaltedGuest) (r : Records) :
    (collisionGameFor G).evaluations r.collisions ≤ r.evaluations G ∧
      proofEvaluationsFor G r.proofs ≤ r.evaluations G ∧
      (batchingGameFor G).evaluations r.batchings ≤ r.evaluations G ∧
      (membershipGameFor G).evaluations r.matrices ≤ r.evaluations G := by
  obtain ⟨c, p, b, m⟩ := r
  have h := evaluations_parts G c p b m
  dsimp only [collisionGameFor, proofEvaluationsFor, batchingGameFor, membershipGameFor]
  omega

/-! ## The adversary's output -/

theorem adversaryOutput_decode {v : MachineValue} {output : AdversaryOutput}
    (h : decodeValue v = some output) :
    decodeValue (α := TreeOutput) v = some output.toTreeOutput ∧ output.size = v.size := by
  change (decodeValue (α := TreeOutput) v).map (fun o ↦ { o with size := v.size }) = some output at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ho, rfl⟩

/-! ## The event -/

/-- **A part of the records in the reduction's checked output**: where the reduction runs on the
salt's input against Keccak-f[1600] within `time` steps to a value read as the output, in `tR`
steps, and checking the output takes at most `time - tR` steps at `c` steps an evaluation, the
checked output in the game is that output. -/
theorem checkedOutput_part {R : OracleProgram} {game : Game} {G : SaltedGuest} {c : ℕ}
    {salt : Salt} {time tR : ℕ} {v : MachineValue} {output : game.Output}
    (hrun : OracleProgram.run R c keccakF time (encodeValue (salt, seedUnder G keccakF salt)) =
      some (v, tR))
    (hdec : decodeValue v = some output) (ht : tR + c * game.evaluations output ≤ time) :
    R.checkedOutputFor G game c keccakF salt time = some output := by
  unfold OracleProgram.checkedOutputFor
  dsimp only
  rw [hrun]
  simp only [Option.bind_eq_bind, Option.bind_some, hdec]
  simp only [guard, ht, ↓reduceIte]
  rfl

/-- **On the event, one of the four games is won** by the checked output of the reduction at that
game's part of the records, within the reduction's time: the proof-challenge game over Keccak's
halves, the others against Keccak-f[1600]. -/
theorem event_wins (G : SaltedGuest) (hG : G.Correct) (A : OracleProgram)
    {c time proofs size : ℕ} (hp : proofs < 2 ^ 64 - 2) (hs : size < 2 ^ 124)
    (salt : Salt)
    (hevent : ∃ output ∈ (A.outputFor G c keccakF salt time : Option AdversaryOutput),
      RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtractedFor G salt output) :
    let time' := reductionTime G c time proofs size
    (∃ r ∈ (aggregationReduction G A proofs size 0).checkedOutputFor G (collisionGameFor G) c
        keccakF salt time', (collisionGameFor G).Wins keccakF salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs size 1).pairOutputFor G (proofGameFor G) c
        keccakHalves salt time', WinsProofAt G keccakHalves salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs size 2).checkedOutputFor G (batchingGameFor G) c
        keccakF salt time', (batchingGameFor G).Wins keccakF salt r) ∨
      (∃ r ∈ (aggregationReduction G A proofs size 3).checkedOutputFor G (membershipGameFor G) c
        keccakF salt time', (membershipGameFor G).Wins keccakF salt r) := by
  intro time'
  obtain ⟨output, hout, hacc, haware, hcount, hsize, hnot⟩ := hevent
  -- The adversary's run.
  have hout' : (OracleProgram.outputFor A G c keccakF salt time : Option AdversaryOutput) =
      some output := hout
  unfold OracleProgram.outputFor at hout'
  obtain ⟨⟨res, tA⟩, hrun, hout'⟩ := Option.bind_eq_some_iff.mp hout'
  obtain ⟨u, hu, hdec⟩ := Option.bind_eq_some_iff.mp hout'
  have htA : tA ≤ time := by
    by_contra h
    simp [guard, h] at hu
  obtain ⟨ho, hsz⟩ := adversaryOutput_decode hdec
  have hres : res.size ≤ size := hsz ▸ hsize
  -- The tree.
  have hp1 : 0 < proofs := lt_of_lt_of_le hacc.1 hcount
  obtain ⟨hacc', hnh, hna⟩ := event_at_depth G salt output proofs hacc hnot haware
  have hT : (aggregationTree G).Extracts G :=
    saltedTreeExtractor_extracts G _ hG.knowledgeSound hG.decodesWithin
      (nodeExtractorOf_extracts G _ (acceptedWithin G))
  set distinct := (saltedTree G (seedOfSalt G.program salt) proofs
    output.toTreeOutput).take proofs
  have hext := hT (seedOfSalt G.program salt) proofs res output.toTreeOutput ho
  have hlen : distinct.length ≤ proofs := List.length_take_le _ _
  have hwd : (treeRecords (seedOfSalt G.program salt) output.toTreeOutput distinct).weight ≤
      recordsBound proofs size := by
    have := treeRecords_weight_le G hG salt ho proofs proofs
    unfold recordsBound
    nlinarith
  set records := treeRecords (seedOfSalt G.program salt) output.toTreeOutput distinct
  have hx : MachineValue.shift (oracleAdversaryIndex Prepare.preparationProgram
      (aggregationTree G).program) (encodeValue (salt, seedUnder G keccakF salt)) =
        encodeValue (salt, seedUnder G keccakF salt) :=
    DecodeFixed.fixed _ (decodeValue_encodeValue _)
  have hresfix : MachineValue.shift (oracleAdversaryIndex Prepare.preparationProgram
      (aggregationTree G).program) res = res :=
    DecodeFixed.fixed _ ho
  -- The preparation.
  obtain ⟨rr, rfl, hrs, hrc, hrp, hrl⟩ := raw_of_decode _ _ ho
  have hprep := Prepare.preparationPrice_le rr output.toTreeOutput ho hrs hrl
  have hcalls : Prepare.preparationCalls rr ≤ preparationCallsBound size := by
    have := Prepare.preparationCalls_le rr output.toTreeOutput ho hrs hrl
    unfold preparationCallsBound
    simp only [sz] at this
    omega
  have hx' := extraction_le G rr (proofs := proofs) hp1 (by omega) hres hs hprep
  have hev := evaluations_le_weight G records
  -- The reduction at a part, run.
  have hpart : ∀ (part : ℕ) {α : Type} [MachineDecoding α] (sel : α) (evals : ℕ),
      evals ≤ records.evaluations G →
      (∀ fs, decodeValue (α := Records) (.constructor 0 fs) = some records →
        ∃ v, fs[part]? = some v ∧ decodeValue v = some sel) →
      ∃ v tR, OracleProgram.run (aggregationReduction G A proofs size part) c keccakF time'
          (encodeValue (salt, seedUnder G keccakF salt)) = some (v, tR) ∧
        decodeValue v = some sel ∧ tR + c * evals ≤ time' := by
    intro part α _ sel evals hsel hfield
    obtain ⟨fs, hfs, hfin⟩ := finish_records (T := aggregationTree G) (part := part)
      (callPrice := c) A ho hrs hrc hrp hrl hext hlen hwd
    obtain ⟨v, hv, hdv⟩ := hfield fs hfs
    obtain ⟨cF, hfinv, hcF⟩ := hfin v hv
    obtain ⟨tR, hineq, hrunR⟩ := forward_run A Prepare.preparationProgram
      (aggregationTree G).program proofs (recordsBound proofs size) part c keccakF hx hrun
      (by rw [hresfix]; exact hfinv)
    have hcF' : cF + 9 ≤ extractionTime proofs size + c * preparationCallsBound size := by
      have hm : c * Prepare.preparationCalls rr ≤ c * preparationCallsBound size :=
        Nat.mul_le_mul_left _ hcalls
      have : cF ≤ Prepare.preparationPrice rr + c * Prepare.preparationCalls rr +
          saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20)
          proofs (encodeValue rr).size + writerBudget proofs +
          checkerBudget (recordsBound proofs size) + 31 := hcF
      omega
    have hF : tR ≤ (c + 18) * time / (c + 1) + cF + 26 := by
      have h1 : (c + 1) * tR ≤ (c + 18) * time + (c + 1) * (cF + 26) := by
        have : (c + 18) * tA ≤ (c + 18) * time := Nat.mul_le_mul_left _ htA
        simp only at hineq
        omega
      have h2 : (c + 1) * (tR - (cF + 26)) ≤ (c + 18) * time := by
        rw [Nat.mul_sub]
        omega
      have h3 : tR - (cF + 26) ≤ (c + 18) * time / (c + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos c)).mpr (by rw [Nat.mul_comm]; exact h2)
      omega
    have hchk : c * evals + c * preparationCallsBound size ≤
        c * (recordsBound proofs size + seedEvaluations G + preparationCallsBound size) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have hT : tR + c * evals ≤ time' := by
      show _ ≤ reductionTime G c time proofs size
      unfold reductionTime
      omega
    exact ⟨v, tR, hrunR _ (by omega), hdv, hT⟩
  obtain ⟨e0, e1, e2, e3⟩ := evaluations_part_le G records
  have hdecs : ∀ fs, decodeValue (α := Records) (.constructor 0 fs) = some records →
      ∃ vc vp vb vm, fs = [vc, vp, vb, vm] ∧ decodeValue vc = some records.collisions ∧
        decodeValue vp = some records.proofs ∧ decodeValue vb = some records.batchings ∧
        decodeValue vm = some records.matrices := by
    intro fs h
    obtain ⟨vc, vp, vb, vm, he, h1, h2, h3, h4⟩ := records_decode_inv h
    cases he
    exact ⟨vc, vp, vb, vm, rfl, h1, h2, h3, h4⟩
  obtain ⟨v0, t0, hr0, hd0, ht0⟩ := hpart 0 records.collisions _ e0 fun fs h ↦ by
    obtain ⟨vc, -, -, -, rfl, h1, -⟩ := hdecs fs h; exact ⟨vc, rfl, h1⟩
  obtain ⟨v1, t1, hr1, hd1, ht1⟩ := hpart 1 records.proofs _ e1 fun fs h ↦ by
    obtain ⟨-, vp, -, -, rfl, -, h2, -⟩ := hdecs fs h; exact ⟨vp, rfl, h2⟩
  obtain ⟨v2, t2, hr2, hd2, ht2⟩ := hpart 2 records.batchings _ e2 fun fs h ↦ by
    obtain ⟨-, -, vb, -, rfl, -, -, h3, -⟩ := hdecs fs h; exact ⟨vb, rfl, h3⟩
  obtain ⟨v3, t3, hr3, hd3, ht3⟩ := hpart 3 records.matrices _ e3 fun fs h ↦ by
    obtain ⟨-, -, -, vm, rfl, -, -, -, h4⟩ := hdecs fs h; exact ⟨vm, rfl, h4⟩
  -- The games.
  have hwin := saltedTreeRecordsWin G hG.knowledgeSound salt proofs output.toTreeOutput
    hcount (by omega) hacc' hnh hna
  obtain ⟨k1, k3, k4⟩ := won_keccak G salt records
  rcases hwin with h | h | h | h
  · exact Or.inl ⟨_, checkedOutput_part (game := collisionGameFor G) hr0 hd0 ht0, k1.mpr h⟩
  · exact Or.inr (Or.inl ⟨_, pairOutputFor_of_run (game := proofGameFor G) hr1 hd1 ht1,
      winsProofAt_of_winsProof G salt _ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, checkedOutput_part (game := batchingGameFor G) hr2 hd2 ht2,
      k3.mpr h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, checkedOutput_part (game := membershipGameFor G) hr3 hd3
      ht3, k4.mpr h⟩))

end

end Recursion.Bounded

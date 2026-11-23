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

The reduction for an adversary `A`, a number of proofs and a size (`aggregationReduction`) is the
oracle reduction at the aggregation tree extractor (the salted tree extractor at the node extractor
of the guest, the guest decoder's bound `decoderBound` and `2^20` claims), at depth `proofs` and the
records' bound `recordsBound proofs size`.

**`event_wins`**: on a salt where the adversary's output within `time` steps against Keccak-f[1600]
has an accepted root, is aware, its tree has at most `proofs < 2^92` distinct nodes, its size is at
most `size < 2^124` and the extracted witnesses are not valid, the reduction's checked output within
`reductionTime time proofs size` steps wins one of the four games against Keccak-f[1600]. The
reduction forwards the adversary's run (`forward_run`), then finishes on its output within the
extraction time (`finish_records`, `extraction_le`); the records it outputs weigh at most the
records' bound (`treeRecords_weight_le`), and checking them takes at most their weight and the
seed's `2^33` evaluations (`evaluations_le_weight`, `seedEvaluations_le`).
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
records: the oracle reduction at the aggregation tree extractor, the depth `proofs`, the records'
bound and the part. -/
noncomputable abbrev aggregationReduction (G : SaltedGuest) (A : OracleProgram)
    (proofs size part : ℕ) : OracleProgram :=
  oracleReductionProgram A (aggregationTree G).program proofs (recordsBound proofs size) part

/-- **The reduction's time** at `callPrice` steps a call: `(callPrice + 18) / (callPrice + 1)`
steps a step of the adversary's (each of its calls costs it at least `callPrice + 1` steps, and the
reduction `17` more); the extraction time, the steps of the extractor, the records writer and the
records checker, which make no calls; and `callPrice` steps for each evaluation of checking the
records, within the records' bound and `2^34` for the seed and the constant steps of the
reduction. -/
def reductionTime (callPrice time proofs size : ℕ) : ℕ :=
  (callPrice + 18) * time / (callPrice + 1) + extractionTime proofs size +
    callPrice * (recordsBound proofs size + 2 ^ 34)

/-! ## The games at Keccak-f -/

theorem won_keccak (G : SaltedGuest) (salt : Salt) (records : Records) :
    (Game.collision.WonFor G keccakF salt records ↔ WinsCollision G salt records.collisions) ∧
      (Game.badProofChallenge.WonFor G keccakF salt records ↔ WinsProof G salt records.proofs) ∧
      (Game.badBatchingChallenge.WonFor G keccakF salt records ↔
        WinsBatching G salt records.batchings) ∧
      (Game.badMembershipChallenge.WonFor G keccakF salt records ↔
        WinsMembership G salt records.matrices) := by
  obtain ⟨h1, h2, h3, h4⟩ := saltedGamesWithAnswersAtKeccak G salt records
  exact ⟨h1, h4, h2, h3⟩

/-! ## The seed's evaluations -/

theorem length_K_toBytes (k : K) : k.toBytes.length = 8 := by simp [K.toBytes]

theorem seedEvaluations_le (G : SaltedGuest) : seedEvaluations G ≤ 2 ^ 33 := by
  have h9 : Verifier.versionTag.length = 9 := by
    simp [Verifier.versionTag]
    decide +kernel
  have hb := log2_bytecode_le G
  have hlen : G.bytecode.length < 2 ^ 35 := by
    have hpos : G.bytecode.length ≠ 0 ∨ G.bytecode.length = 0 := by omega
    rcases hpos with hpos | hpos
    · exact (Nat.log2_lt hpos).mp (by omega)
    · omega
  have hiv : (ivInput G.program).length = 9 + 8 * G.bytecode.length := by
    simp only [ivInput, List.length_append, h9, List.length_flatMap, length_K_toBytes,
      List.map_const', List.sum_replicate, smul_eq_mul, SaltedGuest.bytecode]
    ring
  unfold seedEvaluations keccakBlocks
  omega

/-! ## The adversary's output -/

theorem adversaryOutput_decode {v : MachineValue} {output : AdversaryOutput}
    (h : decodeValue v = some output) :
    decodeValue (α := TreeOutput) v = some output.toTreeOutput ∧ output.size = v.size := by
  change (decodeValue (α := TreeOutput) v).map (fun o ↦ { o with size := v.size }) = some output at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ho, rfl⟩

/-! ## The event -/

/-- **On the event, the reduction's checked records win a game against Keccak-f[1600]** within the
reduction's time. -/
theorem event_wins (G : SaltedGuest) (hG : G.Correct) (A : OracleProgram)
    {time proofs size : ℕ} (hp : proofs < 2 ^ 92) (hs : size < 2 ^ 124) (salt : Salt)
    (hevent : ∃ output ∈ (A.outputFor G keccakF salt time : Option AdversaryOutput),
      RootAcceptedFor G salt output ∧ AwareFor G salt output ∧
        proofCountFor G salt output ≤ proofs ∧ output.size ≤ size ∧ ¬ WitnessesExtractedFor G salt output) :
    let R := aggregationReduction G A proofs size
    let time' := reductionTime time proofs size
    (∃ r ∈ R.checkedOutputFor G keccakF salt time', Game.collision.WonFor G keccakF salt r) ∨
      (∃ r ∈ R.checkedOutputFor G keccakF salt time',
        Game.badProofChallenge.WonFor G keccakF salt r) ∨
      (∃ r ∈ R.checkedOutputFor G keccakF salt time',
        Game.badBatchingChallenge.WonFor G keccakF salt r) ∨
      (∃ r ∈ R.checkedOutputFor G keccakF salt time',
        Game.badMembershipChallenge.WonFor G keccakF salt r) := by
  intro R time'
  obtain ⟨output, hout, hacc, haware, hcount, hsize, hnot⟩ := hevent
  -- The adversary's run.
  have hout' : (OracleProgram.outputFor A G keccakF salt time : Option AdversaryOutput) =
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
  obtain ⟨hacc', hnh, hna, hn⟩ := event_at_depth G salt output proofs hacc hnot haware hcount
  have hT : (aggregationTree G).Extracts G :=
    saltedTreeExtractor_extracts G _ hG.knowledgeSound hG.decodesWithin
      (nodeExtractorOf_extracts G _ (acceptedWithin G))
  have hw : ∀ distinct, DistinctNodes (saltedTree G (seedOfSalt G.program salt) proofs
      output.toTreeOutput) distinct →
      (treeRecords output.toTreeOutput distinct).weight ≤ recordsBound proofs size := by
    intro distinct hdist
    have hlen : distinct.length ≤ proofs := by
      obtain ⟨l, hl, hln⟩ := hn
      rw [length_eq_of_distinctNodes hdist hl]
      exact hln
    have := treeRecords_weight_le G hG salt ho proofs hdist hlen
    unfold recordsBound
    omega
  obtain ⟨distinct, r, c, hdist, hfin, hdr, hc⟩ := finish_records hT A ho hn hw
  -- The reduction's run.
  have hx : MachineValue.shift (oracleAdversaryIndex (aggregationTree G).program)
      (encodeValue (salt, seedUnder G keccakF salt)) = encodeValue (salt, seedUnder G keccakF salt) :=
    DecodeFixed.fixed _ (decodeValue_encodeValue _)
  have hresfix : MachineValue.shift (oracleAdversaryIndex (aggregationTree G).program) res = res :=
    DecodeFixed.fixed _ ho
  obtain ⟨tR, hineq, hrunR⟩ := forward_run A (aggregationTree G).program proofs
    (recordsBound proofs size) keccakF hx hrun (by rw [hresfix]; exact hfin)
  have hx' := extraction_le G hp hres hs
  have hc' : c + 12 ≤ extractionTime proofs size := by
    have : c ≤ saltedTreeBudget G (nodeExtractorOf G acceptedProofSize) decoderBound (2 ^ 20)
        proofs proofs res.size + writerBudget proofs + checkerBudget (recordsBound proofs size) +
        20 := hc
    omega
  have hev := evaluations_le_weight G (treeRecords output.toTreeOutput distinct)
  have hse := seedEvaluations_le G
  have hwd := hw distinct hdist
  have htR : tR + (treeRecords output.toTreeOutput distinct).evaluations G ≤ time' := by
    have h19 : 19 * tA / 2 ≤ 19 * time / 2 := Nat.div_le_div_right (by omega)
    show _ ≤ reductionTime time proofs size
    unfold reductionTime
    omega
  have hrec : (treeRecords output.toTreeOutput distinct) ∈
      R.checkedOutputFor G keccakF salt time' := by
    show OracleProgram.checkedOutputFor (aggregationReduction G A proofs size) G keccakF salt
      (reductionTime time proofs size) = some _
    unfold OracleProgram.checkedOutputFor
    dsimp only
    rw [hrunR _ (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, hdr]
    have htR' : tR + (treeRecords output.toTreeOutput distinct).evaluations G ≤
        reductionTime time proofs size := htR
    simp only [guard, htR', ↓reduceIte]
    rfl
  -- The games.
  have hwin := saltedTreeRecordsWin G hG.knowledgeSound salt proofs output.toTreeOutput hacc'
    hnh hna distinct hdist
  obtain ⟨k1, k2, k3, k4⟩ := won_keccak G salt (treeRecords output.toTreeOutput distinct)
  rcases hwin with h | h | h | h
  · exact Or.inl ⟨_, hrec, k1.mpr h⟩
  · exact Or.inr (Or.inl ⟨_, hrec, k2.mpr h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, hrec, k3.mpr h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, hrec, k4.mpr h⟩))

end

end Recursion.Bounded

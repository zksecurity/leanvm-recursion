/-
  Recursion.SecondDigest.Facts

  The verifier with a second public digest has the facts of a seeded verifier: its program is its
  front then the WHIR opening, its doom after the stack's root and inside the opening, and a stack
  that satisfies the relation for the first digest and holds the second runs to a valid execution
  for the two digests.
-/

module

public import Recursion.Extractor.Facts
public import Recursion.SecondDigest.Theorem
public import RecursionStatement.SecondDigest.Seeded

/-!
# The facts of the verifier with a second public digest

`secondDigestFacts prog input`: `seededSecondDigest prog input` has the facts the statement about
one proof uses (`SeededVerifier.Facts`), with the certificate `leanVmCert₂` and the relation
`M3Holds … input.first q ∧ StackHoldsSecondDigest prog s input.second q`.

* `verifyExecutionClaims₂_eq_front`: the verifier is `openingFront` at the phase for two digests,
  then the WHIR opening at the batched claim.
* `noQuery_publicInputPhase₂`: the phase for two digests opens no column.
* `rootPost_commitPost₂`: the root's postcondition at that relation is `CommitPost₂`.
* `cert₂_D_opening`: inside the WHIR opening the certificate's doom is a proposition fixed by the
  front and the doom of leanVM's WHIR specification, as leanVM's (`cert_D_opening`), through the
  phases of `leanVmSpec₂`.
* `holdsSecondDigest_of_stack`: the execution of a stack whose memory cells `2` and `3` hold the
  second digest's limbs holds the second digest in memory words `2` and `3`, the memory image being
  read off the stack's memory columns (leanVM's `cell_memCol`).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-! ## The program -/

/-- **The verifier with a second public digest is `openingFront` at the phase for two digests**,
then the WHIR opening at the batched claim. -/
theorem verifyExecutionClaims₂_eq_front (bytecode : List K) (publicInput second : Digest) :
    verifyExecutionClaims₂ computedBytecodeValue bytecode publicInput second =
      (openingFront bytecode (publicInputPhase₂ · publicInput second)).bind fun x ↦
        verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
          (Doom.batchedW x.2.1 x.2.2) := by
  unfold verifyExecutionClaims₂ openingFront
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind, Whir.Sound.verifyStackedOpening_eq]
  rfl

/-- **The phase for two digests opens no column.** -/
theorem noQuery_publicInputPhase₂ (layout : Layout) (publicInput second : Digest) :
    NoQuery (publicInputPhase₂ layout publicInput second) := by
  rw [publicInputPhase₂_eq]
  exact (noQuery_require _).bindM fun _ ↦ noQuery_sampleChallenge.bindM fun _ ↦ .ret _

variable (prog : LeanIsaProgram) (input : PublicInput₂)

/-! ## The doom after the stack's root -/

/-- **The root's postcondition at the relation for two digests is `CommitPost₂`.** -/
theorem rootPost_commitPost₂ {a : Layout × ℕ} {h : List Ev}
    (hp : RootPost prog (fun s q ↦ M3Holds (leanIsaInstance prog s) input.first q ∧
      StackHoldsSecondDigest prog s input.second q) a h) :
    CommitPost₂ prog input a () h := by
  obtain ⟨⟨s, W₀, hs, hW, hq⟩, hshape⟩ := hp
  exact ⟨⟨s, W₀, hs, hW, fun q hc hsec hM ↦ hq q hc ⟨hM, hsec⟩⟩, hshape⟩

/-! ## The doom inside the opening -/

/-- **The doom inside the opening of the verifier with a second public digest.** Along a history
`pf` up to the batching challenge, there is a proposition `Fz` such that, at every history
`pf ++ l` inside the WHIR opening, the certificate's doom is `Fz` and the doom of leanVM's WHIR
specification at the deployed codes. -/
theorem cert₂_D_opening {pf : List Ev} {x : (Layout × ℕ) × List StackClaim × E}
    (hx : (openingFront (bytecodeWords prog) (publicInputPhase₂ · (publicInputDigest input.first)
      (publicInputDigest input.second))).after pf = some (.ret x)) :
    ∃ (Fz : Prop) (level : Whir.Level) (rest : List Whir.Level)
      (hc : Whir.ladder x.1.1.stackLog x.1.2 = some (level :: rest))
      (hℓ : level.fold = laneBits) (hμ : laneBits ≤ x.1.1.stackLog)
      (hκ₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).κ = x.1.1.stackLog - laneBits)
      (hR₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).R = x.1.2)
      (hw : IsMultiaffine x.1.1.stackLog (Doom.batchedW x.2.1 x.2.2))
      (hA : LadderArith x.1.1.stackLog (Params.deployedCodes x.1.1.stackLog x.1.2) 0 0
        (level :: rest))
      (hε : whirEps (Params.deployedCodes x.1.1.stackLog x.1.2) (level :: rest) ≤ εLean),
      ∀ l, l ≠ [] →
        (verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
          (Doom.batchedW x.2.1 x.2.2)).retSplit l = none →
        ((leanVmCert₂ prog input).D (pf ++ l) ↔
          Fz ∧ (whirSpec (εmax := εLean) (t := Doom.batchedT x.2.1 x.2.2) hc hℓ hμ hκ₀ hR₀ hw hA
            hε 0).D pf l) := by
  -- The phases of the run.
  have hx' := hx
  simp only [openingFront, bind_eq, pure_eq] at hx'
  obtain ⟨⟨layout, R⟩, la, n1, rfl, hla, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨_, lc, n2, rfl, hlc, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨bus, lb, n3, rfl, hlb, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨cl, lt, n4, rfl, hlt, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨pc, lp, n5, rfl, hlp, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨⟨kc, kp, ks⟩, lk, n6, rfl, hlk, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨⟨rt, rw⟩, lr, n7, rfl, hlr, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨ρ, ls, n8, rfl, hls, hx'⟩ := after_bind_eq_ret _ _ _ hx'
  obtain ⟨rfl, rfl⟩ := ret_after_ret hx'
  -- The announced value is good, and every case split takes its live branch.
  obtain ⟨s, hg⟩ := good_of_readSizes prog hla
  have hex : ∃ s, Good prog (layout, R) s := ⟨s, hg⟩
  set s' := hex.choose with hs'
  have hg' : Good prog (layout, R) s' := hex.choose_spec
  obtain ⟨hlay, -, hadm, -⟩ := hg'
  dsimp only at hlay hadm
  have hw' : Whir.Admissible (verifierLayout prog s').stackLog R := hlay ▸ hadm
  rw [hlay] at hlc hlb hlt hlp hlk
  have hbt : ((verifyBusBalance computedBytecodeValue (verifierLayout prog s')).bind
      (tablePhaseClaims (verifierLayout prog s'))).after (lb ++ lt) = some (.ret cl) := by
    rw [after_bind_append _ hlb]; exact hlt
  have h545 : cl.length ≤ 545 := retOK_busTable _ _ _ hbt
  have h6 : pc.length ≤ 6 := retOK_publicInputPhase₂ _ _ _ _ _ hlp
  have h552 : kc.length ≤ 552 := by
    have := retOK_keccakPhase _ (cl ++ pc) _ _ hlk
    simp only [List.length_append] at this
    omega
  have hqm := ringSwitch_ret_multilinear (verifierLayout prog s') kp ks lr (rt, rw) hlr
  have hcl := openingClaims_multiaffine (verifierLayout prog s') (rt, rw) kc hqm
  have hex2 := Whir.Complete.exists_ladder hw'
  have hc := hex2.choose_spec.choose_spec.1
  have hd := Whir.Params.deployed_spec_hyps hw' hc
  rw [hlay]
  refine ⟨?Fz, _, _, hc, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
    isMultiaffine_batched _ hcl ρ, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2, fun l hl hs ↦ ?_⟩
  swap
  simp only [List.append_nil] at hx
  simp only [List.append_nil, List.append_assoc]
  -- The verifier has not returned along `pf ++ l`.
  have hs0 : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).retSplit
        (la ++ (lc ++ (lb ++ (lt ++ (lp ++ (lk ++ (lr ++ (ls ++ l)))))))) = none := by
    rw [verifyExecutionClaims₂_eq_front]
    rcases h : ((openingFront (bytecodeWords prog) (publicInputPhase₂ · (publicInputDigest input.first)
        (publicInputDigest input.second))).bind _).retSplit
        (la ++ (lc ++ (lb ++ (lt ++ (lp ++ (lk ++ (lr ++ (ls ++ l)))))))) with _ | ⟨b, m₁, m₂⟩
    · rfl
    · obtain ⟨a, l₁, n₁, h1, h2, -⟩ := retSplit_bind_eq_some h
      have h0 := retSplit_of_after _ _ l hx
      simp only [List.append_assoc] at h0
      simp only [h0, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -, h3⟩ := h1
      rw [← h3, hlay] at h2
      rw [hs] at h2
      cases h2
  rw [show (leanVmCert₂ prog input).D = (leanVmSpec₂ prog input).D [] from
    Spec.toCert_D (leanVmSpec₂ prog input), leanVmSpec₂, Spec.congr_D]
  refine (Spec.bindD_none hs0).trans ?_
  rw [veSpec₂]
  refine (bind'_D_after hla (by simp [hl])).trans ?_
  simp only [List.nil_append, bodySpec₂, hex, ↓reduceDIte, Spec.congr_D]
  rw [realSpec₂]
  refine (bind'_D_after hlc (by simp [hl])).trans ?_
  simp only [restSpec₂, Spec.congr_D]
  rw [← List.append_assoc lb lt]
  refine (bind'_D_after hbt (by simp [hl])).trans ?_
  simp only [h545, ↓reduceDIte, mono_D]
  refine exPre_D_iff _ _ _ _ fun hC ↦ ?_
  have hout := hC.choose_spec.1.1
  simp only [pubPartAt₂, hout, ↓reduceDIte, mono_D]
  refine (bind'_D_after hlp (by simp [hl])).trans ?_
  simp only [h6, ↓reduceDIte, mono_D]
  simp only [keccakPart₂]
  refine (bind'_D_after hlk (by simp [hl])).trans ?_
  simp only [h552, ↓reduceDIte, mono_D]
  simp only [ringPart]
  refine (bind'_D_after hlr (by simp [hl])).trans ?_
  simp only [stackedPart]
  split
  · simp only [mono_D, stackedGen, stackedSpec, anyT, Spec.congr_D]
    refine (bind'_D_after hls hl).trans ?_
    simp only [List.append_assoc]
    exact Iff.rfl
  · rename_i hq'
    exact absurd hqm hq'

/-! ## The execution of a stack that holds the second digest -/

/-- **The execution of a stack that holds the second digest holds it**: a stack whose memory
columns hold the second digest's limbs at cells `2` and `3` runs, if at all, to an execution whose
memory words `2` and `3` are the second digest's words. -/
theorem holdsSecondDigest_of_stack {s : Sizes} {q : Column (leanIsaμ prog s)}
    (hs : s.Admissible prog) (hsec : StackHoldsSecondDigest prog s input.second q)
    {t : Execution prog}
    (ht : Extraction.candidateExecution prog input.first (verifierLayout prog s)
      (q.values : Vector K (2 ^ _)) = some t) :
    HoldsSecondDigest input.second t := by
  unfold Extraction.candidateExecution Extraction.candidateExecutionIn Extraction.haltingRunIn at ht
  obtain ⟨ht1, -⟩ := Option.filter_eq_some_iff.1 ht
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 ht1
  have hl0 := hsec (0, input.second.lanes 0, input.second.lanes 2) (by simp [secondLines])
  have hl1 := hsec (1, input.second.lanes 1, input.second.lanes 3) (by simp [secondLines])
  have hl2 := hsec (2, 0, 0) (by simp [secondLines])
  simp only at hl0 hl1 hl2
  have h3 : 3 < 2 ^ s.logMem := (Vector.getElem?_eq_some_iff.1 hl0.2).1
  have h64 : (verifierLayout prog s).logMemory < 64 := by
    have : (verifierLayout prog s).logMemory = s.logMem := rfl
    have h2 := hs.2.1
    unfold maxLogMem at h2
    omega
  have hκ : (verifierLayout prog s).logMemory = s.logMem := rfl
  have hcell : ∀ (j : Fin 3) (c i : ℕ), c = j → ∀ (hi : i < 2 ^ s.logMem) (v : K),
      ((leanIsaInstance prog s).column q (memCol j.castSucc)).values[i]? = some v →
      q.values.getD (((verifierLayout prog s).placement c).index + i) 0 = v := by
    rintro j c i rfl hi v hv
    have hc := cell_memCol (prog := prog) s q j.castSucc ⟨i, hi⟩
    rw [← (Vector.getElem?_eq_some_iff.1 hv).2]
    exact hc.symm
  refine ⟨?_, ?_⟩
  · rw [show addressOfIndex 2 = addressOfIndex
        ((⟨2, by rw [hκ]; omega⟩ : Fin (2 ^ (verifierLayout prog s).logMemory)) : ℕ) from rfl,
      MemoryImage.read_gpow h64]
    simp only [Extraction.memoryImage, PublicInput.word0]
    rw [hcell 0 memory0 2 rfl (by omega) _ hl0.1, hcell 1 memory1 2 rfl (by omega) _ hl1.1,
      hcell 2 memory2 2 rfl (by omega) _ hl2.1]
  · rw [show addressOfIndex 3 = addressOfIndex
        ((⟨3, by rw [hκ]; omega⟩ : Fin (2 ^ (verifierLayout prog s).logMemory)) : ℕ) from rfl,
      MemoryImage.read_gpow h64]
    simp only [Extraction.memoryImage, PublicInput.word1]
    rw [hcell 0 memory0 3 rfl (by omega) _ hl0.2, hcell 1 memory1 3 rfl (by omega) _ hl1.2,
      hcell 2 memory2 3 rfl (by omega) _ hl2.2]

/-! ## The extractor's test -/

theorem read_addressOfIndex_of_lt {κ : ℕ} (hκ : κ < 64) (memory : MemoryImage κ) {i : ℕ}
    (hi : i < 2 ^ κ) : memory.read (addressOfIndex i) = some (memory ⟨i, hi⟩) := by
  rw [MemoryImage.read, (gLog?_spec (i := ⟨i, hi⟩) hκ).2 rfl, Option.map_some]

/-- **The test is the second digest held**, for a memory of fewer than `2^64` words. -/
theorem holdsSecondDigest_iff (second : PublicInput) (t : Execution prog)
    (hκ : t.logMemorySize < 64) :
    holdsSecondDigest second t = true ↔ HoldsSecondDigest second t := by
  unfold holdsSecondDigest HoldsSecondDigest
  split
  · next h =>
    rw [read_addressOfIndex_of_lt hκ t.memory (by omega : 2 < 2 ^ t.logMemorySize),
      read_addressOfIndex_of_lt hκ t.memory (by omega : 3 < 2 ^ t.logMemorySize)]
    simp
  · next h =>
    have hnone : t.memory.read (addressOfIndex 3) = none := by
      rw [MemoryImage.read, gLog?_eq_none_iff.2 fun i hi ↦ ?_, Option.map_none]
      have hlt : i.val < 2 ^ t.logMemorySize := i.isLt
      have h63 : 2 ^ t.logMemorySize ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Halting.lane_gpow_inj (i := 3) (j := i.val) (by norm_num) (by omega)
        (congrArg K.lane hi)
      omega
    simp [hnone]

/-! ## The facts -/

/-- **The verifier with a second public digest has the facts**: the certificate `leanVmCert₂`, the
relation for the first digest together with the second digest in cells `2` and `3`. -/
noncomputable instance secondDigestFacts : (seededSecondDigest prog input).Facts where
  cert := leanVmCert₂ prog input
  cert_D _ := Iff.rfl
  rel s q := M3Holds (leanIsaInstance prog s) input.first q ∧
    StackHoldsSecondDigest prog s input.second q
  program_eq := by
    show programOf₂ prog input = _
    rw [programOf₂, leanVmProgram₂_eq, verifyExecutionClaims₂_eq_front]
  noQuery_phase _ := noQuery_publicInputPhase₂ _ _ _
  doom_root hl hg hce hpost := by
    show (leanVmCert₂ prog input).D _
    rw [show (leanVmCert₂ prog input).D = (leanVmSpec₂ prog input).D [] from
      Spec.toCert_D (leanVmSpec₂ prog input)]
    exact leanVmSpec₂_D_commit prog input hl hg hce (rootPost_commitPost₂ prog input hpost)
  doom_opening hx := cert₂_D_opening prog input hx
  valid_of_rel hs h := by
    obtain ⟨t, ht, hv⟩ := Halting.candidateExecution_of_extracted hs h.1
    exact ⟨t, ht, hv, holdsSecondDigest_of_stack prog input hs h.2 ht⟩
  holds_of_valid hv := (holdsSecondDigest_iff prog _ _ (by
    have := hv.1.1.2.1; unfold maxLogMem at this; omega)).2 hv.2

end
end Recursion.SecondDigest

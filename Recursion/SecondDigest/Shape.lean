/-
  Recursion.SecondDigest.Shape

  The shape of a proof the verifier with a second public digest accepts, deferring or not: a stream
  of at most `8192` scalars and at most `wireMaxPhases` phases of openings within the wire bounds.
-/

module

public import LeanVM.SecondDigest.Claims
public import LeanVM.Guest.Child.Reads
public import LeanVM.Wire.HonestShape

/-!
# The shape of an accepted proof

A run accepts a proof only when it has consumed the whole proof (`runProofWithHash`: the stream
and the openings left are empty), and a phase of openings is consumed only when it has one opening
per queried position, each at its position, with a leaf of the commitment's width and a path of its
height (`openPhaseWithHash`). So the shape of an accepted proof is bounded by what the program's
runs read, and nothing in it is unread.

* **The stream.** leanVM's read calculus (`LeanVM.Guest.Child.Reads`) bounds the scalars a run
  consumes: at most `childReads ≤ 8192` scalars (`reads_verifyExecutionClaims₂`).
* **The openings.** leanVM's wire calculus (`LeanVM.Wire.Wired`) bounds the openings: at most
  `wireMaxPhases = 8` phases, each of at most `wireMaxQueries = 256` positions below `2^height`,
  of height at most `wireMaxHeight = 32` and width at most `wireMaxLeafWords = 64`
  (`wired_verifyExecutionClaims₂`, `run_wired`).
* **`verifier₂_shape`, `deferred₂_shape`**: both verifiers with a second public digest accept only
  proofs of the accepted shape (`AcceptedShape`), over any hash and permutation.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Child LeanVM.Wire

@[expose] public section

/-! ## The scalars a run reads -/

/-- The public-input phase for two digests reads nothing: a check and one challenge. -/
theorem reads_publicInputPhase₂ (layout : Layout) (publicInput second : Digest) :
    Reads (SecondDigest.publicInputPhase₂ layout publicInput second) 0 fun cl ↦ ClaimsShort cl := by
  rw [SecondDigest.publicInputPhase₂_eq]
  refine Reads.seq (Reads.require (n := 0) _) (fun _ _ ↦
    Reads.seq Reads.sampleE (fun _ _ ↦ ?_) (by omega)) (by omega)
  intro c hc hcol
  exfalso
  have hbase : ∀ x ∈ keccakOutputColumns, 6 ≤ x := by
    intro x hx
    simp only [keccakOutputColumns, List.mem_map] at hx
    obtain ⟨_, -, rfl⟩ := hx
    have : 6 ≤ globalColumnBases.getD opKeccak 0 := by decide
    omega
  have hmem : c.column < 3 := by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      simp only [EndToEnd.Front.pubClaims, List.getElem_zipWith]
      have hi' : i < 3 := by simp [EndToEnd.Front.pubClaims] at hi; omega
      interval_cases i <;> simp [memory0, memory1, memory2]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      simp only [SecondDigest.secondClaims, List.getElem_zipWith]
      have hi' : i < 3 := by simp [SecondDigest.secondClaims] at hi; omega
      interval_cases i <;> simp [memory0, memory1, memory2]
  have := hbase _ hcol
  omega

/-- **The reads of `verify_execution` with a second public digest**: leanVM's `childReads`, for an
evaluation of the fixed polynomial that reads nothing. -/
theorem reads_verifyExecutionClaims₂ {ev : List K → List E → VerifierProgram E}
    (hev : ReadsNothing ev) (bytecode : List K) (publicInput second : Digest) :
    Reads (SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second) childReads
      fun _ ↦ True := by
  unfold childReads
  refine Reads.seq (reads_readSizes bytecode) (fun p hp ↦ ?_) (by omega)
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hl, -, -, -, -⟩ := hp
  refine Reads.seq (reads_commitStack _ _)
    (fun _ _ ↦ Reads.seq (reads_verifyBusBalance_le hev hl) (fun bus hbus ↦ Reads.seq
      (reads_tablePhase hl bus hbus) (fun claims hcl ↦ Reads.seq
        (reads_publicInputPhase₂ layout publicInput second) (fun publicClaims hpc ↦
          Reads.seq (reads_keccakPhase layout _ ?_) (fun r _ ↦ ?_) ?_) ?_) ?_) ?_) ?_
  · intro c hc hcol
    rcases List.mem_append.mp hc with hc | hc
    · exact hcl c hc hcol
    · exact hpc c hc hcol
  · obtain ⟨claims', keccakPoint, keccakSlices⟩ := r
    refine Reads.seq (reads_ringSwitch keccakPoint keccakSlices) (fun r _ ↦ ?_) ?_
    · obtain ⟨ringTarget, ringWeight⟩ := r
      exact reads_verifyStackedOpening _ _ _ whirReadsBound fun levels h ↦
        ladder_reads _ _ levels h
    · omega
  all_goals omega

/-- The computed evaluation of the fixed polynomial reads nothing. -/
theorem readsNothing_computed : ReadsNothing computedBytecodeValue := fun _ _ ↦ trivial

/-! ## The openings a run consumes -/

/-- The public-input phase for two digests commits and opens nothing. -/
theorem noOpen_publicInputPhase₂ (layout : Layout) (publicInput second : Digest) :
    NoOpen (SecondDigest.publicInputPhase₂ layout publicInput second) := by
  rw [SecondDigest.publicInputPhase₂_eq]
  exact NoOpen.bind (noOpen_require _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ noOpen_ret _

/-- The bus balance commits and opens nothing, for an evaluation of the fixed polynomial that
commits and opens nothing. -/
theorem noOpen_verifyBusBalance' {ev : List K → List E → VerifierProgram E}
    (hev : ∀ words point, NoOpen (ev words point)) (layout : Layout) :
    NoOpen (verifyBusBalance ev layout) := by
  unfold verifyBusBalance
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_sampleN _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ ?_
  refine NoOpen.bind (noOpen_verifyGkr _) fun x ↦ ?_
  obtain ⟨countRoot, point, treeValues⟩ := x
  refine NoOpen.bind (noOpen_require _) fun _ ↦ NoOpen.bind (noOpen_readN _) fun _ ↦ ?_
  refine NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind noOpen_readE fun _ ↦ ?_
  exact NoOpen.bind (hev _ _) fun _ ↦ noOpen_ret _

/-- The computed evaluation of the fixed polynomial commits and opens nothing. -/
theorem noOpen_computed (words : List K) (point : List E) :
    NoOpen (computedBytecodeValue words point) := noOpen_ret _

/-- A claimed evaluation of the fixed polynomial commits and opens nothing. -/
theorem noOpen_claimed (c : BytecodeClaim) (words : List K) (point : List E) :
    NoOpen (claimedBytecodeValue c words point) := by
  unfold claimedBytecodeValue
  exact NoOpen.bind (noOpen_require _) fun _ ↦ noOpen_ret _

/-- The phases between the stack's commitment and the stacked opening, with a second public
digest. -/
def claimsPhase₂ (ev : List K → List E → VerifierProgram E) (layout : Layout)
    (publicInput second : Digest) : VerifierProgram (List StackClaim) := do
  let bus ← verifyBusBalance ev layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← SecondDigest.publicInputPhase₂ layout publicInput second
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaims layout (claims ++ publicClaims)
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  return ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout)

theorem noOpen_claimsPhase₂ {ev : List K → List E → VerifierProgram E}
    (hev : ∀ words point, NoOpen (ev words point)) (layout : Layout) (publicInput second : Digest) :
    NoOpen (claimsPhase₂ ev layout publicInput second) := by
  unfold claimsPhase₂
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_verifyBusBalance' hev _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_tablePhase _ _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_publicInputPhase₂ _ _ _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_keccakPhase _ _) fun x ↦ ?_
  obtain ⟨cl, kp, ks⟩ := x
  exact NoOpen.bind (noOpen_ringSwitch _ _) fun _ ↦ noOpen_ret _

/-- `verify_execution` with a second public digest, regrouped: the sizes, the stack's commitment,
the claims, the stacked opening. -/
theorem verifyExecutionClaims₂_regroup (ev : List K → List E → VerifierProgram E)
    (bytecode : List K) (publicInput second : Digest) :
    SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second =
      (readAnnouncedSizes bytecode).bind fun ls ↦
      (commitStack ls.1.stackLog ls.2).bind fun _ ↦
      (claimsPhase₂ ev ls.1 publicInput second).bind fun cl ↦
      verifyStackedOpening ls.1.stackLog ls.2 cl := by
  simp only [SecondDigest.verifyExecutionClaims₂, claimsPhase₂, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The openings of `verify_execution` with a second public digest are within the wire
bounds**, from no commitment, with `wireMaxPhases` openings left, for an evaluation of the fixed
polynomial that commits and opens nothing. -/
theorem wired_verifyExecutionClaims₂ {ev : List K → List E → VerifierProgram E}
    (hev : ∀ words point, NoOpen (ev words point)) (bytecode : List K)
    (publicInput second : Digest) :
    Wired (SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second) [] wireMaxPhases
      fun _ _ _ ↦ True := by
  rw [verifyExecutionClaims₂_regroup]
  refine Wired.no_bind (noOpen_readSizes _) fun ls _ ↦ ?_
  refine Wired.bind (wired_commitStack _ _ [] _) fun _ shapes' n' hc ↦ ?_
  obtain ⟨rfl, level, rest, hcfg, rfl⟩ := hc
  obtain ⟨hlen, hlw, hsw⟩ := ladder_wire _ _ _ hcfg
  refine Wired.no_bind (noOpen_claimsPhase₂ hev _ _ _) fun cl _ ↦ ?_
  unfold verifyStackedOpening
  simp only [verifyWhir_eq_target]
  unfold verifyWhirT
  simp only [VerifierProgram.bind_eq]
  refine Wired.no_bind noOpen_sampleE fun _ _ ↦ ?_
  refine Wired.no_bind (noOpen_liftOption _) fun config hc ↦ ?_
  have hc' : Whir.ladder ls.1.stackLog ls.2 = some config := by
    unfold Verifier.liftOption at hc
    split at hc
    · cases hc
    · next a ha => rw [VerifierProgram.returns_ret hc]; exact ha
  rw [hcfg] at hc'
  cases hc'
  refine Wired.no_bind (noOpen_sumcheckRoundPoly _ _ _) fun _ _ ↦ ?_
  refine wired_whirLevels _ _ _ _ 0 _ _ _ rfl hlen (by simpa using hlw) fun lv hlv ↦ ?_
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlv
  subst hlv
  simp only [stackWired, decide_eq_true_eq] at hsw
  simp [hsw]

/-- A program that returns `true` after `verify_execution` with a second public digest reads at
most `childReads` scalars and opens within the wire bounds. -/
theorem accepted_facts {ev : List K → List E → VerifierProgram E} (hr : ReadsNothing ev)
    (hn : ∀ words point, NoOpen (ev words point)) (bytecode : List K)
    (publicInput second : Digest) :
    Reads ((SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second).bind fun _ ↦
        VerifierProgram.ret true) childReads (fun _ ↦ True) ∧
      Wired ((SecondDigest.verifyExecutionClaims₂ ev bytecode publicInput second).bind fun _ ↦
        VerifierProgram.ret true) [] wireMaxPhases (fun _ _ _ ↦ True) :=
  ⟨Reads.seq (reads_verifyExecutionClaims₂ hr bytecode publicInput second) (fun _ _ ↦ trivial)
      le_rfl,
    Wired.bind (wired_verifyExecutionClaims₂ hn bytecode publicInput second) fun _ _ _ _ ↦ trivial⟩

/-! ## A run consumes what the calculi count -/

/-- **A phase of openings within the wire bounds**: at most `wireMaxQueries` openings, each with a
leaf of at most `wireMaxLeafWords` words, a path of at most `wireMaxHeight` siblings and a
position below `2^wireMaxHeight`. -/
def PhaseShaped (phase : List Opening) : Prop :=
  phase.length ≤ wireMaxQueries ∧ ∀ o ∈ phase, o.leaf.length ≤ wireMaxLeafWords ∧
    o.path.length ≤ wireMaxHeight ∧ o.leafIndex < 2 ^ wireMaxHeight

/-- A phase is consumed only with one opening per position, each at its position, with a leaf of
the commitment's width and a path of its height. -/
theorem openPhaseWithHash_shape {H : Bytes → Id Digest} {root : Digest} {height width : ℕ}
    {ps : List ℕ} {phase : List Opening} {rows : List (List K)}
    (h : openPhaseWithHash (m := Id) H root height width ps phase = some rows) :
    (∀ o ∈ phase, o.leaf.length = width ∧ o.path.length = height) ∧
      phase.map Opening.leafIndex = ps := by
  unfold openPhaseWithHash at h
  split at h
  · assumption
  · simp [pure] at h

/-- **A run of a wired program consumes phases within the wire bounds**, at most as many as the
calculus allows, when the state's roots have the calculus's shapes. -/
theorem run_wired {α : Type} (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState) :
    ∀ {p : VerifierProgram α} {shapes : List (ℕ × ℕ)} {n : ℕ}
      {Q : α → List (ℕ × ℕ) → ℕ → Prop}, Wired p shapes n Q →
      ∀ {s : VerifierProgramState} {r : α × VerifierProgramState},
        s.roots.map Prod.snd = shapes → runWithHash H F p s = some r →
        ∃ phases, s.openings = phases ++ r.2.openings ∧ phases.length ≤ n ∧
          ∀ phase ∈ phases, PhaseShaped phase := by
  intro p
  induction p with
  | ret a =>
    intro shapes n Q _ s r _ h
    simp only [runWithHash] at h
    cases h
    exact ⟨[], rfl, Nat.zero_le _, by simp⟩
  | fail => intro shapes n Q _ s r _ h; simp [runWithHash] at h
  | read k ih =>
    intro shapes n Q hp s r hs h
    simp only [runWithHash] at h
    split at h
    · simp at h
    · next x xs _ =>
      obtain ⟨phases, h1, h2, h3⟩ := ih x (hp x) (by exact hs) h
      exact ⟨phases, h1, h2, h3⟩
  | sample k ih =>
    intro shapes n Q hp s r hs h
    simp only [runWithHash] at h
    obtain ⟨phases, h1, h2, h3⟩ := ih (Id.run (squeeze F s.sponge)).1 (hp _)
      (s := { s with sponge := (Id.run (squeeze F s.sponge)).2 }) hs h
    exact ⟨phases, h1, h2, h3⟩
  | grind b k ih =>
    intro shapes n Q hp s r hs h
    simp only [runWithHash] at h
    split at h
    · simp at h
    · change (if _ then _ else _) = _ at h
      split at h
      · obtain ⟨phases, h1, h2, h3⟩ := ih hp (by exact hs) h
        exact ⟨phases, h1, h2, h3⟩
      · simp at h
  | commit ht w k ih =>
    intro shapes n Q hp s r hs h
    simp only [runWithHash] at h
    split at h
    · next x0 x1 xs _ =>
      change (match digestFromHalves (x0, x1) with | some root => _ | none => _) = _ at h
      split at h
      · obtain ⟨phases, h1, h2, h3⟩ := ih hp (by simp [hs]) h
        exact ⟨phases, h1, h2, h3⟩
      · simp at h
    · simp at h
  | query i ps k ih =>
    intro shapes n Q hp s r hs h
    obtain ⟨root, height, width, phase, rest, rows, hroot, hop, hph, h'⟩ :=
      (runWithHash_query_eq_some_iff H F i ps k s r).mp h
    obtain ⟨hn, hq, hk⟩ := hp
    obtain ⟨phases, hrest, hlen, hall⟩ := ih rows (hk rows) (s := { s with openings := rest }) hs h'
    have hshape : shapes.getD i (0, 0) = (height, width) := by
      rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_map, hroot]
      rfl
    rw [hshape] at hq
    obtain ⟨-, hql, hh, hw, hlt⟩ := hq
    obtain ⟨hsh, hidx⟩ := openPhaseWithHash_shape hph
    refine ⟨phase :: phases, ?_, ?_, ?_⟩
    · rw [hop, List.cons_append, ← hrest]
    · simp only [List.length_cons]; omega
    · intro ph hph'
      rcases List.mem_cons.mp hph' with rfl | hph'
      · refine ⟨?_, fun o ho ↦ ?_⟩
        · have := congrArg List.length hidx
          rw [List.length_map] at this
          omega
        · obtain ⟨hl, hp'⟩ := hsh o ho
          have hmem : o.leafIndex ∈ ps := hidx ▸ List.mem_map_of_mem ho
          have : 2 ^ height ≤ 2 ^ wireMaxHeight := Nat.pow_le_pow_right (by norm_num) hh
          exact ⟨hl ▸ hw, hp' ▸ hh, lt_of_lt_of_le (hlt _ hmem) this⟩
      · exact hall ph hph'

/-- **The shape of an accepted proof**: a stream of at most `8192` scalars, at most
`wireMaxPhases` phases of openings, each within the wire bounds. -/
structure AcceptedShape (π : Proof) : Prop where
  /-- At most `8192` scalars. -/
  stream_le : π.stream.length ≤ LeanVM.Guest.Coverage.childStreamCap
  /-- At most `wireMaxPhases` phases. -/
  phases_le : π.openings.length ≤ wireMaxPhases
  /-- Each phase within the wire bounds. -/
  phases : ∀ phase ∈ π.openings, PhaseShaped phase

/-- **A proof a program of at most `childReads` reads, wired from no commitment, accepts has the
accepted shape**, over any hash and permutation: the run consumes the whole proof. -/
theorem acceptedShape_of_runProof (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    {P : VerifierProgram Bool} {Q : Bool → Prop} {Q' : Bool → List (ℕ × ℕ) → ℕ → Prop}
    (hR : Reads P childReads Q) (hW : Wired P [] wireMaxPhases Q') {seed : KeccakState}
    {π : Proof} (h : runProofWithHash H F P seed π = true) : AcceptedShape π := by
  have hs := (stream_le_of_runProof H F hR h).trans childReads_le
  unfold runProofWithHash at h
  revert h
  match hr : runWithHash H F P ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ with
  | some (true, s) =>
    intro h
    obtain ⟨phases, hph, hlen, hall⟩ := run_wired H F hW rfl hr
    have he : s.openings = [] := by
      have h' : (s.stream.isEmpty && s.openings.isEmpty) = true := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
      exact h'.2
    rw [he, List.append_nil] at hph
    have e : π.openings = phases := hph
    exact ⟨hs, e ▸ hlen, e ▸ hall⟩
  | some (false, _) => intro h; simp at h
  | none => intro h; simp at h

/-- **A proof the verifier with a second public digest accepts has the accepted shape**, over any
hash and permutation, from any seed. -/
theorem verifier₂_shape (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    (bytecode : List K) (publicInput second : Digest) (seed : KeccakState) (π : Proof)
    (h : runProofWithHash H F (SecondDigest.leanVmVerifierProgram₂ bytecode publicInput second) seed
      π = true) : AcceptedShape π := by
  have hP := accepted_facts readsNothing_computed noOpen_computed bytecode publicInput second
  rw [← SecondDigest.leanVmProgram₂_eq] at hP
  exact acceptedShape_of_runProof H F hP.1 hP.2 h

/-- **A proof the deferring verifier with a second public digest accepts has the accepted
shape**, over any hash and permutation, from any seed, for any claim. -/
theorem deferred₂_shape (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    (claim : BytecodeClaim) (bytecode : List K) (publicInput second : Digest) (seed : KeccakState)
    (π : Proof)
    (h : runProofWithHash H F
        (SecondDigest.deferringVerifierProgram₂ claim bytecode publicInput second) seed π = true) :
    AcceptedShape π := by
  have hP := accepted_facts (readsNothing_claimed claim) (noOpen_claimed claim) bytecode
    publicInput second
  rw [← SecondDigest.deferredProgram₂_eq] at hP
  exact acceptedShape_of_runProof H F hP.1 hP.2 h

end
end Recursion.NodeExtractor

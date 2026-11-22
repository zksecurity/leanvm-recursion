/-
  Recursion.NodeExtractor.Accepted

  The size of a proof the verifier with a second public digest accepts, deferring or not: at most
  `acceptedProofSize = 706579`, from the scalars and the openings its run consumes.
-/

module

public import Recursion.NodeExtractor.Extractor
public import LeanVM.SecondDigest.Claims
public import LeanVM.Guest.Child.Reads
public import LeanVM.Wire.HonestShape
public import Recursion.ErasureTree.Sizes

/-!
# The size of an accepted proof

A run accepts a proof only when it has consumed the whole proof (`runProofWithHash`: the stream
and the openings left are empty), and a phase of openings is consumed only when it has one opening
per queried position, each at its position, with a leaf of the commitment's width and a path of its
height (`openPhaseWithHash`). So the size of an accepted proof is bounded by what the program's
runs read, and nothing in it is unread.

* **The stream.** leanVM's read calculus (`LeanVM.Guest.Child.Reads`, a read `1`, a proof of work
  `1`, a commitment `2`) bounds the scalars a run consumes. The verifier with a second public
  digest reads what leanVM's reads, its public-input phase reading nothing
  (`reads_publicInputPhase₂`): at most `childReads ≤ 8192` scalars, for an evaluation of the fixed
  polynomial that reads nothing, the computed one and the claimed ones
  (`reads_verifyExecutionClaims₂`).
* **The openings.** leanVM's wire calculus (`LeanVM.Wire.Wired`) bounds the openings: at most
  `wireMaxPhases = 8` of them, each of `1` to `wireMaxQueries = 256` positions below `2^height`, of
  a commitment of height at most `wireMaxHeight = 32` and width at most `wireMaxLeafWords = 64`,
  decided over the admissible ladders (`ladder_wire`). The verifier with a second public digest
  opens what leanVM's opens, every phase before the stacked opening committing and opening
  nothing, for an evaluation of the fixed polynomial that commits and opens nothing
  (`wired_verifyExecutionClaims₂`).
* **A run consumes what the calculus counts** (`run_wired`): along a run of a wired program, every
  phase of openings consumed has at most `256` openings, each with a leaf of at most `64` words, a
  path of at most `32` siblings and a position below `2^32`; there are at most as many phases as
  the calculus allows.
* **An accepted proof has that shape** (`AcceptedShape`, `acceptedShape_of_runProof`), and its
  encoding has size at most `acceptedProofSize = 706579`: `5` per scalar, `324` per opening
  (`2 · 64 + 6 · 32 + 4`), and the lists' nodes (`size_le_of_acceptedShape`).
* **`acceptedWithin`**: every proof the deferring verifier with a second public digest accepts
  under a seed's keyed hash has size at most `acceptedProofSize`, so `AcceptedWithin G
  acceptedProofSize` for every salted guest; `acceptedProofSize ≤ 2^20` (`acceptedProofSize_le`).
  Both verifiers with a second public digest, the deferring one and the full one, accept only
  proofs of the accepted shape, over any hash and permutation (`deferred₂_shape`,
  `verifier₂_shape`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Child LeanVM.Wire
open Recursion.Salted Recursion.SecondDigest

@[expose] public section

/-! ## The scalars a run reads -/

/-- The public-input phase for two digests reads nothing: a check and one challenge. -/
theorem reads_publicInputPhase₂ (layout : Layout) (publicInput second : Digest) :
    Reads (publicInputPhase₂ layout publicInput second) 0 fun cl ↦ ClaimsShort cl := by
  rw [publicInputPhase₂_eq]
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
      simp only [secondClaims, List.getElem_zipWith]
      have hi' : i < 3 := by simp [secondClaims] at hi; omega
      interval_cases i <;> simp [memory0, memory1, memory2]
  have := hbase _ hcol
  omega

/-- **The reads of `verify_execution` with a second public digest**: leanVM's `childReads`, for an
evaluation of the fixed polynomial that reads nothing. -/
theorem reads_verifyExecutionClaims₂ {ev : List K → List E → VerifierProgram E}
    (hev : ReadsNothing ev) (bytecode : List K) (publicInput second : Digest) :
    Reads (verifyExecutionClaims₂ ev bytecode publicInput second) childReads fun _ ↦ True := by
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
    NoOpen (publicInputPhase₂ layout publicInput second) := by
  rw [publicInputPhase₂_eq]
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
  let publicClaims ← publicInputPhase₂ layout publicInput second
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
    verifyExecutionClaims₂ ev bytecode publicInput second =
      (readAnnouncedSizes bytecode).bind fun ls ↦
      (commitStack ls.1.stackLog ls.2).bind fun _ ↦
      (claimsPhase₂ ev ls.1 publicInput second).bind fun cl ↦
      verifyStackedOpening ls.1.stackLog ls.2 cl := by
  simp only [verifyExecutionClaims₂, claimsPhase₂, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The openings of `verify_execution` with a second public digest are within the wire
bounds**, from no commitment, with `wireMaxPhases` openings left, for an evaluation of the fixed
polynomial that commits and opens nothing. -/
theorem wired_verifyExecutionClaims₂ {ev : List K → List E → VerifierProgram E}
    (hev : ∀ words point, NoOpen (ev words point)) (bytecode : List K)
    (publicInput second : Digest) :
    Wired (verifyExecutionClaims₂ ev bytecode publicInput second) [] wireMaxPhases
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
    Reads ((verifyExecutionClaims₂ ev bytecode publicInput second).bind fun _ ↦
        VerifierProgram.ret true) childReads (fun _ ↦ True) ∧
      Wired ((verifyExecutionClaims₂ ev bytecode publicInput second).bind fun _ ↦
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

/-! ## The size of a proof of the accepted shape -/

/-- The size of an opening within the wire bounds: `2` per leaf word, `6` per sibling, `4`. -/
def openingSize : ℕ := 2 * wireMaxLeafWords + 6 * wireMaxHeight + 4

/-- **The size of a proof of the accepted shape**: `5` per scalar, `openingSize + 1` per opening,
and the lists' nodes. -/
def acceptedProofSize : ℕ :=
  (5 * LeanVM.Guest.Coverage.childStreamCap + 1) +
    ((wireMaxQueries * (openingSize + 1) + 2) * wireMaxPhases + 1) + 1

theorem acceptedProofSize_eq : acceptedProofSize = 706579 := by decide

/-- **The size of a proof of the accepted shape is at most `2^20`.** -/
theorem acceptedProofSize_le : acceptedProofSize ≤ 2 ^ 20 := by decide

theorem sz_list_le_of_mem {α : Type} [MachineEncoding α] (b : ℕ) :
    ∀ l : List α, (∀ a ∈ l, ErasureTree.sz a ≤ b) → ErasureTree.sz l ≤ (b + 1) * l.length + 1
  | [], _ => by simp [ErasureTree.sz]; rfl
  | a :: l, h => by
    rw [ErasureTree.sz_cons, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := sz_list_le_of_mem b l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    nlinarith

theorem sz_list_le_of_length {α : Type} [MachineEncoding α] (b L : ℕ) (l : List α)
    (h : ∀ a ∈ l, ErasureTree.sz a ≤ b) (hl : l.length ≤ L) :
    ErasureTree.sz l ≤ (b + 1) * L + 1 :=
  (sz_list_le_of_mem b l h).trans (by gcongr)

theorem sz_opening_le (o : Opening) (hl : o.leaf.length ≤ wireMaxLeafWords)
    (hp : o.path.length ≤ wireMaxHeight) (hi : o.leafIndex < 2 ^ wireMaxHeight) :
    ErasureTree.sz o ≤ openingSize := by
  show (MachineValue.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]).size ≤ _
  simp only [MachineValue.size, MachineValue.sizeList]
  have hi' : limbCount o.leafIndex = 1 :=
    LeanVM.Cost.limbs_of_lt (lt_of_lt_of_le hi (by unfold wireMaxHeight; norm_num))
  have h1 : (encodeValue o.leafIndex).size = 1 := hi'
  have h2 := sz_list_le_of_length 1 wireMaxLeafWords o.leaf
    (fun k _ ↦ (ErasureTree.sz_K k).le) hl
  have h3 := sz_list_le_of_length 5 wireMaxHeight o.path
    (fun d _ ↦ (ErasureTree.sz_digest d).le) hp
  unfold ErasureTree.sz at h2 h3
  unfold openingSize
  omega

/-- **A proof of the accepted shape has size at most `acceptedProofSize`.** -/
theorem size_le_of_acceptedShape {π : Proof} (h : AcceptedShape π) :
    (encodeValue π).size ≤ acceptedProofSize := by
  show (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size ≤ _
  simp only [MachineValue.size, MachineValue.sizeList]
  have hs := sz_list_le_of_length 4 _ π.stream (fun e _ ↦ (ErasureTree.sz_E e).le) h.stream_le
  have ho := sz_list_le_of_length (wireMaxQueries * (openingSize + 1) + 1) wireMaxPhases
    π.openings (fun ph hph ↦ by
      obtain ⟨hl, hall⟩ := h.phases ph hph
      have := sz_list_le_of_length openingSize wireMaxQueries ph
        (fun o ho ↦ sz_opening_le o (hall o ho).1 (hall o ho).2.1 (hall o ho).2.2) hl
      rw [Nat.mul_comm] at this
      exact this) h.phases_le
  unfold ErasureTree.sz at hs ho
  simp only [acceptedProofSize, openingSize, wireMaxQueries, wireMaxPhases, wireMaxLeafWords,
    wireMaxHeight, LeanVM.Guest.Coverage.childStreamCap] at hs ho ⊢
  omega

/-! ## The size of an accepted proof -/

/-- **A proof the verifier with a second public digest accepts has the accepted shape**, over any
hash and permutation, from any seed. -/
theorem verifier₂_shape (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    (bytecode : List K) (publicInput second : Digest) (seed : KeccakState) (π : Proof)
    (h : runProofWithHash H F (leanVmVerifierProgram₂ bytecode publicInput second) seed π = true) :
    AcceptedShape π := by
  have hP := accepted_facts readsNothing_computed noOpen_computed bytecode publicInput second
  rw [← leanVmProgram₂_eq] at hP
  exact acceptedShape_of_runProof H F hP.1 hP.2 h

/-- **A proof the deferring verifier with a second public digest accepts has the accepted
shape**, over any hash and permutation, from any seed, for any claim. -/
theorem deferred₂_shape (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    (claim : BytecodeClaim) (bytecode : List K) (publicInput second : Digest) (seed : KeccakState)
    (π : Proof)
    (h : runProofWithHash H F (deferringVerifierProgram₂ claim bytecode publicInput second) seed π =
      true) :
    AcceptedShape π := by
  have hP := accepted_facts (readsNothing_claimed claim) (noOpen_claimed claim) bytecode
    publicInput second
  rw [← deferredProgram₂_eq] at hP
  exact acceptedShape_of_runProof H F hP.1 hP.2 h

/-- **Every proof the deferring verifier with a second public digest accepts under a seed's keyed
hash has size at most `acceptedProofSize`.** -/
theorem acceptedWithin (G : SaltedGuest) : AcceptedWithin G acceptedProofSize :=
  fun seed d claim π h ↦ size_le_of_acceptedShape (deferred₂_shape (keyedHash seed) keccakF1600
    claim G.bytecode d seed (keccakF1600 (seedInput₂ seed d seed)) π h)

end

end Recursion.NodeExtractor

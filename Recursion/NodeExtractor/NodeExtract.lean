/-
  Recursion.NodeExtractor.NodeExtract

  A node's extraction under a seed as one function of the seed, the statement digest, the list's
  index and the proof.
-/

module

public import Recursion.NodeExtractor.Replay
public import Recursion.NodeExtractor.WhirCongr
public import Recursion.NodeExtractor.ProofIndexCost
public import Recursion.ErasureCost.BackwardEq
import all Recursion.ErasureCost.BackwardEq
public import RecursionStatement.Salted.TreeProgram

/-!
# A node's extraction, as data

* `frontS_roots`, `replayS_rootsW`: the front adds the stack's root, of width `64`; the replay's
  roots have widths `48` or `64`.
* `replayS_congr`: the replay reads the answers only at the Merkle lengths.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Cost LeanVM.Extraction
open LeanVM.Extraction.Fast

@[expose] public section

attribute [local instance] lexOrd

/-! ## The invariant at the start -/

/-- **The most limbs of a leaf index** among the proof's openings. -/
def proofLimbs (π : Proof) : ℕ :=
  (π.openings.flatMap fun ph ↦ ph.map fun o ↦ limbCount o.leafIndex).foldr max 0

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem inv_seedState (seed d : Digest) (π : Proof) : Inv (proofLimbs π) (seedState seed d π) := by
  refine ⟨⟨by simp [seedState], by simp [seedState]⟩, fun r hr ↦ by simp [seedState] at hr,
    fun ph hph o ho ↦ le_foldr_max ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨ph, hph, o, ho, rfl⟩

/-! ## The roots -/

theorem commitStackS_roots {logN R : ℕ} {s s' : VerifierProgramState}
    (hr : commitStackS logN R s = some s') :
    ∃ level rest root height, Whir.ladder logN R = some (level :: rest) ∧
      s'.roots = s.roots ++ [(root, height, 2 ^ level.fold)] := by
  unfold commitStackS at hr
  split at hr
  · simp at hr
  · simp at hr
  rename_i level rest e
  obtain ⟨root, hroots⟩ := commitS_roots hr
  exact ⟨level, rest, root, _, e, hroots⟩

/-- **The front adds the stack's root**, of width `64`. -/
theorem frontS_roots {bytecode : List K} {publicInput second : Digest} {s : VerifierProgramState}
    {L : ℕ} (h : Inv L s) {r : ((Layout × ℕ) × List StackD × E) × VerifierProgramState}
    (hr : frontS bytecode publicInput second s = some r) :
    ∃ root height, r.2.roots = s.roots ++ [(root, height, 64)] := by
  unfold frontS at hr
  split at hr
  · simp at hr
  rename_i layout R s1 e1
  obtain ⟨k1, hl, -, hR⟩ := readSizesS_spec e1
  simp only at k1 hl hR
  unfold afterSizesS at hr
  split at hr
  · simp at hr
  rename_i s2 e2
  obtain ⟨i1, r1⟩ := k1 L h
  obtain ⟨i2, -⟩ := commitStackS_spec i1 hl.2.2.2.2.2.1 e2
  obtain ⟨level, rest, root, height, hlad, r2⟩ := commitStackS_roots e2
  obtain ⟨k3, -, -, -⟩ := afterCommitS_ok i2 hl hr
  obtain ⟨-, r3⟩ := k3 L i2
  have h6 := (ladder_folds hl.2.2.2.2.2.1 hR hlad).1 level (by simp)
  refine ⟨root, height, ?_⟩
  rw [r3, r2, r1, h6]
  rfl


theorem frontS_rootsW {bytecode : List K} {publicInput second : Digest} {seed d : Digest} {π : Proof}
    {r : ((Layout × ℕ) × List StackD × E) × VerifierProgramState}
    (hr : frontS bytecode publicInput second (seedState seed d π) = some r) : RootsW r.2 := by
  obtain ⟨root, height, hroots⟩ := frontS_roots (inv_seedState seed d π) hr
  intro x hx
  rw [hroots] at hx
  simp only [seedState, List.nil_append, List.mem_singleton] at hx
  rw [hx]
  exact Or.inr rfl

/-- **The replay's roots have widths `48` or `64`.** -/
theorem replayS_rootsW (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof)
    {r : ReplayD} (hr : replayS H bytecode seed d π = some r) : ∀ x ∈ r.roots, x.2.2 = 48 ∨ x.2.2 = 64 := by
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨-, -, hs, hR, -⟩ := frontS_ok (inv_seedState seed d π) e1
  exact whirS_rootsW H _ _ cs ρ (frontS_rootsW e1) hs hR e2

/-- **The replay reads the answers only at the Merkle lengths.** -/
theorem replayS_congr {H H' : Bytes → Option Digest} (hA : Agrees H H') (bytecode : List K)
    (seed d : Digest) (π : Proof) : replayS H bytecode seed d π = replayS H' bytecode seed d π := by
  unfold replayS
  rcases e1 : frontS bytecode d seed (seedState seed d π) with _ | ⟨⟨⟨layout, R⟩, cs, ρ⟩, s1⟩
  · rfl
  dsimp only
  obtain ⟨-, -, hs, hR, -⟩ := frontS_ok (inv_seedState seed d π) e1
  rw [whirS_congr hA _ _ cs ρ (frontS_rootsW e1) hs hR]


/-! ## The extractor through the replay -/

/-- **The extractor after the replay's view**: the first level, the backward pass, the candidate
execution of the lanes' stack at the layout, if it holds. -/
def extractTail (V : SeededVerifier)
    (v : Layout × List Whir.Level × List (List E) × List E × List (ℕ × ℕ × Word)) :
    Option (Execution V.prog) := do
  let level₀ ← v.2.1.head?
  let g ← backward v.1.stackLog v.2.2.2.2 0 0 v.2.1 v.2.2.1 v.2.2.2.1
  (candidateExecutionIn (powIndex v.1.logMemory) (powIndex V.prog.logSize) V.prog V.publicInput v.1
    (stackOfLanes v.1.stackLog (v.1.stackLog - level₀.fold) g)).filter V.holds

theorem extractE_eq (V : SeededVerifier) (hash : Bytes → Option Digest)
    (pre : Digest → ℕ → Option Bytes) (perm : KeccakState → Option KeccakState) (π : Proof) :
    extractE V hash pre perm π =
      ((replayHistory V hash pre perm π).bind (historyView V)).bind (extractTail V) := by
  unfold extractE historyView extractTail
  rcases replayHistory V hash pre perm π with _ | h
  · rfl
  simp only [Option.bind_some, Option.bind_eq_bind]
  rcases openingRun V h with _ | o
  · rfl
  rfl

/-- **The extractor at a node is the state-passing replay, then the rest.** -/
theorem extractE_node (prog : LeanIsaProgram) (seed d : Digest) (hash : Bytes → Option Digest)
    (hiv : hash (ivInput prog) = some seed) (pre : Digest → ℕ → Option Bytes) (π : Proof) :
    extractE (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) hash pre keccakPermAnswers π =
      (replayS (indexAnswers prog hash pre) (bytecodeWords prog) seed d π).bind fun r ↦
        extractTail (SecondDigest.seededSecondDigest prog
          ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) (replayView pre r) := by
  rw [extractE_eq, replay_view prog seed d hash hiv pre π]
  rcases replayS (indexAnswers prog hash pre) (bytecodeWords prog) seed d π with _ | r <;> rfl

theorem indexAnswers_agrees (prog : LeanIsaProgram) (hash : Bytes → Option Digest)
    {pre pre' : Digest → ℕ → Option Bytes}
    (hpre : ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) → pre d len = pre' d len) :
    Agrees (indexAnswers prog hash pre) (indexAnswers prog hash pre') := by
  intro x hx
  unfold indexAnswers
  split
  · rfl
  · congr 1
    funext d
    rw [hpre d x.length hx]

theorem replayView_congr {pre pre' : Digest → ℕ → Option Bytes}
    (hpre : ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) → pre d len = pre' d len) {r : ReplayD}
    (hw : ∀ x ∈ r.roots, x.2.2 = 48 ∨ x.2.2 = 64) : replayView pre r = replayView pre' r := by
  have hm : ∀ x ∈ r.roots, markedWord pre x.1 x.2.1 x.2.2 = markedWord pre' x.1 x.2.1 x.2.2 := by
    intro x hx
    funext v
    unfold markedWord
    rw [ErasureCost.markedLeaves_congr (fun d ↦ hpre d 64 (Or.inl rfl))
      (fun d ↦ hpre d _ (by rcases hw x hx with h | h <;> rw [h] <;> simp))]
  unfold replayView
  rw [List.map_congr_left fun x hx ↦ by rw [hm x hx]]

/-- **The extractor at a node reads the list's index only at the Merkle lengths.** -/
theorem extractE_index (prog : LeanIsaProgram) (seed d : Digest) (hash : Bytes → Option Digest)
    (hiv : hash (ivInput prog) = some seed) {pre pre' : Digest → ℕ → Option Bytes}
    (hpre : ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) → pre d len = pre' d len) (π : Proof) :
    extractE (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) hash pre keccakPermAnswers π =
      extractE (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) hash pre' keccakPermAnswers π := by
  rw [extractE_node prog seed d hash hiv pre π, extractE_node prog seed d hash hiv pre' π,
    replayS_congr (indexAnswers_agrees prog hash hpre)]
  exact Option.bind_congr fun r e ↦ by
    rw [replayView_congr hpre (replayS_rootsW _ _ _ _ _ e)]


/-! ## The node's extraction -/

/-- **What the replay returns**: a stack of log-size at most `30`, the levels of the ladder. -/
theorem replayS_facts (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof)
    {r : ReplayD} (hr : replayS H bytecode seed d π = some r) :
    r.layout.stackLog ≤ 30 ∧ r.rate ≤ 4 ∧ Whir.ladder r.layout.stackLog r.rate = some r.levels := by
  unfold replayS at hr
  split at hr
  · simp at hr
  rename_i layout R cs ρ s1 e1
  split at hr
  · simp at hr
  rename_i out s2 e2
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨-, -, hs, hR, -⟩ := frontS_ok (inv_seedState seed d π) e1
  refine ⟨hs, hR, ?_⟩
  unfold whirS at e2
  split at e2
  · simp at e2
  rename_i levels hl
  simp only [hl, Option.getD_some]

/-- **The backward pass from the roots through any index** is the extractor's on the words the
roots commit to through the index's preimages. -/
theorem backwardTop_relIdx (μ : ℕ) (hμ : μ ≤ 64) (idx : SortedMap (List UInt64 × ℕ) Hits)
    (roots : List (Digest × ℕ × ℕ)) (levels : List Whir.Level) (lfs : List (List E))
    (res : List E) :
    ErasureCost.LanesRel (levels.headD ⟨0, 0, 0⟩).fold (μ - (levels.headD ⟨0, 0, 0⟩).fold)
      (backward μ (roots.map fun r ↦
          (r.2.1, r.2.2, markedWord (preimageIn idx) r.1 r.2.1 r.2.2)) 0 0 levels lfs res)
      (ErasureCost.backwardTop μ idx roots levels lfs res) := by
  have hcs : roots.map (fun r ↦ (r.2.1, r.2.2, markedWord (preimageIn idx) r.1 r.2.1 r.2.2)) =
      ErasureCost.wordsOf (ErasureCost.leavesOfRoots idx roots) := by
    simp only [ErasureCost.wordsOf, ErasureCost.leavesOfRoots, List.map_map]
    rfl
  have := ErasureCost.backwardM_rel μ hμ (ErasureCost.leavesOfRoots idx roots) levels 0 0 lfs res
  rw [Nat.zero_add, List.drop_zero] at this
  rw [hcs]
  exact this

/-- **The stack of the decoded lanes**, the lane bits high: cell `j + 2^κ·u` is coefficient `j` of
lane `u`, read in `K`. -/
def stackOfArrays (μ κ : ℕ) (LA : Array (Array E)) : Vector K (2 ^ μ) :=
  Vector.ofFn fun p ↦ ((LA.getD (p.val / 2 ^ κ) #[]).getD (p.val % 2 ^ κ) 0).limb 0

theorem stackOfArrays_eq {μ κ ℓ : ℕ} (hμ : μ ≤ κ + ℓ) {g : ℕ → ℕ → E} {LA : Array (Array E)}
    (h : ErasureCost.LanesAgree ℓ κ g LA) : stackOfArrays μ κ LA = stackOfLanes μ κ g := by
  apply Vector.ext
  intro p hp
  simp only [stackOfArrays, stackOfLanes, Vector.getElem_ofFn]
  have hp' : p < 2 ^ κ * 2 ^ ℓ := by
    rw [← Nat.pow_add]
    exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hμ)
  unfold ErasureCost.LanesAgree at h
  rw [h (p / 2 ^ κ) (Nat.div_lt_of_lt_mul hp') (p % 2 ^ κ) (Nat.mod_lt _ (by positivity))]

theorem runWithTables_layoutLite (prog : LeanIsaProgram) (input : PublicInput) (layout : Layout)
    (q : Vector K (2 ^ layout.stackLog)) :
    runWithTables (runnerTables prog (layoutLite layout)) prog input (layoutLite layout) q =
      candidateExecutionIn (powIndex layout.logMemory) (powIndex prog.logSize) prog input layout q := by
  rw [runWithTables_runnerTables, candidateRunner_eq, candidateExecutionFast_eq]

/-- **A node's extraction, as data**: under the seed's answers through the index `idx` merged with
the proof's opening-input index, the replay at the statement digest `d`; the backward pass from its
roots through the merged indices; the candidate execution of the first level's lanes at the layout,
run on the runner's tables, if it holds the seed in memory words `2` and `3`. -/
def nodeExtractD (prog : LeanIsaProgram) (seed d : Digest) (idx : SortedMap (List UInt64 × ℕ) Hits)
    (π : Proof) : Option (Execution prog) :=
  let idx₂ := proofIndex (ErasureTree.keyState seed) π
  match replayS (indexAnswers prog (Salted.keyedAnswers prog seed)
      (preimageInTwo idx idx₂)) (bytecodeWords prog) seed d π with
  | none => none
  | some r =>
    match r.levels.head? with
    | none => none
    | some level₀ =>
      match backwardTopTwo r.layout.stackLog idx idx₂ r.roots r.levels r.out.folds
          r.out.residual with
      | none => none
      | some LA =>
        (runWithTables (runnerTables prog (layoutLite r.layout)) prog (PublicInput.ofDigest d)
          (layoutLite r.layout)
          (stackOfArrays r.layout.stackLog (r.layout.stackLog - level₀.fold) LA)).filter
          (SecondDigest.holdsSecondDigest (PublicInput.ofDigest seed))

/-- **A node's extraction is the data function**: at an index that holds the exact hits of the list
`L` under the seed's answers at the Merkle lengths, `nodeExtractionAt` is `nodeExtractD`. -/
theorem nodeExtractionAt_eq (G : Salted.SaltedGuest) (seed d : Digest) (L : List Bytes)
    (idx : SortedMap (List UInt64 × ℕ) Hits)
    (hidx : ∀ (d : Digest) (len : ℕ), (len = 64 ∨ len = 384 ∨ len = 512) →
      idx.getD (d.toList, len) .none =
        hitsOf (answerPairs (Salted.keyedAnswers G.program seed) L) (d.toList, len))
    (π : Proof) :
    Salted.nodeExtractionAt G seed d L π = nodeExtractD G.program seed d idx π := by
  have hiv : Salted.keyedAnswers G.program seed (ivInput G.program) = some seed := by
    simp [Salted.keyedAnswers]
  set idx₂ := proofIndex (ErasureTree.keyState seed) π
  have hpre : ∀ d' len, (len = 64 ∨ len = 384 ∨ len = 512) →
      listIndex (Salted.keyedAnswers G.program seed) (L ++ Salted.proofInputs seed π) d' len =
        preimageInTwo idx idx₂ d' len :=
    fun d' len h ↦ (preimageInTwo_eq G.program seed L idx hidx π d' len h).symm
  unfold Salted.nodeExtractionAt
  dsimp only
  rw [extractE_index G.program seed d _ hiv hpre,
    extractE_node G.program seed d _ hiv (preimageInTwo idx idx₂) π]
  unfold nodeExtractD
  dsimp only
  rcases e : replayS (indexAnswers G.program (Salted.keyedAnswers G.program seed)
      (preimageInTwo idx idx₂)) (bytecodeWords G.program) seed d π with _ | r
  · rfl
  simp only [Option.bind_some]
  obtain ⟨hs, -, -⟩ := replayS_facts _ _ _ _ _ e
  unfold extractTail replayView
  dsimp only
  rcases hl : r.levels.head? with _ | level₀
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hrel := backwardTopTwo_relIdx r.layout.stackLog (by omega) idx idx₂ r.roots
    r.levels r.out.folds r.out.residual
  have hf : (r.levels.headD ⟨0, 0, 0⟩).fold = level₀.fold := by
    rcases hr : r.levels with _ | ⟨l, rest⟩
    · rw [hr] at hl; simp at hl
    · rw [hr] at hl; simp only [List.head?_cons, Option.some.injEq] at hl; subst hl; rfl
  rw [hf] at hrel
  rcases hb : backward r.layout.stackLog (r.roots.map fun x ↦
      (x.2.1, x.2.2, markedWord (preimageInTwo idx idx₂) x.1 x.2.1 x.2.2)) 0 0
      r.levels r.out.folds r.out.residual with _ | g
  · rw [hb] at hrel
    rw [hrel.1.1 rfl, hb]
    rfl
  · rcases hbt : backwardTopTwo r.layout.stackLog idx idx₂ r.roots r.levels r.out.folds
        r.out.residual with _ | LA
    · rw [hb, hbt] at hrel
      exact absurd (hrel.1.2 rfl) (by simp)
    rw [hb, hbt] at hrel
    have hag := hrel.2 g LA rfl rfl
    rw [hb, Option.bind_some]
    dsimp only
    rw [stackOfArrays_eq (by omega) hag, runWithTables_layoutLite]

end

end Recursion.NodeExtractor

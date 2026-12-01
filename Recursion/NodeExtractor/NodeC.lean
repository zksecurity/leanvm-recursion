/-
  Recursion.NodeExtractor.NodeC

  A node's extraction compiled: the answers under the seed through the index, the replay, the
  backward pass, the candidate run.
-/

module

public import Recursion.NodeExtractor.NodeExtract
public import Recursion.NodeExtractor.FrontC
public import LeanVM.Cost.Extractor.Runner

/-!
# A node's extraction, compiled

`nodeExtractN` is `nodeExtractD` in the form the compiler takes: the answers under the seed through
the merged list and per-proof indices a closure over the IV input, the seed, the key's state and the
two indices (`nodeHashTwo`), the seed's call a literal vector (`seedInputD`), the test of the second
digest read off the stack (`holdsOfStack`, as leanVM's `boundaryOfStack`), the public input a
vector's values (`publicOfDigest`). `nodeExtractN_eq`: at the program's IV input it is
`nodeExtractD`.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Cost LeanVM.Extraction
open LeanVM.Extraction.Fast Recursion.ErasureTree

@[expose] public section

attribute [local instance] lexOrd

/-! ## The pieces in compiled form -/

/-- **The answers under the seed through two indices**: the seed at the IV input `iv`; elsewhere
the keyed digest from the key's state `st`, where the merged preimage of it at the input's length
is the input. -/
def nodeHashTwo (iv : Bytes) (seed : Digest) (st : KeccakState)
    (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits) (x : Bytes) : Option Digest :=
  if x = iv then some seed
  else
    let h := keyedDigest st x
    match preimageInTwo idx₁ idx₂ h x.length with
    | some y => if x = y then some h else none
    | none => none

theorem nodeHashTwo_eq (prog : LeanIsaProgram) (seed : Digest)
    (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits) :
    nodeHashTwo (ivInput prog) seed (keyState seed) idx₁ idx₂ =
      indexAnswers prog (Salted.keyedAnswers prog seed) (preimageInTwo idx₁ idx₂) := by
  funext x
  unfold nodeHashTwo indexAnswers Salted.keyedAnswers
  split
  · simp [*]
  · rename_i hx
    simp only [Option.bind_some, keyedDigest_eq]
    cases preimageInTwo idx₁ idx₂ (Salted.keyedHash seed x) x.length with
    | none => rfl
    | some y =>
      by_cases hy : y = x
      · simp [hy]
      · simp [hy, Ne.symm hy]

/-- **The seed's call**, as a literal: the IV's four words, the digest's, the second digest's,
zeros. -/
def seedInputD (iv publicInput second : Digest) : KeccakState :=
  #v[iv[0], iv[1], iv[2], iv[3], publicInput[0], publicInput[1], publicInput[2], publicInput[3],
    second[0], second[1], second[2], second[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem seedInputD_eq (iv publicInput second : Digest) :
    seedInputD iv publicInput second = SecondDigest.seedInput₂ iv publicInput second := by
  apply Vector.ext
  intro i hi
  simp only [seedInputD, SecondDigest.seedInput₂, Vector.getElem_ofFn]
  interval_cases i <;> rfl

/-- `seedState`, the seed's call a literal. -/
def seedStateD (seed d : Digest) (π : Proof) : VerifierProgramState :=
  ⟨⟨keccakF1600 (seedInputD seed d seed), []⟩, π.stream, π.openings, []⟩

theorem seedState_eq_D (seed d : Digest) (π : Proof) : seedState seed d π = seedStateD seed d π := by
  rw [seedState, seedStateD, seedInputD_eq]

theorem three_lt_two_pow {κ : ℕ} (h : 2 ≤ κ) : 3 < 2 ^ κ := by
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) h
  omega

/-- **The stack's memory holds the second digest** `seed` in words `2` and `3` (`holdsSecondDigest`
of the execution of the stack, read off the stack). -/
def holdsOfStack (seed : Digest) (layout : LayoutLite) {μ : ℕ} (q : Vector K (2 ^ μ)) : Bool :=
  if h : 2 ≤ layout.logMemory then
    decide (memoryImageLite layout q ⟨2, by have := three_lt_two_pow h; omega⟩ =
        E.ofLimbs (K.ofLane seed[0]) (K.ofLane seed[1]) 0) &&
      decide (memoryImageLite layout q ⟨3, three_lt_two_pow h⟩ =
        E.ofLimbs (K.ofLane seed[2]) (K.ofLane seed[3]) 0)
  else false

theorem four_le_two_pow_iff (κ : ℕ) : 4 ≤ 2 ^ κ ↔ 2 ≤ κ := by
  constructor
  · intro h4
    by_contra hc
    interval_cases κ <;> simp_all
  · intro h; have := three_lt_two_pow h; omega

theorem filter_map_const {β : Type} (o : Option ℕ) (f : ℕ → β) (p : β → Bool) (b : Bool)
    (hp : ∀ n, p (f n) = b) : (o.map f).filter p = if b then o.map f else none := by
  cases o with
  | none => cases b <;> rfl
  | some n => cases b <;> simp [Option.filter_some, hp]

/-- **The second digest's test, on the stack**: filtering the run of a stack by it is testing the
stack first. -/
theorem filter_holds_runWithTables {prog : LeanIsaProgram} (seed : Digest)
    (tabs : Option (Array (ℕ × ℕ) × Array (ℕ × ℕ) × Registers K × ℕ)) (input : PublicInput)
    (L : LayoutLite) (q : Vector K (2 ^ L.stackLog)) :
    (runWithTables tabs prog input L q).filter
        (SecondDigest.holdsSecondDigest (PublicInput.ofDigest seed)) =
      if holdsOfStack seed L q then runWithTables tabs prog input L q else none := by
  unfold runWithTables
  rcases tabs with _ | ⟨memT, codeT, fin, cap⟩
  · simp
  dsimp only
  unfold candidateExecutionVec
  split
  · have he : ∀ n, SecondDigest.holdsSecondDigest (PublicInput.ofDigest seed)
        (⟨L.logMemory, (memoryVec L q).get, n⟩ : Execution prog) = holdsOfStack seed L q := by
      intro n
      unfold SecondDigest.holdsSecondDigest holdsOfStack
      dsimp only
      rw [memoryVec_get_eq]
      by_cases h : 2 ≤ L.logMemory
      · have h4 := (four_le_two_pow_iff L.logMemory).2 h
        simp only [h, h4, ↓reduceDIte]
        rfl
      · have h4 : ¬ 4 ≤ 2 ^ L.logMemory := fun h4 ↦ h ((four_le_two_pow_iff _).1 h4)
        simp only [h, h4, ↓reduceDIte]
    exact filter_map_const _ _ _ _ he
  · simp

/-- **The public input of a digest**, its lanes a vector's values. -/
def publicOfDigest (d : Digest) : PublicInput :=
  ⟨(Vector.ofFn fun i : Fin 4 ↦ K.ofLane d[i]).get⟩

theorem publicOfDigest_eq (d : Digest) : publicOfDigest d = PublicInput.ofDigest d := by
  unfold publicOfDigest PublicInput.ofDigest
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **A node's extraction, compiled form**: `nodeExtractD` with the IV input `iv`. -/
def nodeExtractN (iv : Bytes) (prog : LeanIsaProgram) (seed d : Digest)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (π : Proof) : Option (Execution prog) :=
  let st := keyState seed
  let idx₂ := proofIndex st π
  match replayS (nodeHashTwo iv seed st idx idx₂) (bytecodeWords prog) seed d π with
  | none => none
  | some r =>
    match r.levels.head? with
    | none => none
    | some level₀ =>
      match backwardTopTwo r.layout.stackLog idx idx₂ r.roots r.levels r.out.folds
          r.out.residual with
      | none => none
      | some LA =>
        let q := stackOfArrays r.layout.stackLog (r.layout.stackLog - level₀.fold) LA
        if holdsOfStack seed (layoutLite r.layout) q then
          runWithTables (runnerTables prog (layoutLite r.layout)) prog (publicOfDigest d)
            (layoutLite r.layout) q
        else none

theorem nodeExtractN_eq (prog : LeanIsaProgram) (seed d : Digest)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (π : Proof) :
    nodeExtractN (ivInput prog) prog seed d idx π = nodeExtractD prog seed d idx π := by
  unfold nodeExtractN nodeExtractD
  dsimp only
  rw [nodeHashTwo_eq]
  rcases replayS (indexAnswers prog (Salted.keyedAnswers prog seed)
    (preimageInTwo idx (proofIndex (keyState seed) π)))
    (bytecodeWords prog) seed d π with _ | r
  · rfl
  dsimp only
  rcases r.levels.head? with _ | level₀
  · rfl
  dsimp only
  rcases backwardTopTwo r.layout.stackLog idx (proofIndex (keyState seed) π) r.roots r.levels
    r.out.folds r.out.residual with _ | LA
  · rfl
  dsimp only
  have hf := filter_holds_runWithTables (prog := prog) seed (runnerTables prog (layoutLite r.layout))
    (PublicInput.ofDigest d) (layoutLite r.layout)
    (stackOfArrays r.layout.stackLog (r.layout.stackLog - level₀.fold) LA)
  rw [hf, publicOfDigest_eq]
  rfl


/-! ## Compiled -/

cost_enc ReplayD
cost_compile nodeHashTwoC := nodeHashTwo
cost_compile seedInputDC := seedInputD
cost_compile seedStateDC := seedStateD
cost_rewrite seedState_eq_D
cost_compile replaySC := replayS
cost_compile stackOfArraysC := stackOfArrays
cost_compile holdsOfStackC := holdsOfStack
cost_compile nodeExtractNC := nodeExtractN

end

end Recursion.NodeExtractor

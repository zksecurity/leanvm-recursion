/-
  Recursion.Split.Interface

  The objects the proof of the split-permutation bound reads: the half edges of a log, its
  derived log, the flags, the referee, the trials.
-/

module

public import RecursionStatement.Split
public import LeanVM.Protocol.EndToEnd.Sound.Statements

/-!
# The objects of the split-permutation proof

The proofs of the split-permutation bounds have a probabilistic part and a deterministic part.
This file fixes what they share, for any verifier and hashing that leanVM's decoder reads.

* **Half edges** of a split log (`uEdges`, `vEdges`), their domains and ranges, and whether a half
  query is new (`IsNew`): its answer is not determined by the edges known before it.
* **The derived log** (`derivedLog`): a log of leanVM's random-oracle theorem read off a split log.
  Its permutation entries are the whole edges that complete forward (`projectLog`'s forward
  marks), at their completion; its hash entries are the Keccak-256 evaluations of the replay of
  those edges (`TranscriptReplay`), at the completion of their last block, at the inputs a reading
  records (`Reading`). In the reading of a hashing (`hashReading`) the input `iv` is answered by
  the digest of the string `s₀` and every other input `x` by the digest of its encoding `enc x`:
  for leanVM's verifier `s₀ = iv` and `enc x = x`, for the salted one `s₀` is the salt's string and
  `enc` the keyed input under the seed. leanVM's decoder runs on the derived log.
* **The flags** (`Flags`): a new answer that meets the other half's known entries in the middle
  (`fullSet`), whose capacity (lanes `17 … 24`) is zero or repeats one already known (`capSet`), or
  whose digest (lanes `0 … 3`) is zero, repeats one, or is a pointer (`digSet`). The pointers of a
  forward `U` query at `x` are the digests the input `x` refers to, computed before its answer
  (`ptrs`): the chunks at offsets `0` and `32` of the input named by the message whose last block
  `x` absorbs (`Reading.named`), the first four lanes of `x`, the roots its slots encode, and the
  root straddling the permutation before it. A new answer is compared with at most `2|ℓ| + 1`
  capacities and `8|ℓ| + 1` digests (`length_capSet_le`, `length_digSet_le`).
* **The referee** (`refereeP`): the digest of `s₀` over `V ∘ U`, then a verifier with the hash
  answered by the adversary's listed evaluations (`dictOf`), every permutation a query; its calls
  (`refereeCalls`), each a forward `U` query then a forward `V` query (`refereeLog`), follow the
  adversary's log in the **main log** (`mainLog`).
* **The trials** (`TrialAt`): at a new forward `U` query at `x`, a record read off the log before
  the query, as leanVM's decoder gives `x` on the derived log (`recAt`), and the group it starts,
  followed on the tables with at most `g` states (`termF`), leaving the test's doom (`HitT`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Half edges -/

/-- The `U` edge `(x, U x)` a half query and its answer fix, if any. -/
def uEdge : HalfQuery × KeccakState → Option (KeccakState × KeccakState)
  | (.fwd .u x, m) => some (x, m)
  | (.inv .u m, x) => some (x, m)
  | _ => none

/-- The `V` edge `(m, V m)` a half query and its answer fix, if any. -/
def vEdge : HalfQuery × KeccakState → Option (KeccakState × KeccakState)
  | (.fwd .v m, y) => some (m, y)
  | (.inv .v y, m) => some (m, y)
  | _ => none

/-- The `U` edges of a log, in order. -/
def uEdges (ℓ : SplitLog) : List (KeccakState × KeccakState) := ℓ.filterMap uEdge

/-- The `V` edges of a log, in order. -/
def vEdges (ℓ : SplitLog) : List (KeccakState × KeccakState) := ℓ.filterMap vEdge

/-- The known domain of `U`. -/
def uDom (ℓ : SplitLog) : List KeccakState := (uEdges ℓ).map Prod.fst

/-- The known range of `U`. -/
def uRan (ℓ : SplitLog) : List KeccakState := (uEdges ℓ).map Prod.snd

/-- The known domain of `V`. -/
def vDom (ℓ : SplitLog) : List KeccakState := (vEdges ℓ).map Prod.fst

/-- The known range of `V`. -/
def vRan (ℓ : SplitLog) : List KeccakState := (vEdges ℓ).map Prod.snd

/-- **A new half query** after the log: the edges the log fixes do not answer it. -/
def IsNew (ℓ : SplitLog) : HalfQuery → Prop
  | .fwd .u x => x ∉ uDom ℓ
  | .inv .u m => m ∉ uRan ℓ
  | .fwd .v m => m ∉ vDom ℓ
  | .inv .v y => y ∉ vRan ℓ

/-- The answers of the forward `V` queries of a log. -/
def fwdVOuts (ℓ : SplitLog) : List KeccakState :=
  ℓ.filterMap fun e ↦ match e with
    | (.fwd .v _, y) => some y
    | _ => none

/-- The capacity of the byte sponge: lanes `17 … 24`, the part a block leaves alone. -/
def cap8 (s : KeccakState) : List UInt64 := s.toList.drop 17

/-- The capacity of the zero state. -/
def zero8 : List UInt64 := List.replicate 8 0

/-! ## The derived log -/

/-- **A reading of the replay's messages**: for a padded message `m` whose last block completes at
the `j`-th half query, the input `read j m` at which the derived log records its digest, if any;
and the input `named m` whose chunks a block completing `m` refers to, the one `read` records. -/
structure Reading where
  /-- The input the derived log records for a message completed at a position, if any. -/
  read : ℕ → Bytes → Option Bytes
  /-- The input a message names. -/
  named : Bytes → Bytes
  /-- The recorded input is the named one. -/
  named_of_read : ∀ j m x, read j m = some x → named m = x

/-- The reading that records nothing. -/
def Reading.empty : Reading := ⟨fun _ _ ↦ none, id, fun _ _ _ h ↦ by cases h⟩

open Classical in
/-- **The reading of a hashing** in which the input `iv` is answered by the digest of `s₀`, and
every other input `x` by the digest of `enc x`: a message completed at a position below `cut` that
encodes an input other than `iv` is read at the input it names, and `s₀` at `iv` wherever it
completes. -/
noncomputable def hashReading (s₀ iv : Bytes) (enc named : Bytes → Bytes) (h₀ : named s₀ = iv)
    (cut : ℕ) : Reading where
  read j m := if m = s₀ then some iv else
    if j < cut ∧ ∃ x, x ≠ iv ∧ enc x = m then some (named m) else none
  named := named
  named_of_read j m x h := by
    split at h
    · rename_i hm
      obtain rfl := Option.some.inj h
      rw [hm]
      exact h₀
    · split at h
      · exact Option.some.inj h
      · cases h

/-- The derived log's state: the projection, the replay of its whole edges, and the log. -/
structure DState where
  /-- The projection of the half queries to whole edges. -/
  proj : ProjState
  /-- The replay of the whole edges. -/
  replay : TranscriptReplay
  /-- The derived log. -/
  log : Log

/-- The replay before any edge: the zero state with the empty path. -/
def replayInit : TranscriptReplay := ⟨[], [(Vector.replicate 25 0, [])]⟩

/-- The derived log's state before any query. -/
def DState.init : DState := ⟨ProjState.init, replayInit, []⟩

/-- The whole edge a half query completes, if any. -/
def ProjState.edge (σ : ProjState) (e : HalfQuery × KeccakState) :
    Option (Common.PermutationQuery KeccakState × KeccakState) :=
  ((σ.step e).out.drop σ.out.length).head?

/-- The path a replay step adds, if any. -/
def newPath (R R' : TranscriptReplay) : Option (KeccakState × Bytes) :=
  if R.spongePaths.length < R'.spongePaths.length then R'.spongePaths.head? else none

/-- The derived log's entries of a whole edge, at the position `j` of the half query that completes
it: the permutation entry of a forward edge, and the hash entry of the path it ends, if that path is
a padded message the reading records. -/
def edgeEntries (rd : Reading) (j : ℕ) (R R' : TranscriptReplay) :
    Common.PermutationQuery KeccakState × KeccakState → Log
  | (.forward x, y) =>
    .inr (x, y) :: match newPath R R' with
      | some (s, bs) => match keccakUnpadded bs with
        | some m => match rd.read j m with
          | some x' => [.inl (x', laneDigest s)]
          | none => []
        | none => []
      | none => []
  | (.inverse _, _) => []

/-- The derived log's state after one more half query, at position `j`. -/
def DState.step (rd : Reading) (j : ℕ) (σ : DState) (e : HalfQuery × KeccakState) : DState :=
  match σ.proj.edge e with
  | some ed =>
    let R' := σ.replay.step ed
    ⟨σ.proj.step e, R', σ.log ++ edgeEntries rd j σ.replay R' ed⟩
  | none => ⟨σ.proj.step e, σ.replay, σ.log⟩

/-- The derived log's state after the queries of a log, the first at position `j`. -/
def dstatesFrom (rd : Reading) : ℕ → DState → SplitLog → DState
  | _, σ, [] => σ
  | j, σ, e :: ℓ => dstatesFrom rd (j + 1) (σ.step rd j e) ℓ

/-- The derived log's state after a log. -/
def dstates (rd : Reading) (ℓ : SplitLog) : DState := dstatesFrom rd 0 DState.init ℓ

/-- **The derived log** of a split log under a reading: the forward whole edges at their completion,
and the evaluations of their replay the reading records, at the completion of their last block. -/
def derivedLog (rd : Reading) (ℓ : SplitLog) : Log := (dstates rd ℓ).log

/-! ## Pointers and flags -/

open Classical in
/-- The digest whose bytes are `b`, if any. -/
noncomputable def chunkDigest (b : Bytes) : Option Digest :=
  if h : ∃ u, digestBytes u = b then some h.choose else none

/-- The bytes the input `x` absorbs into the state `s`: the XOR of their first `17` lanes. -/
def blockBytes (s x : KeccakState) : Bytes :=
  (List.range 17).flatMap fun i ↦ wordBytes (Keccak.lane s i ^^^ Keccak.lane x i)

/-- The chunks at offsets `0` and `32` of the input named by the message whose last block the input
`x` absorbs, on the replay's paths. -/
noncomputable def chunkPtrs (named : Bytes → Bytes) (R : TranscriptReplay) (x : KeccakState) :
    List Digest :=
  match R.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
  | some (s, bs) => match keccakUnpadded (bs ++ blockBytes s x) with
    | some m => [chunkAt 0 (named m), chunkAt 32 (named m)].filterMap chunkDigest
    | none => []
  | none => []

/-- **The pointers of a forward `U` query at `x`** after the log `ℓ`: the chunks of the input named
by the message whose last block `x` absorbs, the IV `x` carries, the roots of its adjacent slots,
and the root straddling the permutation before it. -/
noncomputable def ptrs (named : Bytes → Bytes) (ℓ : SplitLog) (x : KeccakState) : List Digest :=
  chunkPtrs named (dstates Reading.empty ℓ).replay x ++
    (laneDigest x :: ((List.range 3).filterMap (pairRoot x) ++
      (straddleRoot (dstates Reading.empty ℓ).log x).toList))

/-- The pointers of the `j`-th query of a log, if it is a forward `U` query. -/
noncomputable def ptrsAt (named : Bytes → Bytes) (ℓ : SplitLog) (j : ℕ) : List Digest :=
  match (ℓ[j]? : Option (HalfQuery × KeccakState)) with
  | some (HalfQuery.fwd Half.u x, _) => ptrs named (ℓ.take j) x
  | _ => []

/-- The pointers of all forward `U` queries of a log. -/
noncomputable def allPtrs (named : Bytes → Bytes) (ℓ : SplitLog) : List Digest :=
  (List.range ℓ.length).flatMap (ptrsAt named ℓ)

/-- The states a new answer must avoid: a forward `U` answer the known domain of `V`, an inverse
`V` answer the known range of `U`. -/
def fullSet (ℓ : SplitLog) : HalfQuery → List KeccakState
  | .fwd .u _ => vDom ℓ
  | .inv .v _ => uRan ℓ
  | _ => []

/-- The capacities a new answer must avoid: an inverse `U` answer zero and the capacities of the
forward `V` answers; a forward `V` answer zero and the capacities of the known domain of `U` and
of the forward `V` answers. -/
def capSet (ℓ : SplitLog) : HalfQuery → List (List UInt64)
  | .inv .u _ => zero8 :: (fwdVOuts ℓ).map cap8
  | .fwd .v _ => zero8 :: ((uDom ℓ).map cap8 ++ (fwdVOuts ℓ).map cap8)
  | _ => []

/-- The digests a new forward `V` answer must avoid: zero, the pointers, and the digests of the
forward `V` answers. -/
noncomputable def digSet (named : Bytes → Bytes) (ℓ : SplitLog) : HalfQuery → List Digest
  | .fwd .v _ => 0 :: (allPtrs named ℓ ++ (fwdVOuts ℓ).map laneDigest)
  | _ => []

/-- **A bad step**: a new answer in its full, capacity or digest set. -/
def BadStep (named : Bytes → Bytes) (ℓ : SplitLog) (e : HalfQuery × KeccakState) : Prop :=
  IsNew ℓ e.1 ∧
    (e.2 ∈ fullSet ℓ e.1 ∨ cap8 e.2 ∈ capSet ℓ e.1 ∨ laneDigest e.2 ∈ digSet named ℓ e.1)

/-- **The flags of a log**, its messages naming inputs by `named`: some step is bad with respect to
the steps before it. -/
def Flags (named : Bytes → Bytes) (ℓ : SplitLog) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), BadStep named (ℓ.take j) ℓ[j]

/-! ## Sizes of the sets -/

theorem length_uEdges_add_vEdges_le (ℓ : SplitLog) :
    (uEdges ℓ).length + (vEdges ℓ).length ≤ ℓ.length := by
  induction ℓ with
  | nil => simp [uEdges, vEdges]
  | cons e ℓ ih =>
    obtain ⟨q, a⟩ := e
    rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;>
      simp only [uEdges, vEdges, List.filterMap_cons, uEdge, vEdge, List.length_cons] at ih ⊢ <;>
      omega

theorem length_fwdVOuts_le_vEdges (ℓ : SplitLog) : (fwdVOuts ℓ).length ≤ (vEdges ℓ).length := by
  induction ℓ with
  | nil => simp [fwdVOuts, vEdges]
  | cons e ℓ ih =>
    obtain ⟨q, a⟩ := e
    rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;>
      simp only [fwdVOuts, vEdges, List.filterMap_cons, vEdge, List.length_cons] at ih ⊢ <;>
      omega

theorem length_uDom_add_fwdVOuts_le (ℓ : SplitLog) :
    (uDom ℓ).length + (fwdVOuts ℓ).length ≤ ℓ.length := by
  have h1 := length_uEdges_add_vEdges_le ℓ
  have h2 := length_fwdVOuts_le_vEdges ℓ
  simp only [uDom, List.length_map]
  omega

theorem length_fullSet_le (ℓ : SplitLog) (q : HalfQuery) : (fullSet ℓ q).length ≤ ℓ.length := by
  have h := length_uEdges_add_vEdges_le ℓ
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [fullSet, vDom, uRan, List.length_map, List.length_nil] <;> omega

theorem length_capSet_le (ℓ : SplitLog) (q : HalfQuery) :
    (capSet ℓ q).length ≤ 2 * ℓ.length + 1 := by
  have h := length_uDom_add_fwdVOuts_le ℓ
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [capSet, List.length_cons, List.length_append, List.length_map, List.length_nil] <;> omega

theorem length_chunkPtrs_le (named : Bytes → Bytes) (R : TranscriptReplay) (x : KeccakState) :
    (chunkPtrs named R x).length ≤ 2 := by
  unfold chunkPtrs
  split
  · split
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · simp
  · simp

theorem length_ptrs_le (named : Bytes → Bytes) (ℓ : SplitLog) (x : KeccakState) :
    (ptrs named ℓ x).length ≤ 7 := by
  have h1 := length_chunkPtrs_le named (dstates Reading.empty ℓ).replay x
  have h2 : ((List.range 3).filterMap (pairRoot x)).length ≤ 3 :=
    (List.length_filterMap_le _ _).trans (by simp)
  have h3 : (straddleRoot (dstates Reading.empty ℓ).log x).toList.length ≤ 1 := by
    cases straddleRoot (dstates Reading.empty ℓ).log x <;> simp
  simp only [ptrs, List.length_append, List.length_cons]
  omega

theorem length_ptrsAt_le (named : Bytes → Bytes) (ℓ : SplitLog) (j : ℕ) :
    (ptrsAt named ℓ j).length ≤ 7 := by
  unfold ptrsAt
  split
  · exact length_ptrs_le _ _ _
  · simp

theorem length_allPtrs_le (named : Bytes → Bytes) (ℓ : SplitLog) :
    (allPtrs named ℓ).length ≤ 7 * ℓ.length := by
  unfold allPtrs
  rw [List.length_flatMap]
  calc ((List.range ℓ.length).map fun j ↦ (ptrsAt named ℓ j).length).sum
      ≤ ((List.range ℓ.length).map fun _ ↦ 7).sum :=
        List.sum_le_sum fun j _ ↦ length_ptrsAt_le named ℓ j
    _ = 7 * ℓ.length := by simp [mul_comm]

theorem length_digSet_le (named : Bytes → Bytes) (ℓ : SplitLog) (q : HalfQuery) :
    (digSet named ℓ q).length ≤ 8 * ℓ.length + 1 := by
  have h1 := length_allPtrs_le named ℓ
  have h2 := length_uDom_add_fwdVOuts_le ℓ
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [digSet, List.length_cons, List.length_append, List.length_map, List.length_nil] <;> omega

/-! ## The referee -/

/-- The oracle of the transcript's permutation, `V ∘ U`. -/
abbrev PSpec := KeccakState →ₒ KeccakState

/-- **The referee's hash** under the digest `d` of the IV: the input `iv` answered by `d`, every
other input `x` by the Keccak-256 evaluation of its encoding `enc d x` in the adversary's
whole-edge transcript. -/
def dictOf (iv : Bytes) (enc : Digest → Bytes → Bytes) (d : Digest) (ℓA : SplitLog) :
    Bytes → Option Digest :=
  fun x ↦ if x = iv then some d else
    lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓA)) (enc d x)

/-- **The referee**: the digest `d` of `s₀` over the permutation, then the verifier `V d` with the
hash `H d`, every permutation a query. -/
def refereeP (s₀ : Bytes) (H : Digest → Bytes → Option Digest)
    (V : Digest → Seed × VerifierProgram Bool) (π : Proof) : OracleComp PSpec Unit := do
  let d ← keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) s₀
  let _ ← (Rom.verify (m := OptionT (OracleComp PSpec)) (fun x ↦ OptionT.mk (pure (H d x)))
    (fun s ↦ OptionT.lift (query (spec := PSpec) s)) (V d).1 (V d).2 π).run
  pure ()

/-- The permutation answered by the tables, every input recorded. -/
def recordP (T : Tables) : QueryImpl PSpec (StateM (List KeccakState)) := fun s ↦
  StateT.mk fun xs ↦ pure (T.perm s, xs ++ [s])

/-- **The calls** of a computation of the permutation on the tables, in order. -/
def refereeCalls (T : Tables) (r : OracleComp PSpec Unit) : List KeccakState :=
  ((simulateQ (recordP T) r).run []).run.2

/-- The half queries of a call of `V ∘ U` at `x`: forward `U`, then forward `V` at its answer. -/
def callHalves (T : Tables) (x : KeccakState) : SplitLog :=
  [(.fwd .u x, T.1 x), (.fwd .v (T.1 x), T.perm x)]

/-- **The referee's log**: its calls, each a forward `U` query then a forward `V` query. -/
def refereeLog (T : Tables) (r : OracleComp PSpec Unit) : SplitLog :=
  (refereeCalls T r).flatMap (callHalves T)

/-- **The main log**: the adversary's half queries, then the referee's. -/
def mainLog (T : Tables) (r : OracleComp PSpec Unit) (ℓA : SplitLog) : SplitLog :=
  ℓA ++ refereeLog T r

/-! ## Groups on the tables -/

section Groups

variable (D : List Ev → Prop) (F : KeccakState → KeccakState)

/-- **A group followed on a permutation** with at most `n` more squeezes, from the state `d` with
no scalar waiting, at the history `h` and node `p`: its escape indicator at its end, `0` if it
needs more squeezes, misses an opening or rejects. -/
noncomputable def grpF : VerifierProgram Bool → ℕ → KeccakState → List Ev → ℝ≥0∞
  | .sample k, n + 1, d, h =>
    grpF (k (challengeOf (F (sqIn d)))) n (F (sqIn d)) (h ++ [Ev.sample (challengeOf (F (sqIn d)))])
  | .sample _, 0, _, _ => 0
  | .query i ps k, n, d, h => match answer h i ps with
    | some rows => grpF (k rows) n d (h ++ [Ev.query rows])
    | none => 0
  | .ret a, _, _, h => esc D h (.ret a)
  | .fail, _, _, h => esc D h .fail
  | .read k, _, _, h => esc D h (.read k)
  | .grind b k, _, _, h => esc D h (.grind b k)
  | .commit ht w k, _, _, h => esc D h (.commit ht w k)

/-- The group with its first squeeze answered by `u`, then at most `n` more. -/
noncomputable def grp1F : VerifierProgram Bool → ℕ → KeccakState → List Ev → ℝ≥0∞
  | .sample k, n, u, h => grpF D F (k (challengeOf u)) n u (h ++ [Ev.sample (challengeOf u)])
  | .query i ps k, n, u, h => match answer h i ps with
    | some rows => grp1F (k rows) n u (h ++ [Ev.query rows])
    | none => 0
  | .ret a, _, _, h => esc D h (.ret a)
  | .fail, _, _, h => esc D h .fail
  | .read k, _, _, h => esc D h (.read k)
  | .grind b k, _, _, h => esc D h (.grind b k)
  | .commit ht w k, _, _, h => esc D h (.commit ht w k)

/-- **The value of a record on a permutation**, its group of at most `g` states: for a state
record, doom at its history, the proof of work and the group from the state; for a first squeeze,
doom and the group with that squeeze answered. -/
noncomputable def termF (g : ℕ) : Compile.Rom.Shape × KeccakState → ℝ≥0∞
  | (.none, _) => 0
  | (.st h p pw, u) => ind (D h) * (powF pw u * grpF D F p (g - 1) u h)
  | (.sq h p, u) => ind (D h) * grp1F D F p (g - 1) u h

end Groups

/-! ## Trials -/

variable {X : Type} (σ : Seeds X) (P : VerifierProgram Bool)

/-- **The record of a forward `U` query at `x`**: leanVM's decoder on the derived log of the
queries before it. -/
noncomputable def recAt (rd : Reading) (ℓ : SplitLog) (x : KeccakState) : Compile.Rom.Shape :=
  (stepF σ P (derivedLog rd ℓ) (decode σ P (derivedLog rd ℓ)) x).1

theorem recAt_shapeOk (rd : Reading) (ℓ : SplitLog) (x : KeccakState) :
    ShapeOk P (recAt σ P rd ℓ x) :=
  stepF_shapeOk _ _

/-- The states of a group: the first and at most `verifierQueries` squeezes after it. -/
abbrev groupStates : ℕ := verifierQueries + 1

variable {P}

/-- **A hit**: the group of the record, its first state `V (U x)`, leaves the test's doom on the
tables within `groupStates` states. -/
def HitT {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ) (T : Tables) (κ : Compile.Rom.Shape)
    (x : KeccakState) : Prop :=
  1 ≤ termF (G.D T) T.perm groupStates (κ, T.perm x)

/-- **A trial at position `p`** of the log: a new forward `U` query at `x`, whose record
`rec (ℓ.take p) x`, read off the log before it, starts a group that hits. -/
def TrialAt {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest P w δ) (T : Tables)
    (rec : SplitLog → KeccakState → Compile.Rom.Shape) (ℓ : SplitLog) (p : ℕ) : Prop :=
  ∃ x a, ℓ[p]? = some (.fwd .u x, a) ∧ IsNew (ℓ.take p) (.fwd .u x) ∧
    HitT G T (rec (ℓ.take p) x) x

end
end Recursion.Split

/-
  Recursion.Salted.Preset.Discipline

  The calls of the four checks after the seed: every Keccak-256 input starts with the seed's bytes,
  every direct call of Keccak-f[1600] is in the seed's root set or keeps the capacity of an earlier
  direct answer; and so, over the permutation, they are rooted.
-/

import Recursion.Salted.Preset.Chain
import Recursion.Salted.Ideal.Proof
import Recursion.Salted.Ideal.Membership
import Recursion.Split.NoFail

/-!
# The discipline of the checks under the seed

**`SeedP ok σ X hist Q`**: every Keccak-256 input of `X` satisfies `ok`, every direct call is in
the seed's root set (`InRoot σ`) or has the capacity of an earlier direct answer (`hist`, newest
first), and every outcome satisfies `Q` with the answers at its end. A computation that only hashes
inputs satisfying `ok` (`HashOnly ok`) keeps it. Under the seed, `ok` is `keyedPrefix σ`: the input
starts with the seed's bytes.

The checks after the seed keep it from no answer (`seedP_collisionRest`, `seedP_batchingRest`,
`seedP_matrixRest`, `seedP_proofRest`): the keyed hash and the statement preimage start with the
seed, the membership and batching seed calls and the verifier's seed call have the seed in lanes `0`
to `3` and capacity zero, and every other direct call is a duplex call, which keeps the capacity of
the sponge's state. So does recording the answers (`seedP_logImpl`).

**Over the permutation** (`rootedR_of_seedP`): Keccak-256 is a chain of calls from the zero state,
the first in the root set of the digest its input starts with (`blockInput_inRoot`), the others
keeping the capacity of the answer before; so a computation under the discipline, its calls answered
over `π`, is rooted at the root sets of the salt and the seed.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm
open Recursion.Split (cap8 zero8 blockInput cap8_blockInput cap8_of_capOf cap8_of_capOf_zero)
open Common (PermutationEdges RandomPermutationOracles queryPermutation)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The discipline -/

/-- **Hash inputs under the seed** `σ`: those starting with the seed's bytes. -/
def keyedPrefix (σ : Digest) (x : Bytes) : Prop := digestBytes σ <+: x

/-- **Calls under the seed** `σ`: every Keccak-256 input satisfies `ok`, every direct call is in
the seed's root set or has the capacity of an earlier direct answer (`hist`, newest first), and
every outcome satisfies `Q` with the answers at its end. -/
def SeedP (ok : Bytes → Prop) (σ : Digest) {α : Type} :
    OracleComp KeccakCalls α → List KeccakState → (α → List KeccakState → Prop) → Prop
  | .pure a, hist, Q => Q a hist
  | .liftBind (.inl x) k, hist, Q => ok x ∧ ∀ u, SeedP ok σ (k u) hist Q
  | .liftBind (.inr x) k, hist, Q =>
      (InRoot σ x ∨ ∃ y ∈ hist, cap8 x = cap8 y) ∧ ∀ y, SeedP ok σ (k y) (y :: hist) Q

/-- **Hashes only**: every call is a Keccak-256 call of an input satisfying `ok`. -/
def HashOnly (ok : Bytes → Prop) {α : Type} : OracleComp KeccakCalls α → Prop
  | .pure _ => True
  | .liftBind (.inl x) k => ok x ∧ ∀ u, HashOnly ok (k u)
  | .liftBind (.inr _) _ => False

section Rules

variable {ok : Bytes → Prop} {σ : Digest} {α β : Type}

theorem seedP_query_bind (t : KeccakCalls.Domain)
    (k : KeccakCalls.Range t → OracleComp KeccakCalls α) (h : List KeccakState)
    (Q : α → List KeccakState → Prop) :
    SeedP ok σ (liftM (KeccakCalls.query t) >>= k) h Q ↔
      match t with
      | .inl x => ok x ∧ ∀ u, SeedP ok σ (k u) h Q
      | .inr x => (InRoot σ x ∨ ∃ y ∈ h, cap8 x = cap8 y) ∧ ∀ y, SeedP ok σ (k y) (y :: h) Q := by
  rcases t with x | x <;> exact Iff.rfl

theorem keyedOnly_query_bind (t : KeccakCalls.Domain)
    (k : KeccakCalls.Range t → OracleComp KeccakCalls α) :
    HashOnly ok (liftM (KeccakCalls.query t) >>= k) ↔
      match t with
      | .inl x => ok x ∧ ∀ u, HashOnly ok (k u)
      | .inr _ => False := by
  rcases t with x | x <;> exact Iff.rfl

theorem SeedP.mono {X : OracleComp KeccakCalls α} {h : List KeccakState}
    {Q R : α → List KeccakState → Prop} (hX : SeedP ok σ X h Q) (hQR : ∀ a h', Q a h' → R a h') :
    SeedP ok σ X h R := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => exact hQR a h hX
  | query_bind t k ih =>
    rw [seedP_query_bind] at hX ⊢
    rcases t with x | x
    · exact ⟨hX.1, fun u ↦ ih u (hX.2 u)⟩
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y)⟩

theorem SeedP.bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β}
    {h : List KeccakState} {Q : α → List KeccakState → Prop} {R : β → List KeccakState → Prop}
    (hX : SeedP ok σ X h Q) (hf : ∀ a h', Q a h' → SeedP ok σ (f a) h' R) :
    SeedP ok σ (X >>= f) h R := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => simpa using hf a h hX
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [seedP_query_bind] at hX ⊢
    rcases t with x | x
    · exact ⟨hX.1, fun u ↦ ih u (hX.2 u)⟩
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y)⟩

theorem seedP_pure (a : α) (h : List KeccakState) :
    SeedP ok σ (pure a : OracleComp KeccakCalls α) h fun _ h' ↦ h' = h := rfl

theorem HashOnly.seedP {X : OracleComp KeccakCalls α} (hX : HashOnly ok X) (h : List KeccakState) :
    SeedP ok σ X h fun _ h' ↦ h' = h := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [keyedOnly_query_bind] at hX
    rw [seedP_query_bind]
    rcases t with x | x
    · exact ⟨hX.1, fun u ↦ ih u (hX.2 u)⟩
    · exact hX.elim

theorem keyedOnly_pure (a : α) : HashOnly ok (pure a : OracleComp KeccakCalls α) := trivial

theorem HashOnly.bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β}
    (hX : HashOnly ok X) (hf : ∀ a, HashOnly ok (f a)) : HashOnly ok (X >>= f) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [keyedOnly_query_bind] at hX ⊢
    rcases t with x | x
    · exact ⟨hX.1, fun u ↦ ih u (hX.2 u)⟩
    · exact hX

theorem keyedOnly_callKeccak256 {x : Bytes} (hx : ok x) :
    HashOnly ok (callKeccak256 x) := by
  have : HashOnly ok (callKeccak256 x >>= pure) :=
    (keyedOnly_query_bind (.inl x) pure).mpr ⟨hx, fun _ ↦ trivial⟩
  simpa using this

theorem keyedOnly_mapM {γ : Type} (f : γ → OracleComp KeccakCalls β)
    (hf : ∀ c, HashOnly ok (f c)) : ∀ l : List γ, HashOnly ok (l.mapM f)
  | [] => trivial
  | c :: l => by
    rw [List.mapM_cons]
    exact (hf c).bind fun _ ↦ (keyedOnly_mapM f hf l).bind fun _ ↦ trivial

theorem seedP_mapM {γ : Type} (f : γ → OracleComp KeccakCalls β)
    (hf : ∀ c h, SeedP ok σ (f c) h fun _ _ ↦ True) :
    ∀ (l : List γ) (h : List KeccakState), SeedP ok σ (l.mapM f) h fun _ _ ↦ True
  | [], _ => trivial
  | c :: l, h => by
    rw [List.mapM_cons]
    exact (hf c h).bind fun _ h' _ ↦ (seedP_mapM f hf l h').bind fun _ _ _ ↦ trivial

end Rules

/-! ## The sponge -/

variable {ok : Bytes → Prop} {σ : Digest}

theorem cap8_duplexInput (sp : Sponge) : cap8 (duplexInput sp) = cap8 sp.state :=
  cap8_of_capOf (capOf_duplexInput' sp)

theorem seedP_duplex {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    SeedP ok σ (duplex callKeccakF1600 sp) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [duplex]
  exact (seedP_query_bind (.inr _) _ _ _).mpr
    ⟨Or.inr ⟨sp.state, hs, cap8_duplexInput sp⟩, fun y ↦ List.mem_cons_self⟩

theorem seedP_absorb {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (x : E) (tag : ℕ) :
    SeedP ok σ (Compile.absorb callKeccakF1600 sp x tag) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [Compile.absorb]
  split
  · exact (seedP_duplex hs).bind fun sp' h' hsp ↦ hsp
  · exact hs

theorem seedP_squeeze {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    SeedP ok σ (squeeze callKeccakF1600 sp) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [squeeze]
  exact (seedP_duplex hs).bind fun sp' h' hsp ↦ hsp

/-! ## Seed calls -/

theorem lane_ofFn_lt (f : Fin 25 → UInt64) {i : ℕ} (hi : i < 25) :
    Keccak.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := lane_ofFn f i hi

theorem inRoot_seedInput (d pi : Digest) : InRoot d (seedInput d pi) :=
  ⟨cap8_of_capOf_zero (capOf_seedInput d pi), laneDigest_seedInput d pi⟩

/-- **The seed call's input for two digests is in the root set of its IV.** -/
theorem inRoot_seedInput₂ (d pi sd : Digest) : InRoot d (SecondDigest.seedInput₂ d pi sd) :=
  ⟨cap8_of_capOf_zero (SecondDigest.capOf_seedInput₂ d pi sd),
    SecondDigest.laneDigest_seedInput₂ d pi sd⟩

theorem inRoot_membershipSeedInput (label seed root : Digest) :
    InRoot seed (membershipSeedInput label seed root) := by
  refine ⟨cap8_of_capOf_zero ?_, laneDigest_of_lanes fun i hi ↦ ?_⟩
  · funext i
    rw [capOf, membershipSeedInput, lane_ofFn_lt _ (by omega)]
    simp only [show ¬ (16 + (i : ℕ) < 4) by omega, show ¬ (16 + (i : ℕ) < 8) by omega,
      show ¬ (16 + (i : ℕ) < 12) by omega, ↓reduceDIte]
    rfl
  · rw [membershipSeedInput, lane_ofFn_lt _ (by omega)]
    simp [hi]

/-! ## The keyed calls -/

theorem prefix_keyedInput (seed : Digest) (x : Bytes) : digestBytes seed <+: keyedInput seed x := by
  rw [keyedInput, List.append_assoc]
  exact List.prefix_append _ _

theorem keyedOnly_keyedHashCall (seed : Digest) (x : Bytes) :
    HashOnly (keyedPrefix seed) (keyedHashCall seed x) :=
  keyedOnly_callKeccak256 (prefix_keyedInput seed x)

theorem keyedOnly_statementDigestCall (seed : Digest) (s : NodeStatement) (n : ℕ) :
    HashOnly (keyedPrefix seed) (statementDigestCall seed s n) := by
  unfold statementDigestCall
  refine (keyedOnly_keyedHashCall seed _).bind fun _ ↦ (keyedOnly_keyedHashCall seed _).bind
    fun _ ↦ keyedOnly_callKeccak256 ?_
  simp only [statementPreimageFrom, List.append_assoc]
  exact List.prefix_append _ _

theorem keyedOnly_keyedAnswerCall (guest : LeanIsaProgram) (seed : Digest) (x : Bytes) :
    HashOnly (keyedPrefix seed) (keyedAnswerCall guest seed x) := by
  unfold keyedAnswerCall
  split
  · exact keyedOnly_pure _
  · exact keyedOnly_keyedHashCall seed x

theorem seedP_membershipChallengeCall (seed root : Digest) (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (membershipChallengeCall seed root) h fun _ _ ↦ True := by
  unfold membershipChallengeCall
  refine (seedP_query_bind (.inr _) _ h _).mpr
    ⟨Or.inl (inRoot_membershipSeedInput _ _ _), fun state ↦ ?_⟩
  exact (seedP_squeeze (sp := ⟨state, []⟩) List.mem_cons_self).bind fun r _ _ ↦ by
    rcases r with ⟨c, sp⟩
    trivial

/-! ## The verifier under the keyed answers -/

section Verifier

variable (H : Bytes → OracleComp KeccakCalls Digest) (hH : ∀ a, HashOnly ok (H a))
include hH

theorem keyedOnly_climb : ∀ (node : Digest) (q : ℕ) (path : List Digest),
    HashOnly ok (climbWithHash H node q path)
  | _, _, [] => trivial
  | node, q, s :: ss => by
    simp only [climbWithHash]
    split <;> exact (hH _).bind fun _ ↦ keyedOnly_climb _ _ ss

theorem keyedOnly_openOne (root : Digest) (height width q : ℕ) (o : Opening) :
    HashOnly ok (openOneWithHash H root height width q o) := by
  simp only [openOneWithHash]
  split
  · exact (hH _).bind fun _ ↦ (keyedOnly_climb H hH _ _ _).bind fun _ ↦ trivial
  · trivial

theorem keyedOnly_openAll (root : Digest) (height width : ℕ) :
    ∀ (qs : List ℕ) (os : List Opening),
      HashOnly ok (openAllWithHash H root height width qs os)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | q :: qs, o :: os => by
    simp only [openAllWithHash]
    refine (keyedOnly_openOne H hH _ _ _ _ _).bind fun b ↦ ?_
    split
    · exact (keyedOnly_openAll root height width qs os).bind fun _ ↦ trivial
    · trivial

theorem keyedOnly_openPhase (root : Digest) (height width : ℕ) (ps : List ℕ)
    (phase : List Opening) : HashOnly ok (openPhaseWithHash H root height width ps phase) := by
  unfold openPhaseWithHash
  split
  · exact (keyedOnly_openAll H hH root height width ps phase).bind fun _ ↦ by split <;> trivial
  · trivial

/-- **The compiled run keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem seedP_run {α : Type} (P : VerifierProgram α) :
    ∀ (s : VerifierProgramState) (h : List KeccakState), s.sponge.state ∈ h →
      SeedP ok σ (Compile.runWithHash H callKeccakF1600 P s) h fun _ _ ↦ True := by
  induction P with
  | ret a => intro s h _; trivial
  | fail => intro s h _; trivial
  | read k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · trivial
    · exact (seedP_absorb hs _ _).bind fun sp h' hsp ↦ ih _ _ _ hsp
  | sample k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    exact (seedP_squeeze hs).bind fun r h' hr ↦ ih _ _ _ hr
  | grind bits k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · trivial
    · refine (seedP_absorb hs _ _).bind fun sp h' hsp ↦ ?_
      refine (seedP_squeeze hsp).bind fun r h'' hr ↦ ?_
      split
      · exact ih _ _ hr
      · trivial
  | commit height width k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · refine (seedP_absorb hs _ _).bind fun sp h' hsp ↦ ?_
      refine (seedP_absorb hsp _ _).bind fun sp' h'' hsp' ↦ ?_
      split
      · exact ih _ _ hsp'
      · trivial
    · trivial
  | query i ps k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · refine ((keyedOnly_openPhase H hH _ _ _ _ _).seedP h).bind fun r h' hh ↦ ?_
      subst hh
      split
      · exact ih _ _ _ hs
      · trivial
    · trivial

theorem seedP_runProof (P : VerifierProgram Bool) {seed : KeccakState} {h : List KeccakState}
    (hs : seed ∈ h) (π : Proof) :
    SeedP ok σ (runProofWithHash H callKeccakF1600 P seed π) h fun _ _ ↦ True := by
  simp only [runProofWithHash]
  refine (seedP_run H hH P _ h hs).bind fun r h' _ ↦ ?_
  split <;> trivial

end Verifier

/-- **The verifier with a second public digest under the keyed answers keeps the discipline**: its
seed call is the seed's input for two digests, in the seed's root set, the rest duplex calls and
keyed hashes. -/
theorem seedP_verifyKeyed (guest : LeanIsaProgram) (seed : Digest)
    (input : SecondDigest.PublicInput₂) (π : Proof) (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (Rom.verify (keyedAnswerCall guest seed) callKeccakF1600
      (SecondDigest.seedOf₂ guest input) (SecondDigest.programOf₂ guest input) π) h
      fun _ _ ↦ True := by
  have hseed : (SecondDigest.seedOf₂ guest input).run (keyedAnswerCall guest seed)
      callKeccakF1600 = callKeccakF1600 (SecondDigest.seedInput₂ seed
        (publicInputDigest input.first) (publicInputDigest input.second)) := by
    simp [Seed.run, Seed.hsRun, SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, keyedAnswerCall,
      ivInput]
  rw [Rom.verify, hseed]
  exact (seedP_query_bind (.inr _) _ h _).mpr ⟨Or.inl (inRoot_seedInput₂ _ _ _), fun y ↦
    seedP_runProof _ (keyedOnly_keyedAnswerCall guest seed) _ List.mem_cons_self π⟩

/-! ## The checks after the seed -/

theorem seedP_collisionRecordCheck (seed : Digest) (r : CollisionRecord) (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (r.check seed) h fun _ _ ↦ True := by
  cases r with
  | payloads inputs =>
    exact ((keyedOnly_mapM _ (keyedOnly_keyedHashCall seed) inputs).seedP h).mono
      fun _ _ _ ↦ trivial
  | statement s n =>
    refine ((((keyedOnly_keyedHashCall seed _).bind fun _ ↦
      (keyedOnly_keyedHashCall seed _).bind fun _ ↦ (keyedOnly_callKeccak256 ?_).bind fun _ ↦
        keyedOnly_pure _)).seedP h).mono fun _ _ _ ↦ trivial
    simp only [statementPreimageFrom, List.append_assoc]
    exact List.prefix_append _ _
  | daClaim claim =>
    exact (((keyedOnly_keyedHashCall seed _).bind fun _ ↦ keyedOnly_pure _).seedP h).mono
      fun _ _ _ ↦ trivial
  | derivedDaClaim root =>
    exact (seedP_membershipChallengeCall seed root h).bind fun _ h' _ ↦
      (((keyedOnly_keyedHashCall seed _).bind fun _ ↦ keyedOnly_pure _).seedP h').mono
        fun _ _ _ ↦ trivial

theorem seedP_absorbAllCall :
    ∀ (xs : List E) {sp : Sponge} {h : List KeccakState}, sp.state ∈ h →
      SeedP (keyedPrefix σ) σ (absorbAllCall sp xs) h fun sp' h' ↦ sp'.state ∈ h'
  | [], _, _, hs => hs
  | x :: xs, sp, h, hs => by
    unfold absorbAllCall
    rw [List.foldlM_cons]
    exact (seedP_absorb hs x _).bind fun _ _ hsp ↦ seedP_absorbAllCall xs hsp

theorem seedP_childrenFold (seed : Digest) :
    ∀ (children : List (Child × ℕ)) {sp : Sponge} {h : List KeccakState}, sp.state ∈ h →
      SeedP (keyedPrefix seed) seed (children.foldlM (fun sponge child ↦ do
          let digest ← statementDigestCall seed child.1.statement child.2
          let claims : ChildClaims :=
            ⟨digest, child.1.freshClaim, child.1.statement.deferredClaim⟩
          absorbAllCall sponge (Guest.Batch.childCells claims)) sp) h
        fun sp' h' ↦ sp'.state ∈ h'
  | [], _, _, hs => hs
  | child :: children, sp, h, hs => by
    rw [List.foldlM_cons]
    refine SeedP.bind (Q := fun sp' h' ↦ sp'.state ∈ h') ?_ fun _ _ hsp ↦
      seedP_childrenFold seed children hsp
    exact ((keyedOnly_statementDigestCall seed child.1.statement child.2).seedP h).bind
      fun _ h' hh ↦ by
      subst hh
      exact seedP_absorbAllCall _ hs

theorem seedP_roundsCall :
    ∀ (rounds : List (E × E)) {state : KeccakState} {h : List KeccakState}, state ∈ h →
      SeedP (keyedPrefix σ) σ (roundsCall state rounds) h fun _ _ ↦ True
  | [], _, _, _ => trivial
  | round :: rounds, state, h, hs => by
    unfold roundsCall
    exact (seedP_absorb (sp := ⟨state, []⟩) hs _ _).bind fun _ _ h1 ↦
      (seedP_absorb h1 _ _).bind fun _ _ h2 ↦ (seedP_squeeze h2).bind fun r _ h3 ↦ by
        rcases r with ⟨c, sp⟩
        exact (seedP_roundsCall rounds h3).bind fun _ _ _ ↦ trivial

theorem seedP_batchingRecordCheck (seed : Digest) (r : BatchingRecord) (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (r.check seed) h fun _ _ ↦ True := by
  unfold BatchingRecord.check
  dsimp only
  refine (seedP_query_bind (.inr _) _ h _).mpr ⟨Or.inl (inRoot_seedInput _ _), fun state ↦ ?_⟩
  refine (seedP_absorbAllCall _ (sp := ⟨state, []⟩) List.mem_cons_self).bind fun _ _ h1 ↦ ?_
  refine (seedP_childrenFold seed (r.children.zip r.childCounts) h1).bind fun _ _ h2 ↦ ?_
  refine (seedP_squeeze h2).bind fun p _ h3 ↦ ?_
  rcases p with ⟨c, sp⟩
  exact (seedP_roundsCall _ h3).bind fun _ _ _ ↦ trivial

theorem keyedOnly_keyedMerkleRootM (seed : Digest) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes),
      (∀ i, HashOnly (keyedPrefix seed) (f i)) →
        HashOnly (keyedPrefix seed) (LeanDa.merkleRootMWithHash (keyedDaHash seed) d f)
  | 0, _, hf => hf 0
  | d + 1, _, hf => keyedOnly_keyedMerkleRootM seed d _ fun _ ↦
      (hf _).bind fun _ ↦ (hf _).bind fun _ ↦ by
        rw [keyedDaHash, map_eq_bind_pure_comp]
        exact (keyedOnly_keyedHashCall seed _).bind fun _ ↦ keyedOnly_pure _

theorem seedP_matrixRecordCheck (seed : Digest) (r : MatrixRecord) (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (r.check seed) h fun _ _ ↦ True := by
  unfold MatrixRecord.check
  refine (seedP_membershipChallengeCall seed r.root h).bind fun _ h' _ ↦ ?_
  have hc : HashOnly (keyedPrefix seed) (LeanDa.commitCellsMWithHash (keyedDaHash seed)
      (LeanDa.cellsOfRows r.matrix.rows)) :=
    keyedOnly_keyedMerkleRootM seed _ _ fun _ ↦ keyedOnly_keyedMerkleRootM seed 7 _ fun _ ↦ by
      rw [LeanDa.cellLeavesMWithHash, keyedDaHash, map_eq_bind_pure_comp]
      exact (keyedOnly_keyedHashCall seed _).bind fun _ ↦ keyedOnly_pure _
  exact (hc.seedP h').bind fun _ _ _ ↦ trivial

theorem seedP_proofRecordsCheck (guest : LeanIsaProgram) (seed : Digest) (r : ProofRecords)
    (h : List KeccakState) :
    SeedP (keyedPrefix seed) seed (ProofRecords.check guest seed r) h fun _ _ ↦ True := by
  unfold ProofRecords.check
  refine ((keyedOnly_mapM _ (keyedOnly_keyedAnswerCall guest seed) _).seedP h).bind
    fun _ h' _ ↦ ?_
  refine (seedP_mapM _ (fun p h'' ↦ ?_) r.proofs h').bind fun _ _ _ ↦ trivial
  exact ((keyedOnly_statementDigestCall seed p.1 p.2.1).seedP h'').bind fun d h₃ hh ↦
    seedP_verifyKeyed guest seed _ p.2.2 h₃

/-! ## Recording the answers -/

theorem seedP_logImpl {α : Type} {X : OracleComp KeccakCalls α} {h : List KeccakState}
    {Q : α → List KeccakState → Prop} (hX : SeedP (keyedPrefix σ) σ X h Q) :
    ∀ ℓ : Log, SeedP (keyedPrefix σ) σ ((simulateQ logImpl X).run ℓ) h fun r h' ↦ Q r.1 h' := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a =>
    intro ℓ
    simp only [simulateQ_pure, StateT.run_pure]
    exact hX
  | query_bind t k ih =>
    intro ℓ
    rw [run_logImpl_query_bind]
    rw [seedP_query_bind] at hX ⊢
    rcases t with x | x
    · exact ⟨hX.1, fun u ↦ ih u (hX.2 u) _⟩
    · exact ⟨hX.1, fun y ↦ ih y (hX.2 y) _⟩

/-! ## Over the permutation -/

theorem RootedR.bind_of {roots : KeccakState → Prop} {α β : Type}
    {X : OracleComp RandomPermutationOracles α} {f : α → OracleComp RandomPermutationOracles β}
    {hist : List KeccakState} (hX : RootedR roots X hist)
    (hf : ∀ a hist', hist ⊆ hist' → RootedR roots (f a) hist') :
    RootedR roots (X >>= f) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => simpa using hf a hist (List.Subset.refl _)
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [rootedR_query_bind] at hX ⊢
    rcases t with n | q
    · exact fun u ↦ ih u (hX u) hf
    · cases q with
      | forward x =>
        exact ⟨hX.1, fun y ↦ ih y (hX.2 y) fun a h' hs ↦
          hf a h' (List.Subset.trans (List.subset_cons_self y hist) hs)⟩
      | inverse y => exact hX.elim

theorem rootedR_queryPermutation {roots : KeccakState → Prop} {x : KeccakState}
    {hist : List KeccakState} (hx : roots x ∨ ∃ y ∈ hist, cap8 x = cap8 y) :
    RootedR roots (queryPermutation x) hist := by
  have : RootedR roots (queryPermutation x >>= pure) hist :=
    (rootedR_query_bind (.inr (.forward x)) pure hist).mpr ⟨hx, fun _ ↦ trivial⟩
  simpa using this

theorem rootedR_absorbWith (ρ : Digest) (n : ℕ) :
    ∀ (st : KeccakState) (data : List UInt8) (hist : List KeccakState),
      ((st = Vector.replicate 25 0 ∧ 32 ≤ data.length ∧
          ∀ j < 32, data.getD j 0 = (digestBytes σ).getD j 0) ∨ st ∈ hist) →
      RootedR (IsRoot ρ (some σ)) (absorbWith queryPermutation n st data) hist := by
  have hroot : ∀ {st : KeccakState} {block : List UInt8} {hist : List KeccakState},
      ((st = Vector.replicate 25 0 ∧ ∀ j < 32, block.getD j 0 = (digestBytes σ).getD j 0) ∨
        st ∈ hist) →
      IsRoot ρ (some σ) (blockInput st block) ∨
        ∃ y ∈ hist, cap8 (blockInput st block) = cap8 y := by
    intro st block hist h
    rcases h with ⟨rfl, hb⟩ | hs
    · exact Or.inl (Or.inr ⟨σ, rfl, blockInput_inRoot hb⟩)
    · exact Or.inr ⟨st, hs, cap8_blockInput _ _⟩
  induction n with
  | zero =>
    intro st data hist h
    simp only [absorbWith, absorbBlockWith_eq]
    refine rootedR_queryPermutation (hroot ?_)
    rcases h with ⟨rfl, hlen, hd⟩ | hs
    · exact Or.inl ⟨rfl, fun j hj ↦ (getD_padBlock_lt (by omega) (by omega)).trans (hd j hj)⟩
    · exact Or.inr hs
  | succ n ih =>
    intro st data hist h
    simp only [absorbWith, absorbBlockWith_eq]
    refine (rootedR_query_bind (.inr (.forward _)) _ hist).mpr ⟨hroot ?_, fun y ↦
      ih y _ _ (Or.inr List.mem_cons_self)⟩
    rcases h with ⟨rfl, -, hd⟩ | hs
    · exact Or.inl ⟨rfl, fun j hj ↦ (getD_take_lt (by unfold rate; omega)).trans (hd j hj)⟩
    · exact Or.inr hs

/-- **Keccak-256 over `π` of an input starting with the seed's bytes is rooted.** -/
theorem rootedR_keccak256 (ρ : Digest) {x : Bytes} (hx : digestBytes σ <+: x)
    (hist : List KeccakState) :
    RootedR (IsRoot ρ (some σ)) (keccak256With queryPermutation x) hist := by
  obtain ⟨rest, rfl⟩ := hx
  have hlen : (digestBytes σ).length = 32 := digestBytes_length σ
  refine RootedR.bind (rootedR_absorbWith ρ _ _ _ _ (Or.inl ⟨rfl, ?_, fun j hj ↦ ?_⟩))
    fun _ ↦ trivial
  · rw [List.length_append]
    omega
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j < (digestBytes σ).length by omega)]

/-- **Over the permutation, a computation under the discipline is rooted** at the root sets of the
salt and the seed. -/
theorem rootedR_of_seedP (ρ : Digest) {α : Type} (X : OracleComp KeccakCalls α) :
    ∀ (hK hR : List KeccakState) (Q : α → List KeccakState → Prop),
      SeedP (keyedPrefix σ) σ X hK Q → hK ⊆ hR →
        RootedR (IsRoot ρ (some σ)) (simulateQ keccakCallsOverQueryPermutation X) hR := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; trivial
  | query_bind t k ih =>
    intro hK hR Q hX hs
    rw [seedP_query_bind] at hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    rcases t with x | x
    · exact RootedR.bind_of (rootedR_keccak256 ρ hX.1 hR) fun u hR' hs' ↦
        ih u hK hR' Q (hX.2 u) (List.Subset.trans hs hs')
    · refine (rootedR_query_bind (.inr (.forward x)) _ hR).mpr ⟨?_, fun y ↦
        ih y (y :: hK) (y :: hR) Q (hX.2 y) (List.cons_subset_cons y hs)⟩
      rcases hX.1 with h | ⟨y, hy, h⟩
      · exact Or.inl (Or.inr ⟨σ, rfl, h⟩)
      · exact Or.inr ⟨y, hs hy, h⟩

end Recursion.Salted

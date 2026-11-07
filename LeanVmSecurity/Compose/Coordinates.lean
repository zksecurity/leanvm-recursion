/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Layout
public import LeanVmSecurity.Compose.WhirWeights

/-! The initial WHIR fold rotates the high interleaving coordinates before the low stack coordinates. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol

/-- Reindex Boolean vertices by a permutation of coordinate positions. -/
def cubePermutation {n : ℕ} (perm : Fin n ≃ Fin n) : Whir.Cube n ≃ Whir.Cube n where
  toFun u := u ∘ perm
  invFun u := u ∘ perm.symm
  left_inv u := by funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv u := by funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Equality weights are invariant under a simultaneous permutation of both inputs. -/
theorem eqWeight_permute {n : ℕ} (perm : Fin n ≃ Fin n) (point : Fin n → E) (u : Whir.Cube n) :
    Whir.eqWeight (point ∘ perm) (u ∘ perm) = Whir.eqWeight point u := by
  exact perm.prod_comp (fun i => if u i then point i else 1 - point i)

/-- Permuting a table's Boolean inputs permutes the MLE point in the same direction. -/
theorem mle_permute {n : ℕ} (perm : Fin n ≃ Fin n) (table : Whir.Table E n) (point : Fin n → E) :
    Whir.mle (fun u => table (u ∘ perm)) point = Whir.mle table (point ∘ perm) := by
  unfold Whir.mle
  conv_rhs => rw [← (cubePermutation perm).sum_comp]
  simp only [cubePermutation, Equiv.coe_fn_mk, eqWeight_permute]

/-- Pull a weighted claim back to the same table with permuted coordinates. -/
def permuteClaim {F : Type} {n : ℕ} (perm : Fin n ≃ Fin n) (claim : Whir.Claim F n) : Whir.Claim F n :=
  ⟨fun u => claim.weight (u ∘ perm.symm), claim.value⟩

/-- Weighted-claim satisfaction is invariant under inverse reindexing of its weight. -/
theorem permuteClaim_holds {n : ℕ} (perm : Fin n ≃ Fin n) (claim : Whir.Claim E n)
    (table : Whir.Table K n) :
    (permuteClaim perm claim).Holds (fun u => ofK (table u)) ↔
      claim.Holds (fun u => ofK (table (u ∘ perm))) := by
  unfold Whir.Claim.Holds permuteClaim
  rw [← (cubePermutation perm).sum_comp]
  simp only [cubePermutation, Equiv.coe_fn_mk, Function.comp_def, Equiv.apply_symm_apply]

/-- Power batching preserves a common reindexing of every claim's weight. -/
theorem batch_permuteClaim {F : Type} [CommRing F] {n : ℕ} (perm : Fin n ≃ Fin n)
    (claims : List (Whir.Claim F n)) (lam : F) :
    Whir.batch (claims.map (permuteClaim perm)) lam = permuteClaim perm (Whir.batch claims lam) := by
  induction claims with
  | nil => rfl
  | cons claim claims ih =>
      rw [List.map_cons, batch_cons, batch_cons, ih]
      rfl

/-- Reindex the physical stack interface without changing its logical assignment or obligations. -/
def StackLayout.permute {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (perm : Fin M ≃ Fin M) : StackLayout prog layout M p where
  interpret q := stack.interpret (fun u => q (u ∘ perm))
  ring :=
    { packed q := stack.ring.packed (fun u => q (u ∘ perm))
      slices q := stack.ring.slices (fun u => q (u ∘ perm))
      lift point := stack.ring.lift point ∘ perm
      boolean q := stack.ring.boolean (fun u => q (u ∘ perm))
      packing q := stack.ring.packing (fun u => q (u ∘ perm))
      read q point := (stack.ring.read (fun u => q (u ∘ perm)) point).trans
        (mle_permute perm (fun u => ofK (q u)) (stack.ring.lift point)) }
  bits q := stack.bits (fun u => q (u ∘ perm))
  columnClaim claim := permuteClaim perm (stack.columnClaim claim)
  keccakHeight := stack.keccakHeight
  fits q := stack.fits (fun u => q (u ∘ perm))
  column_correct q claim ordinary := (permuteClaim_holds perm _ q).trans
    (stack.column_correct (fun u => q (u ∘ perm)) claim ordinary)
  virtual_correct q := stack.virtual_correct (fun u => q (u ∘ perm))
  slices_correct q := stack.slices_correct (fun u => q (u ∘ perm))
  packed_correct q := stack.packed_correct (fun u => q (u ∘ perm))
  keccak_semantics q := stack.keccak_semantics (fun u => q (u ∘ perm))

/-- A lifted equality weight is pulled back by the inverse vertex permutation. -/
theorem eqWeight_pullback {n : ℕ} (perm : Fin n ≃ Fin n) (point : Fin n → E) :
    Whir.eqWeight (point ∘ perm) = fun u => Whir.eqWeight point (u ∘ perm.symm) := by
  funext u
  have same := eqWeight_permute perm point (u ∘ perm.symm)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using same

/-- Ring-switch twists and their coefficients commute with the initial stack reindexing. -/
theorem StackLayout.permute_ringClaim {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (perm : Fin M ≃ Fin M)
    (statement : RingSwitch.Statement (p + 10)) (coefficients : Vector E 6) :
    RingSwitch.outputClaim (stack.permute perm).ring statement coefficients =
      permuteClaim perm (RingSwitch.outputClaim stack.ring statement coefficients) := by
  apply congrArg (fun weight => (⟨weight, RingSwitch.ringTarget statement coefficients⟩ : Whir.Claim E M))
  funext u
  simp only [RingSwitch.ringWeight, StackLayout.permute, eqWeight_pullback]
  rfl

/-- The committed-middle opening is transported with the same inverse coordinate permutation. -/
theorem StackLayout.permute_wordClaim {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (perm : Fin M ≃ Fin M)
    (transcript : Keccak.Gkr.Transcript E p) :
    wordClaim (stack.permute perm) transcript = permuteClaim perm (wordClaim stack transcript) := by
  apply congrArg (fun weight => (⟨weight, transcript.openings.outputValue⟩ : Whir.Claim E M))
  exact eqWeight_pullback perm _

/-- Every ordinary physical claim carries the same coordinate pullback. -/
theorem StackLayout.permute_physicalClaims {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (perm : Fin M ≃ Fin M) (claims : List ColumnClaim) :
    physicalClaims (stack.permute perm) claims = (physicalClaims stack claims).map (permuteClaim perm) := by
  simp only [physicalClaims, StackLayout.permute, List.map_map, Function.comp_def]

/-- The entire outer opening pool, including ring twists and the middle word, rotates together. -/
theorem OuterOutput.claims_permute {prog : Program} {layout : Layout} {M p : ℕ}
    (out : OuterOutput p) (stack : StackLayout prog layout M p) (input : PublicInput)
    (perm : Fin M ≃ Fin M) :
    out.claims (stack.permute perm) input = (out.claims stack input).map (permuteClaim perm) := by
  simp only [OuterOutput.claims, openingClaims, StackLayout.permute_ringClaim,
    StackLayout.permute_physicalClaims, StackLayout.permute_wordClaim,
    List.map_cons, List.map_append, List.map_nil]

/-- Initial lane coordinates occupy the high stack bits and the first ideal WHIR coordinates. -/
def initialPermutation : {n : ℕ} → Whir.Schedule K n → (Fin n ≃ Fin n)
  | _, .last lanes tail _ _ =>
      (finAddFlip (m := lanes) (n := tail)).trans (finCongr (Nat.add_comm tail lanes))
  | _, @Whir.Schedule.more _ tail lanes _ _ _ =>
      (finAddFlip (m := lanes) (n := tail)).trans (finCongr (Nat.add_comm tail lanes))

/-- Materialize both directions of the initial coordinate permutation once. -/
@[noinline, nospecialize] def initialPermutationPrepared {n : ℕ} (schedule : Whir.Schedule K n) :
    Fin n ≃ Fin n :=
  let perm : Fin n ≃ Fin n := match schedule with
    | .last lanes tail _ _ =>
      (finAddFlip (m := lanes) (n := tail)).trans (finCongr (Nat.add_comm tail lanes))
    | @Whir.Schedule.more _ tail lanes _ _ _ =>
      (finAddFlip (m := lanes) (n := tail)).trans (finCongr (Nat.add_comm tail lanes))
  let forward := Vector.ofFn perm
  let backward := Vector.ofFn perm.symm
  { toFun := fun i => forward[i]
    invFun := fun i => backward[i]
    left_inv := by intro i; simp only [forward, backward, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    right_inv := by intro i; simp only [forward, backward, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply] }

/-- Cached coordinate lookups preserve the exact initial permutation and its inverse. -/
@[csimp] theorem initialPermutation_code : @initialPermutation = @initialPermutationPrepared := by
  funext n schedule
  apply Equiv.ext
  intro i
  cases schedule <;> simp only [initialPermutationPrepared, initialPermutation,
    Equiv.coe_fn_mk, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]

/-- Batched physical claims evaluate at the rotated initial point after reindexing for WHIR. -/
theorem initial_batch_rotation {n : ℕ} (schedule : Whir.Schedule K n)
    (claims : List (Whir.Claim E n)) (lam : E) (point : Fin n → E) :
    Whir.mle (Whir.batch (claims.map (permuteClaim (initialPermutation schedule))) lam).weight point =
      Whir.mle (Whir.batch claims lam).weight (point ∘ (initialPermutation schedule).symm) := by
  rw [batch_permuteClaim]
  exact mle_permute (initialPermutation schedule).symm _ point

/-- All outer opening weights use the physical initial point with the high lane block rotated. -/
theorem OuterOutput.initial_batch_rotation {prog : Program} {layout : Layout} {M p : ℕ}
    (out : OuterOutput p) (stack : StackLayout prog layout M p) (input : PublicInput)
    (schedule : Whir.Schedule K M) (lam : E) (point : Fin M → E) :
    Whir.mle (Whir.batch (out.claims (stack.permute (initialPermutation schedule)) input) lam).weight point =
      Whir.mle (Whir.batch (out.claims stack input) lam).weight
        (point ∘ (initialPermutation schedule).symm) := by
  rw [OuterOutput.claims_permute]
  exact LeanVmSecurity.Compose.initial_batch_rotation schedule (out.claims stack input) lam point

/-- Production evaluates the original stack with the initial lane block moved to its high bits. -/
theorem initial_mle_rotation {n : ℕ} (schedule : Whir.Schedule K n)
    (weight : Whir.Table E n) (point : Fin n → E) :
    Whir.mle (fun u => weight (u ∘ (initialPermutation schedule).symm)) point =
      Whir.mle weight (point ∘ (initialPermutation schedule).symm) :=
  mle_permute (initialPermutation schedule).symm weight point

/-- The physical point places tail coordinates before the initial fold coordinates. -/
theorem initialPermutation_rotation (lanes tail : ℕ) (encoding : Whir.Encoding K tail)
    (queries : ℕ) (folds : Fin lanes → E) (remaining : Fin tail → E) :
    (Fin.append folds remaining) ∘ (initialPermutation (.last lanes tail encoding queries)).symm =
      (Fin.append remaining folds) ∘ (finCongr (Nat.add_comm lanes tail)) := by
  funext i
  change Fin.append folds remaining
      ((finAddFlip (m := lanes) (n := tail)).symm (Fin.cast (Nat.add_comm tail lanes).symm i)) =
    Fin.append remaining folds (Fin.cast (Nat.add_comm tail lanes).symm i)
  generalize Fin.cast (Nat.add_comm tail lanes).symm i = j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [← finAddFlip_apply_natAdd k lanes, Equiv.symm_apply_apply]
    simp only [Fin.append_right, finAddFlip_apply_natAdd, Fin.append_left]
  · rw [← finAddFlip_apply_castAdd k tail, Equiv.symm_apply_apply]
    simp only [Fin.append_left, finAddFlip_apply_castAdd, Fin.append_right]

end LeanVmSecurity.Compose

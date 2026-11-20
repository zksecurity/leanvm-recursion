/-
  Recursion.Salted.Ideal.Collision

  The salted collision and seed-link games against two random functions: a birthday bound on the
  log's hash answers.
-/

module

public import Recursion.Salted.Ideal.Answers
public import Recursion.Rom.Membership
public import Recursion.Rom.Hits

/-!
# Collision and seed link against two random functions

In leanVM's two-oracle model a log **collides** (`HashCollides`) when two different hash inputs of
it have one answer or a hash answer is the zero digest. A fresh hash answer makes a log collide
only if it is one of the log's answers or zero: at most `|ℓ| + 1` of the `2^256` digests. So a run
of at most `N` queries ends colliding with probability at most `N · N/2^256`
(`prob_hashCollides_le`, leanVM's potential bound).

Both games won at the answers of a log make it collide: a win of the collision game is two
different strings with one answer or a string with the zero digest (`hashCollides_of_collision`);
a win of the seed-link game is two statement preimages with one answer, one starting with the seed
and the other with another seed (`hashCollides_of_seedLink`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **The log collides**: two different hash inputs with one answer, or a hash answer that is the
zero digest. -/
def HashCollides (ℓ : Log) : Prop :=
  (∃ x y d, x ≠ y ∧ lookH ℓ x = some d ∧ lookH ℓ y = some d) ∨ ∃ x, lookH ℓ x = some zeroDigest

theorem hashCollides_append_inl {ℓ : Log} {x : Bytes} (hx : lookH ℓ x = none) {u : Digest}
    (h : HashCollides (ℓ ++ [.inl (x, u)])) : HashCollides ℓ ∨ u ∈ zeroDigest :: hOuts ℓ := by
  simp only [HashCollides, lookH_append_inl hx] at h
  rcases h with ⟨y, y', d, hne, hy, hy'⟩ | ⟨y, hy⟩
  · by_cases h1 : y = x
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, Ne.symm hne] at hy hy'
      subst hy
      exact Or.inr (List.mem_cons_of_mem _ (mem_hOuts_of_lookH hy'))
    · by_cases h2 : y' = x
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at hy hy'
        subst hy'
        exact Or.inr (List.mem_cons_of_mem _ (mem_hOuts_of_lookH hy))
      · simp only [h1, h2, ↓reduceIte] at hy hy'
        exact Or.inl (Or.inl ⟨y, y', d, hne, hy, hy'⟩)
  · by_cases h1 : y = x
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at hy
      exact Or.inr (hy ▸ List.mem_cons_self)
    · simp only [h1, ↓reduceIte] at hy
      exact Or.inl (Or.inr ⟨y, hy⟩)

theorem length_hOuts_le (ℓ : Log) : (hOuts ℓ).length ≤ ℓ.length := by
  unfold hOuts leftOf
  simp only [List.length_map]
  exact List.length_filterMap_le _ _

/-- The potential: `1` on a log that collides. -/
noncomputable def collidePot (ℓ : Log) : ℝ≥0∞ := ind (HashCollides ℓ)

/-- **The potential's step**: below `N` entries, a fresh answer raises it by at most `N/2^256` in
expectation. -/
theorem collidePot_logStepBelow (N : ℕ) :
    LogStepBelow N collidePot ((N : ℝ≥0∞) / 2 ^ 256) := by
  refine ⟨fun ℓ x hl hx ↦ ?_, fun ℓ s _ _ ↦ ?_⟩
  · have hx' : lookH ℓ x = none := (lookL_eq_none_iff ℓ x).mpr hx
    have hstep : ∀ u, collidePot (ℓ ++ [.inl (x, u)]) ≤
        ind (u ∈ zeroDigest :: hOuts ℓ) + collidePot ℓ := fun u ↦
      (ind_mono (hashCollides_append_inl hx')).trans
        ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
    have h1 : (∑ u, collidePot (ℓ ++ [.inl (x, u)])) / Fintype.card Digest ≤
        (∑ u, (ind (u ∈ zeroDigest :: hOuts ℓ) + collidePot ℓ)) / Fintype.card Digest :=
      ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hstep u) _
    rw [avg_add_const] at h1
    refine h1.trans ?_
    have h2 : (∑ u, ind (u ∈ zeroDigest :: hOuts ℓ)) / Fintype.card Digest ≤
        (N : ℝ≥0∞) / 2 ^ 256 := by
      rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
      refine ENNReal.div_le_div_right ((sum_ind_mem_le _).trans ?_) _
      have := length_hOuts_le ℓ
      exact_mod_cast (show (zeroDigest :: hOuts ℓ).length ≤ N by simp; omega)
    rw [add_comm]
    exact add_le_add le_rfl h2
  · have hstep : ∀ u, collidePot (ℓ ++ [.inr (s, u)]) ≤ collidePot ℓ := fun u ↦ by
      simp only [collidePot, HashCollides, lookH_append_inr]
      exact le_rfl
    exact (avg_le_of_le hstep).trans le_self_add

/-- **A run of at most `N` queries ends colliding** with probability at most `N · N/2^256`. -/
theorem prob_hashCollides_le {α : Type} (X : OracleComp KeccakCalls α) (n N : ℕ)
    (hX : IsTotalQueryBound X n) (hn : n ≤ N) :
    Pr{let w ← (simulateQ loggedRO X).run []}[HashCollides w.2] ≤
      (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 256) := by
  have h := prEvent_run_loggedRO_le_of_freshStepBelow N (collidePot_logStepBelow N) X n hX []
    (by simpa using hn) (fun _ ℓ ↦ HashCollides ℓ) (fun z _ hz ↦ by rw [collidePot, ind_of hz])
  have h0 : collidePot [] = 0 := ind_of_not (by simp [HashCollides, lookH, lookL])
  rw [h0, zero_add] at h
  exact h.trans (mul_le_mul_left (by exact_mod_cast hn) _)

/-! ## The two games -/

/-- **A collision win makes the log collide.** -/
theorem hashCollides_of_collision {ℓ : Log} {G : SaltedGuest} {salt : Salt}
    {records : List CollisionRecord} (h : WinsCollisionWith (lookH ℓ) (lookF ℓ) G salt records) :
    HashCollides ℓ := by
  obtain ⟨_, _, _, _, hw⟩ := h
  rcases hw with ⟨x, -, y, -, hne, d, hx, hy⟩ | ⟨x, -, hx⟩
  · exact Or.inl ⟨x, y, d, hne, hx, hy⟩
  · exact Or.inr ⟨x, hx⟩

theorem take_statementPreimageFrom (seed a b : Digest) (s : NodeStatement) :
    (statementPreimageFrom seed a b s).take 32 = digestBytes seed := by
  simp only [statementPreimageFrom, List.append_assoc]
  rw [List.take_append_of_le_length (by rw [digestBytes_length]), List.take_of_length_le
    (by rw [digestBytes_length])]

theorem take_statementPreimageWith {H : Bytes → Option Digest} {seed : Digest} {s : NodeStatement}
    {x : Bytes} (h : statementPreimageWith H seed s = some x) : x.take 32 = digestBytes seed := by
  simp only [statementPreimageWith, keyedHashWith, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨a, -, b, -, rfl⟩ := h
  exact take_statementPreimageFrom seed a b s

/-- **A seed-link win makes the log collide**: the two preimages start with different seeds. -/
theorem hashCollides_of_seedLink {ℓ : Log} {G : SaltedGuest} {salt : Salt}
    {records : List SeedLinkRecord} (h : WinsSeedLinkWith (lookH ℓ) G salt records) :
    HashCollides ℓ := by
  obtain ⟨seed, -, r, -, -, -, hne, d, h1, h2⟩ := h
  simp only [statementDigestWith, Option.bind_eq_some_iff] at h1 h2
  obtain ⟨x, hx, hxd⟩ := h1
  obtain ⟨y, hy, hyd⟩ := h2
  refine Or.inl ⟨x, y, d, fun hxy ↦ hne ?_, hxd, hyd⟩
  have e := take_statementPreimageWith hx
  rw [hxy, take_statementPreimageWith hy] at e
  exact digestBytes_injective e

end
end Recursion.Salted

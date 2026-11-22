/-
  Recursion.Bounded.Converse

  A game won with the answers of a function of the Keccak state is won with the answers its check
  recorded against that function.
-/

import Recursion.Bounded.CheckLog

/-!
# The games won at the check's log

`Game.Won G f salt records` reads Keccak-256 and Keccak-f[1600] as the sponge over `f` and `f`; the
experiments of the ideal model read the answers the game's check was given (`withLog`). The two
agree: each game reads its answers only where its check calls them, so a game won with `f`'s
answers is won with the answers of the check's log against `f` (`won_log`).

For each game the check, answered in `Option` by answers `H` and `F` that answer all its calls,
defines what the game reads under `H` and `F`: the strings a collision record names, with their
digests. Answers of a log of `f`'s answers are among `f`'s (`extends_log`), so what the game reads
under them is what it reads under `f`'s, and the game is won with them.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Rpm
open Recursion Recursion.Salted Recursion.Rpm
open OracleComp OracleSpec

variable {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}

/-! ## Runs in `Option` -/

theorem simulateQ_answers_callH (x : Bytes) :
    simulateQ (answersImpl H F) (callKeccak256 x) = H x :=
  simulateQ_queryH _ x

theorem simulateQ_answers_callF (s : KeccakState) :
    simulateQ (answersImpl H F) (callKeccakF1600 s) = F s :=
  simulateQ_queryF _ s

theorem mapM_some_of_forall {β γ : Type} {g : β → Option γ} :
    ∀ {l : List β}, (∀ x ∈ l, ∃ y, g x = some y) → ∃ ys, l.mapM g = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := mapM_some_of_forall (l := l) fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem forall_of_mapM_some {β γ : Type} {g : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM g = some ys → ∀ x ∈ l, ∃ y, g x = some y
  | [], _, _, x, hx => by simp at hx
  | x :: l, ys, h, z, hz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', -⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, hy⟩
    · exact forall_of_mapM_some hys' z hz

theorem exists_of_mem_mapM {β γ : Type} {g : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM g = some ys → ∀ y ∈ ys, ∃ x ∈ l, g x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hy
  | x :: l, ys, h, z, hz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hy⟩
    · obtain ⟨x', h1, h2⟩ := exists_of_mem_mapM hys' z hz
      exact ⟨x', List.mem_cons_of_mem _ h1, h2⟩

/-- A run of `l.mapM g` that ends answers every `g x`. -/
theorem simulateQ_mapM_some {impl : QueryImpl KeccakCalls Option} {β γ : Type}
    (g : β → OracleComp KeccakCalls γ) :
    ∀ {l : List β} {ys : List γ}, simulateQ impl (l.mapM g) = some ys →
      ∀ x ∈ l, ∃ y, simulateQ impl (g x) = some y
  | [], _, _, x, hx => by simp at hx
  | x :: l, ys, h, z, hz => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys', hys', -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, hy⟩
    · exact simulateQ_mapM_some g hys' z hz

/-! ## The membership challenge -/

theorem simulateQ_membershipChallengeCall (seed root : Digest) :
    simulateQ (answersImpl H F) (membershipChallengeCall seed root) =
      membershipChallengeWith F seed root := by
  simp only [membershipChallengeCall, membershipChallengeWith, simulateQ_bind,
    simulateQ_answers_callF, simulateQ_squeeze, simulateQ_pure]
  rfl

/-! ## Collisions -/

/-- **A collision record's check defines its strings**: where it ends under `H` and `F`, the record
names strings under `H` and `F`, each answered by `H`. -/
theorem stringsWith_of_check {seed : Digest} {ds : List Digest} :
    ∀ (r : CollisionRecord), simulateQ (answersImpl H F) (r.check seed) = some ds →
      ∃ xs, r.stringsWith H F seed = some xs ∧ ∀ x ∈ xs, ∃ d, H x = some d
  | .payloads inputs, h => by
    refine ⟨inputs.map (keyedInput seed), rfl, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hd⟩ := simulateQ_mapM_some (keyedHashCall seed) h y hy
    exact ⟨d, by rwa [keyedHashCall, simulateQ_answers_callH] at hd⟩
  | .statement s, h => by
    simp only [CollisionRecord.check, keyedHashCall, simulateQ_bind, simulateQ_answers_callH,
      simulateQ_pure] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨[statementPreimageFrom seed x y s,
      keyedInput seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss),
      keyedInput seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)], ?_,
      fun z hz ↦ ?_⟩
    · simp [CollisionRecord.stringsWith, statementPreimageWith, keyedHashWith, hx, hy]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨d, hd⟩
      · exact ⟨x, hx⟩
      · exact ⟨y, hy⟩
  | .daClaim claim, h => by
    simp only [CollisionRecord.check, keyedHashCall, simulateQ_bind, simulateQ_answers_callH,
      simulateQ_pure] at h
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨_, rfl, fun z hz ↦ ?_⟩
    rw [List.mem_singleton] at hz
    exact ⟨d, hz ▸ hd⟩
  | .derivedDaClaim root, h => by
    simp only [CollisionRecord.check, keyedHashCall, simulateQ_bind, simulateQ_answers_callH,
      simulateQ_membershipChallengeCall, simulateQ_pure] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨[keyedInput seed (daClaimPreimage ⟨root, z⟩)],
      by simp [CollisionRecord.stringsWith, hz], fun x hx ↦ ?_⟩
    rw [List.mem_singleton] at hx
    exact ⟨d, hx ▸ hd⟩

/-- **The collision game is won with answers below `f`'s that answer its check.** -/
theorem winsCollisionWith_of_check {f : Permutation} {G : SaltedGuest} {salt : Salt}
    {r : Records} (hH : Extends H (spongeAnswers f)) (hF : Extends F (stateAnswers f))
    {u : Unit} (hrun : simulateQ (answersImpl H F) (collisionCheck G salt r) = some u)
    (hw : WinsCollisionWith (spongeAnswers f) (stateAnswers f) G salt r.collisions) :
    WinsCollisionWith H F G salt r.collisions := by
  obtain ⟨seed, hseed, named, hnamed, hwin⟩ := hw
  simp only [collisionCheck, simulateQ_bind, simulateQ_answers_callH, simulateQ_pure] at hrun
  obtain ⟨seed', hseed', hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ds, hds, -⟩ := Option.bind_eq_some_iff.mp hrun
  have hs : seed' = seed := Option.some_injective _ ((hH _ _ hseed').symm.trans hseed)
  subst hs
  have hrec := simulateQ_mapM_some (CollisionRecord.check seed') hds
  obtain ⟨named', hnamed'⟩ := mapM_some_of_forall (g := (·.stringsWith H F seed'))
    (l := r.collisions) fun rec hrec' ↦ by
      obtain ⟨ds', hds'⟩ := hrec rec hrec'
      obtain ⟨xs, hxs, -⟩ := stringsWith_of_check rec hds'
      exact ⟨xs, hxs⟩
  have hn : named' = named := Option.some_injective _
    ((mapM_stringsWith_ext hH hF seed' r.collisions hnamed').symm.trans hnamed)
  subst hn
  -- Every string is answered by `H` as by `f`.
  have hans : ∀ x ∈ (digestBytes salt ++ ivInput G.program) :: named'.flatten,
      H x = spongeAnswers f x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hseed'.trans (hH _ _ hseed').symm
    · obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
      obtain ⟨rec, hrec', hrxs⟩ := exists_of_mem_mapM hnamed' xs hxs
      obtain ⟨ds', hds'⟩ := hrec rec hrec'
      obtain ⟨xs', hxs', hall⟩ := stringsWith_of_check rec hds'
      rw [hrxs] at hxs'
      cases hxs'
      obtain ⟨d, hd⟩ := hall x hx
      exact hd.trans (hH _ _ hd).symm
  refine ⟨seed', hseed', named', hnamed', ?_⟩
  dsimp only at hwin ⊢
  rcases hwin with ⟨x, hx, y, hy, hxy, d, hxd, hyd⟩ | ⟨x, hx, hxz⟩
  · exact Or.inl ⟨x, hx, y, hy, hxy, d, (hans x hx).trans hxd, (hans y hy).trans hyd⟩
  · exact Or.inr ⟨x, hx, (hans x hx).trans hxz⟩

end Recursion.Bounded

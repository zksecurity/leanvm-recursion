/-
  Recursion.Bounded.Converse

  A game won with the answers of a function of the Keccak state is won with the answers its check
  recorded against that function.
-/

import Recursion.Bounded.CheckLog

/-!
# The games won at the check's log

`LocalGame.WonFor G f salt records` reads Keccak-256 and Keccak-f[1600] as the sponge over `f` and
`f`;
the experiments of the ideal model read the answers the game's check was given (`withLog`). The two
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
open Recursion Recursion.Salted Recursion.Rpm LeanVM.Guest.Batch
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

theorem length_of_mapM_some {β γ : Type} {g : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM g = some ys → ys.length = l.length
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, ys', hys', rfl⟩ := h
    simp [length_of_mapM_some hys']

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
  | .statement s n, h => by
    simp only [CollisionRecord.check, keyedHashCall, simulateQ_bind, simulateQ_answers_callH,
      simulateQ_pure] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨[statementPreimageFrom seed x y s n,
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

/-! ## Membership -/

theorem simulateQ_merkleRootM {r : Type → Type} [Monad r] [LawfulMonad r]
    (impl : QueryImpl KeccakCalls r) (h : List UInt8 → OracleComp KeccakCalls Common.DigestBytes) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes),
      simulateQ impl (LeanDa.merkleRootMWithHash h d f) =
        LeanDa.merkleRootMWithHash (fun x ↦ simulateQ impl (h x)) d (fun i ↦ simulateQ impl (f i))
  | 0, f => rfl
  | d + 1, f => by
    simp only [LeanDa.merkleRootMWithHash]
    rw [simulateQ_merkleRootM impl h d]
    congr 1
    funext i
    simp only [LeanDa.upMWithHash, simulateQ_bind]

theorem simulateQ_commitCellsM {r : Type → Type} [Monad r] [LawfulMonad r]
    (impl : QueryImpl KeccakCalls r) (h : List UInt8 → OracleComp KeccakCalls Common.DigestBytes)
    {rows : ℕ} (c : Fin (rows * 128) → LeanDa.Cell) :
    simulateQ impl (LeanDa.commitCellsMWithHash h c) =
      LeanDa.commitCellsMWithHash (fun x ↦ simulateQ impl (h x)) c := by
  simp only [LeanDa.commitCellsMWithHash, LeanDa.blobRootMWithHash, LeanDa.cellLeavesMWithHash,
    simulateQ_merkleRootM]
  rfl

/-- **The membership game is won with answers below `f`'s that answer its check.** -/
theorem winsMembershipWith_of_check {f : Permutation} {G : SaltedGuest} {salt : Salt}
    {r : Records} (hH : Extends H (spongeAnswers f)) (hF : Extends F (stateAnswers f))
    {u : Unit} (hrun : simulateQ (answersImpl H F) (matrixCheck G salt r) = some u)
    (hw : WinsMembershipWith (spongeAnswers f) (stateAnswers f) G salt r.matrices) :
    WinsMembershipWith H F G salt r.matrices := by
  obtain ⟨seed, hseed, rec, hrec, z, hz, hopen, hnc⟩ := hw
  simp only [matrixCheck, simulateQ_bind, simulateQ_answers_callH, simulateQ_pure] at hrun
  obtain ⟨seed', hseed', hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ds, hds, -⟩ := Option.bind_eq_some_iff.mp hrun
  have hs : seed' = seed := Option.some_injective _ ((hH _ _ hseed').symm.trans hseed)
  subst hs
  obtain ⟨v, hv⟩ := simulateQ_mapM_some (MatrixRecord.check seed') hds rec hrec
  simp only [MatrixRecord.check, simulateQ_bind, simulateQ_membershipChallengeCall,
    simulateQ_commitCellsM, simulateQ_map, keyedHashCall, simulateQ_answers_callH,
    simulateQ_pure] at hv
  obtain ⟨z', hz', hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨root', hroot', -⟩ := Option.bind_eq_some_iff.mp hv
  have hzz : z' = z := Option.some_injective _
    ((membershipChallengeWith_ext hF hz').symm.trans hz)
  subst hzz
  obtain ⟨h1, h2, h3, hc, h5⟩ := hopen
  have hroot : LeanDa.commitCellsMWithHash (m := Option)
      (fun x ↦ Digest.toBytes <$> keyedHashWith H seed' x) (LeanDa.cellsOfRows rec.matrix.rows) =
        some root' := hroot'
  have hr : root' = rec.root.toBytes := by
    refine Option.some_injective _ ((commitCellsM_ext (fun x y hy ↦ ?_) _ hroot).symm.trans hc)
    simp only [keyedHashWith, Option.map_eq_map, Option.map_eq_some_iff] at hy ⊢
    obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨d, hH _ _ hd, rfl⟩
  subst hr
  exact ⟨seed', hseed', rec, hrec, z', hz', ⟨h1, h2, h3, hroot, h5⟩, hnc⟩

/-! ## Batching -/

theorem simulateQ_absorbAllCall (sp : Sponge) (xs : List E) :
    simulateQ (answersImpl H F) (absorbAllCall sp xs) = obsAllWith F sp xs :=
  simulateQ_obsAllC H F sp xs

theorem simulateQ_statementDigestCall (seed : Digest) (s : NodeStatement) (n : ℕ) :
    simulateQ (answersImpl H F) (statementDigestCall seed s n) =
      statementDigestWith H seed s n := by
  simp only [statementDigestCall, keyedHashCall, simulateQ_bind, simulateQ_answers_callH,
    statementDigestWith, statementPreimageWith, keyedHashWith]
  rcases H (keyedInput seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss)) with _ | x <;>
    rcases H (keyedInput seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs))
      with _ | y <;> rfl

theorem obsAllWith_append (sp : Sponge) (xs ys : List E) :
    obsAllWith F sp (xs ++ ys) = (obsAllWith F sp xs).bind fun sp' ↦ obsAllWith F sp' ys := by
  simp only [obsAllWith, List.foldlM_append]
  rfl

/-- **A child's claims under `seed` with the answers**, the child with its node count: its
statement's digest with the count, its proof's claim and its statement's deferred claim. -/
def childClaimWith (seed : Digest) (child : Child × ℕ) : Option ChildClaims := do
  let digest ← statementDigestWith H seed child.1.statement child.2
  pure ⟨digest, child.1.freshClaim, child.1.statement.deferredClaim⟩

theorem childClaimsWith_eq (seed : Digest) (children : List Child) (counts : List ℕ) :
    childClaimsWith H seed children counts =
      (children.zip counts).mapM (childClaimWith (H := H) seed) := rfl

/-- **The children's absorption, run**: where it ends under `H` and `F`, the children's claims,
each child with its node count, are defined under `H` and their cells absorbed under `F`. -/
theorem foldl_children_some {seed : Digest}
    {step : Sponge → Child × ℕ → OracleComp KeccakCalls Sponge}
    (hstep : ∀ sp c, simulateQ (answersImpl H F) (step sp c) =
      (statementDigestWith H seed c.1.statement c.2).bind fun d ↦
        obsAllWith F sp (Guest.Batch.childCells ⟨d, c.1.freshClaim, c.1.statement.deferredClaim⟩)) :
    ∀ (children : List (Child × ℕ)) (sp sp' : Sponge),
      simulateQ (answersImpl H F) (children.foldlM step sp) = some sp' →
        ∃ cs, children.mapM (childClaimWith (H := H) seed) = some cs ∧
          obsAllWith F sp (cs.flatMap Guest.Batch.childCells) = some sp'
  | [], sp, sp', h => by
    simp only [List.foldlM_nil, simulateQ_pure] at h
    exact ⟨[], rfl, by simpa [obsAllWith] using h⟩
  | c :: children, sp, sp', h => by
    simp only [List.foldlM_cons, simulateQ_bind, hstep] at h
    obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨cs, hcs, hobs⟩ := foldl_children_some hstep children sp1 sp' h
    refine ⟨⟨d, c.1.freshClaim, c.1.statement.deferredClaim⟩ :: cs, ?_, ?_⟩
    · rw [List.mapM_cons, hcs]
      simp [childClaimWith, hd]
    · rw [List.flatMap_cons, obsAllWith_append, h1]
      exact hobs

theorem squeeze_some_pending {sp sp' : Sponge} {c : E}
    (h : Compile.squeeze (m := Option) F sp = some (c, sp')) : sp' = ⟨sp'.state, []⟩ := by
  simp only [Compile.squeeze, Compile.duplex, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨_, ⟨s, -, rfl⟩, h⟩ := h
  cases h
  rfl

/-- **The rounds, run**: where they end under `F`, the rounds with the answers are defined. -/
theorem roundsWith_of_call :
    ∀ (rounds : List (E × E)) (state : KeccakState) (claim : E) {chs : List E},
      simulateQ (answersImpl H F) (roundsCall state rounds) = some chs →
        ∃ res, roundsWith F rounds claim ⟨state, []⟩ = some res
  | [], _, _, _, _ => ⟨_, rfl⟩
  | round :: rounds, state, claim, chs, h => by
    simp only [roundsCall, simulateQ_bind, simulateQ_absorb] at h
    obtain ⟨sp1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sp2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_squeeze] at h
    obtain ⟨⟨ch, sp3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [simulateQ_pure] at h
    obtain ⟨chs', h4, -⟩ := Option.bind_eq_some_iff.mp h
    have h1' : Compile.absorb (m := Option) F ⟨state, []⟩ round.1 dsObserve = some sp1 := h1
    have h2' : Compile.absorb (m := Option) F sp1 round.2 dsObserve = some sp2 := h2
    have h3' : Compile.squeeze (m := Option) F sp2 = some (ch, sp3) := h3
    have hstep : roundStepWith F (claim, ⟨state, []⟩) round =
        some (sumcheckRoundPolynomial claim round ch, sp3) := by
      simp only [roundStepWith, obsAllWith, List.foldlM_cons, List.foldlM_nil, bind, h1',
        Option.bind_some, h2', pure, h3']
    have hp := squeeze_some_pending h3'
    obtain ⟨res, hres⟩ := roundsWith_of_call rounds sp3.state
      (sumcheckRoundPolynomial claim round ch) h4
    rw [← hp] at hres
    refine ⟨((challengeOf sp3.state :: res.1.1, res.1.2), res.2), ?_⟩
    simp only [roundsWith, hstep, bind, Option.bind_some, hres]
    rfl

theorem roundStateWith_succ (round : E × E) (rest : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ j, roundStateWith F (round :: rest) claim sp (j + 1) =
      (roundStepWith F (claim, sp) round).bind fun st ↦ roundStateWith F rest st.1 st.2 j
  | 0 => by
    simp only [roundStateWith, Option.bind_some, List.getD_cons_zero]
    cases roundStepWith F (claim, sp) round <;> rfl
  | j + 1 => by
    rw [roundStateWith, roundStateWith_succ round rest claim sp j, Option.bind_assoc]
    simp only [roundStateWith, List.getD_cons_succ]

/-- **Every round's state is defined** where the rounds are. -/
theorem roundStateWith_some :
    ∀ (rounds : List (E × E)) (claim : E) (sp : Sponge) {res : (List E × E) × Sponge},
      roundsWith F rounds claim sp = some res →
        ∀ j ≤ rounds.length, ∃ st, roundStateWith F rounds claim sp j = some st
  | _, claim, sp, _, _, 0, _ => ⟨(claim, sp), rfl⟩
  | [], _, _, _, _, j + 1, hj => by simp at hj
  | round :: rest, claim, sp, res, h, j + 1, hj => by
    simp only [roundsWith, bind, Option.bind_eq_some_iff] at h
    obtain ⟨st, hst, res', hres', -⟩ := h
    obtain ⟨st', hst'⟩ := roundStateWith_some rest st.1 st.2 hres' j
      (by simp only [List.length_cons] at hj; omega)
    exact ⟨st', by rw [roundStateWith_succ, hst]; exact hst'⟩

/-- **The batching game is won with answers below `f`'s that answer its check.** -/
theorem winsBatchingWith_of_check {f : Permutation} {G : SaltedGuest} {salt : Salt}
    {r : Records} (hH : Extends H (spongeAnswers f)) (hF : Extends F (stateAnswers f))
    {u : Unit} (hrun : simulateQ (answersImpl H F) (batchingCheck G salt r) = some u)
    (hw : WinsBatchingWith (spongeAnswers f) (stateAnswers f) G salt r.batchings) :
    WinsBatchingWith H F G salt r.batchings := by
  obtain ⟨seed, hseed, rec, hrec, cs, hcs, hlen, hshape, hhints, state, hstate, hbad⟩ := hw
  simp only [batchingCheck, simulateQ_bind, simulateQ_answers_callH, simulateQ_pure] at hrun
  obtain ⟨seed', hseed', hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ds, hds, -⟩ := Option.bind_eq_some_iff.mp hrun
  have hs : seed' = seed := Option.some_injective _ ((hH _ _ hseed').symm.trans hseed)
  subst hs
  obtain ⟨v, hv⟩ := simulateQ_mapM_some (BatchingRecord.check seed') hds rec hrec
  simp only [BatchingRecord.check, simulateQ_bind, simulateQ_answers_callF,
    simulateQ_absorbAllCall] at hv
  obtain ⟨state', hstate', hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨sp1, hsp1, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨sp2, hsp2, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [simulateQ_squeeze] at hv
  obtain ⟨⟨lam, sp3⟩, hsq, hv⟩ := Option.bind_eq_some_iff.mp hv
  simp only [simulateQ_pure] at hv
  obtain ⟨chs, hchs, -⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨cs', hcs'', hobs⟩ := foldl_children_some (fun sp c ↦ by
    simp only [simulateQ_bind, simulateQ_statementDigestCall, simulateQ_absorbAllCall]
    rfl) (rec.children.zip rec.childCounts) sp1 sp2 hsp2
  have hcs' : childClaimsWith H seed' rec.children rec.childCounts = some cs' := by
    rw [childClaimsWith_eq]
    exact hcs''
  have hcc : cs' = cs := Option.some_injective _
    ((childClaimsWith_ext hH seed' rec.children rec.childCounts hcs').symm.trans hcs)
  subst hcc
  have hst : state' = state := Option.some_injective _ ((hF _ _ hstate').symm.trans hstate)
  subst hst
  have hn : (rec.children.zip rec.childCounts).length = cs'.length :=
    (length_of_mapM_some hcs'').symm
  have hlam : lambdasFromWith F state' cs' =
      some (lambdaPowers lam cs'.length, sp3) := by
    simp only [lambdasFromWith, cellsBeforeChallenge, obsAllWith_append]
    rw [show obsAllWith F ⟨state', []⟩ (Guest.Batch.childCountCells cs'.length) = some sp1 by
      rw [← hn]; exact hsp1]
    simp only [Option.bind_some, bind]
    rw [hobs]
    simp only [Option.bind_some]
    rw [show Compile.squeeze (m := Option) F sp2 = some (lam, sp3) from hsq]
    rfl
  obtain ⟨lambdas, sp, hl, hb⟩ := hbad
  have hl' := lambdasFromWith_ext hF hlam
  rw [hl] at hl'
  cases hl'
  refine ⟨seed', hseed', rec, hrec, cs', hcs', hlen, hshape, hhints, state', hstate', _, _, hlam,
    ?_⟩
  rcases hb with hb | ⟨j, hj, st, res, hst, hres, hx, hy⟩
  · exact Or.inl hb
  · refine Or.inr ⟨j, hj, ?_⟩
    have hp := squeeze_some_pending hsq
    obtain ⟨res', hres'⟩ := roundsWith_of_call rec.hints.sumcheckMessages sp3.state
      (batchedClaim cs' (lambdaPowers lam cs'.length)) hchs
    rw [← hp] at hres'
    obtain ⟨st', hst'⟩ := roundStateWith_some _ _ _ hres' j hj.le
    have e1 := roundStateWith_ext hF _ _ _ j hst'
    have e2 := roundsWith_ext hF _ hres'
    have h1 : st' = st := Option.some_injective _ (e1.symm.trans hst)
    have h2 : res' = res := Option.some_injective _ (e2.symm.trans hres)
    subst h1 h2
    exact ⟨_, _, hst', hres', hx, hy⟩

/-! ## Queries of runs under `f`'s answers -/

theorem queriesUnder_bind_full (f : Permutation) {α β : Type} (k : α → OracleComp KeccakCalls β) :
    ∀ X : OracleComp KeccakCalls α,
      queriesUnder (fullImpl f) (X >>= k) =
        queriesUnder (fullImpl f) X ++ queriesUnder (fullImpl f) (k (simulateQ (detImpl f) X))
  | PFunctor.FreeM.pure a => rfl
  | PFunctor.FreeM.liftBind t k' => by
    show queriesUnder (fullImpl f) (PFunctor.FreeM.liftBind t fun u ↦ k' u >>= k) = _
    simp only [queriesUnder, fullImpl_apply, List.cons_append]
    rw [queriesUnder_bind_full f k (k' (detImpl f t))]
    rfl

theorem queriesUnder_mapM_full (f : Permutation) {β γ : Type} (g : β → OracleComp KeccakCalls γ) :
    ∀ {l : List β}, ∀ x ∈ l, queriesUnder (fullImpl f) (g x) ⊆ queriesUnder (fullImpl f) (l.mapM g)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.mapM_cons, queriesUnder_bind_full]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.subset_append_left _ _
    · intro t ht
      refine List.subset_append_right _ _ ?_
      rw [queriesUnder_bind_full]
      exact List.subset_append_left _ _ (queriesUnder_mapM_full f g x hx ht)

/-- **The queries of a computation with its calls answered by computations**: the queries each
answering computation makes, at the calls the computation makes under the composite answers. -/
theorem queriesUnder_simulateQ (f : Permutation)
    (impl₀ : QueryImpl KeccakCalls (OracleComp KeccakCalls)) {α : Type} :
    ∀ (X : OracleComp KeccakCalls α),
      ∀ t ∈ queriesUnder (fun t ↦ simulateQ (fullImpl f) (impl₀ t)) X,
        queriesUnder (fullImpl f) (impl₀ t) ⊆ queriesUnder (fullImpl f) (simulateQ impl₀ X)
  | PFunctor.FreeM.pure a, t, ht => (List.not_mem_nil ht).elim
  | PFunctor.FreeM.liftBind t k, t', ht => by
    have hX : simulateQ impl₀ (PFunctor.FreeM.liftBind t k) =
        impl₀ t >>= fun u ↦ simulateQ impl₀ (k u) := by
      show simulateQ impl₀ (liftM (KeccakCalls.query t) >>= k) = _
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query]
      congr 1
      exact id_map _
    rw [hX, queriesUnder_bind_full]
    simp only [queriesUnder, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact List.subset_append_left _ _
    · split at ht
      · rename_i u hu
        rw [simulateQ_fullImpl] at hu
        cases hu
        intro y hy
        exact List.subset_append_right _ _ (queriesUnder_simulateQ f impl₀ _ t' ht hy)
      · exact (List.not_mem_nil ht).elim

/-- **Fewer answers stop a run no later**: its queries are a prefix of its queries under more
answers. -/
theorem queriesUnder_prefix {impl impl' : QueryImpl KeccakCalls Option}
    (h : ∀ t u, impl t = some u → impl' t = some u) {α : Type} :
    ∀ X : OracleComp KeccakCalls α, queriesUnder impl X <+: queriesUnder impl' X
  | PFunctor.FreeM.pure _ => List.prefix_refl _
  | PFunctor.FreeM.liftBind t k => by
    simp only [queriesUnder]
    cases hu : impl t with
    | none => exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
    | some u =>
      rw [h t u hu]
      exact List.cons_prefix_cons.mpr ⟨rfl, queriesUnder_prefix h (k u)⟩

/-! ## The proof game -/

section Proof

variable (V : SeededVerifier)

/-- **The inputs the verifier `V` evaluates** under the answers. -/
def runInputsOf (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (π : Proof) : List (Bytes ⊕ KeccakState) :=
  queriesUnder (answersImpl hash perm) (verifierComp V.seed V.program π)

/-- **The answers agree where `V`'s events read them** (`AgreeOnRuns`, for any seeded verifier). -/
def AgreeOn (hash hash' : Bytes → Option Digest) (perm perm' : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  (∀ x ∈ ivInput V.prog :: L, hash' x = hash x) ∧
    (∀ t ∈ runInputsOf V hash perm π, answersImpl hash' perm' t = answersImpl hash perm t) ∧
    ∀ t ∈ runInputsOf V (listedTable V.prog hash L) perm π,
      answersImpl (listedTable V.prog hash L) perm' t = answersImpl (listedTable V.prog hash L) perm t

variable {V}

theorem xverifyM_congrOf (Hx : Bytes → Option Digest) {hash hash' : Bytes → Option Digest}
    {perm perm' : KeccakState → Option KeccakState} {π : Proof}
    (h : ∀ t ∈ runInputsOf V hash perm π, answersImpl hash' perm' t = answersImpl hash perm t) :
    xverifyM (m := Option) Hx hash' perm' V.seed V.program π =
      xverifyM (m := Option) Hx hash perm V.seed V.program π := by
  rw [xverifyM_eq_simulateQ, xverifyM_eq_simulateQ]
  refine simulateQ_congr _ fun t ht ↦ h t ?_
  rw [runInputsOf, verifierComp, verify_eq_map Hx, queriesUnder_map]
  exact ht

theorem accepted_congrOf {hash hash' : Bytes → Option Digest}
    {perm perm' : KeccakState → Option KeccakState} {π : Proof}
    (h : ∀ t ∈ runInputsOf V hash perm π, answersImpl hash' perm' t = answersImpl hash perm t) :
    Accepted V hash' perm' π ↔ Accepted V hash perm π := by
  simp only [Accepted, verify_eq_map (fun _ ↦ none), xverifyM_congrOf _ h]

variable {hash hash' : Bytes → Option Digest} {perm perm' : KeccakState → Option KeccakState}
  {L : List Bytes} {π : Proof}

theorem listedHistory_congrOf (h : AgreeOn V hash hash' perm perm' L π) :
    listedHistory V hash' perm' L π = listedHistory V hash perm L π := by
  simp only [listedHistory, listedTable_congr h.1, extractedHistory_eq, xverifyM_congrOf _ h.2.2]

theorem listedRoots_congrOf (h : AgreeOn V hash hash' perm perm' L π) :
    listedRoots V hash' perm' L π = listedRoots V hash perm L π := by
  have key : ∀ perm₀ : KeccakState → Option KeccakState,
      listedRoots V hash perm₀ L π = rootsOf (xverifyM (m := Option)
        (fun _ ↦ none) (listedTable V.prog hash L) perm₀ V.seed V.program π) := by
    intro perm₀
    unfold listedRoots xverifyM
    rcases V.seed.run (listedTable V.prog hash L) perm₀ with _ | seed
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rw [runWithHash_eq_map (fun _ ↦ none) _ _ _ _ []]
      rcases xrunM (m := Option) (fun _ ↦ none) (listedTable V.prog hash L) perm₀ V.program
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with _ | _ | ⟨_, _, _⟩ <;> rfl
  have hL : listedRoots V hash' perm' L π = listedRoots V hash perm' L π := by
    simp only [listedRoots, listedTable_congr h.1]
  rw [hL, key, key, xverifyM_congrOf _ h.2.2]

theorem accepted_listed_congrOf (h : AgreeOn V hash hash' perm perm' L π) :
    Accepted V (listedTable V.prog hash' L) perm' π ↔
      Accepted V (listedTable V.prog hash L) perm π := by
  rw [listedTable_congr h.1]
  exact accepted_congrOf h.2.2

theorem badGroup_congrOf (h : AgreeOn V hash hash' perm perm' L π) :
    BadGroup V hash' perm' L π ↔ BadGroup V hash perm L π := by
  simp only [BadGroup, accepted_congrOf h.2.1, listedHistory_congrOf h]

theorem queryPassComplete_congrOf (h : AgreeOn V hash hash' perm perm' L π) :
    QueryPassComplete V hash' perm' L π ↔ QueryPassComplete V hash perm L π := by
  simp only [QueryPassComplete, QueryPassAt, WordComplete, accepted_congrOf h.2.1,
    listedHistory_congrOf h, listedRoots_congrOf h, listedTable_congr h.1]

end Proof

/-- The keyed answers as calls. -/
def keyedImpl (guest : LeanIsaProgram) (seed : Digest) :
    QueryImpl KeccakCalls (OracleComp KeccakCalls)
  | .inl x => keyedAnswerCall guest seed x
  | .inr s => callKeccakF1600 s

theorem verify_keyed (guest : LeanIsaProgram) (seed : Digest) (σ : Seed)
    (P : VerifierProgram Bool) (π : Proof) :
    Rom.verify (keyedAnswerCall guest seed) callKeccakF1600 σ P π =
      simulateQ (keyedImpl guest seed) (verifierComp σ P π) := by
  rw [simulateQ_verify]
  rfl

theorem simulateQ_keyedAnswerCall (G : SaltedGuest) (seed : Digest) (x : Bytes) :
    simulateQ (answersImpl H F) (keyedAnswerCall G.program seed x) =
      keyedAnswersWith H G seed x := by
  unfold keyedAnswerCall keyedAnswersWith
  split
  · rfl
  · simp only [keyedHashCall, simulateQ_answers_callH, keyedHashWith]

/-- **The proof game is won with answers that agree with `f`'s on its check's calls.** -/
theorem winsProofWith_of_agree {f : Permutation} {G : SaltedGuest} {salt : Salt} {r : Records}
    (hagree : ∀ t ∈ queriesUnder (fullImpl f) (proofCheck G salt r),
      answersImpl H F t = fullImpl f t)
    (hw : WinsProofWith (spongeAnswers f) (stateAnswers f) G salt r.proofs) :
    WinsProofWith H F G salt r.proofs := by
  obtain ⟨seed, hseed, hlisted, hncoll, p, hp, digest, hdig, hacc, hbad⟩ := hw
  have hseed' : seed = Id.run (keccak256With (fun s ↦ pure (f s))
      (digestBytes salt ++ ivInput G.program)) := (Option.some_injective _ hseed).symm
  -- The check's calls.
  have hq : queriesUnder (fullImpl f) (proofCheck G salt r) =
      .inl (digestBytes salt ++ ivInput G.program) ::
        queriesUnder (fullImpl f) (ProofRecords.check G.program seed r.proofs >>= fun _ ↦ pure ()) := by
    rw [proofCheck, callKeccak256, queriesUnder_bind_full, hseed']
    rfl
  have hin : ∀ t ∈ queriesUnder (fullImpl f) (ProofRecords.check G.program seed r.proofs),
      answersImpl H F t = fullImpl f t := fun t ht ↦ hagree t (by
    rw [hq, queriesUnder_bind_full]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ ht))
  have hlist : ∀ t ∈ queriesUnder (fullImpl f)
      ((ivInput G.program :: r.proofs.list).mapM (keyedAnswerCall G.program seed)),
      answersImpl H F t = fullImpl f t := fun t ht ↦ hin t (by
    unfold ProofRecords.check
    rw [queriesUnder_bind_full]
    exact List.mem_append_left _ ht)
  have hver : ∀ p ∈ r.proofs.proofs, ∀ t ∈ queriesUnder (fullImpl f) (do
        let digest ← statementDigestCall seed p.1 p.2.1
        let input : SecondDigest.PublicInput₂ :=
          ⟨PublicInput.ofDigest digest, PublicInput.ofDigest seed⟩
        Rom.verify (keyedAnswerCall G.program seed) callKeccakF1600
          (SecondDigest.seedOf₂ G.program input) (SecondDigest.programOf₂ G.program input) p.2.2),
      answersImpl H F t = fullImpl f t := fun p hp t ht ↦ hin t (by
    unfold ProofRecords.check
    rw [queriesUnder_bind_full, queriesUnder_bind_full]
    exact List.mem_append_right _ (List.mem_append_left _ (queriesUnder_mapM_full f _ p hp ht)))
  -- The keyed answers agree on the listed inputs and the IV input.
  set answers := keyedAnswersWith (spongeAnswers f) G seed
  set answers' := keyedAnswersWith H G seed
  have hiv_eq : answers' (ivInput G.program) = answers (ivInput G.program) := by
    simp only [answers, answers', keyedAnswersWith, ↓reduceIte]
  have hkey : ∀ x, x ≠ ivInput G.program →
      answersImpl H F (.inl (keyedInput seed x)) = fullImpl f (.inl (keyedInput seed x)) →
      answers' x = answers x := by
    intro x hx h
    simp only [answers, answers', keyedAnswersWith, hx, ↓reduceIte, keyedHashWith]
    exact h
  have hcall : ∀ x, x ≠ ivInput G.program →
      .inl (keyedInput seed x) ∈ queriesUnder (fullImpl f) (keyedAnswerCall G.program seed x) := by
    intro x hx
    simp only [keyedAnswerCall, hx, ↓reduceIte, keyedHashCall, callKeccak256]
    exact List.mem_cons_self
  have h1 : ∀ x ∈ ivInput G.program :: r.proofs.list, answers' x = answers x := by
    intro x hx
    by_cases hiv : x = ivInput G.program
    · subst hiv
      exact hiv_eq
    · exact hkey x hiv (hlist _ (queriesUnder_mapM_full f _ x hx (hcall x hiv)))
  -- The statement's digest.
  have hdig' : statementDigestWith H seed p.1 p.2.1 = some digest := by
    rw [← simulateQ_statementDigestCall (F := F)]
    rw [simulateQ_congr _ fun t ht ↦ hver p hp t (by
      rw [queriesUnder_bind_full]
      exact List.mem_append_left _ ht), simulateQ_statementDigestCall]
    exact hdig
  have hdet : simulateQ (detImpl f) (statementDigestCall seed p.1 p.2.1) = digest := by
    have := simulateQ_fullImpl f (statementDigestCall seed p.1 p.2.1)
    rw [simulateQ_statementDigestCall, hdig] at this
    exact (Option.some_injective _ this).symm
  set input : SecondDigest.PublicInput₂ := ⟨PublicInput.ofDigest digest, PublicInput.ofDigest seed⟩
  set V := SecondDigest.seededSecondDigest G.program input
  -- The verifier's run under the full answers is within the check's.
  have hrun : ∀ t ∈ runInputsOf V answers (stateAnswers f) p.2.2,
      answersImpl answers' F t = answersImpl answers (stateAnswers f) t := by
    have himpl : (fun t ↦ simulateQ (fullImpl f) (keyedImpl G.program seed t)) =
        answersImpl answers (stateAnswers f) := by
      funext t
      rcases t with x | s
      · exact simulateQ_keyedAnswerCall (H := spongeAnswers f) (F := stateAnswers f) G seed x
      · rfl
    intro t ht
    have hv : ∀ t' ∈ queriesUnder (fullImpl f) (keyedImpl G.program seed t),
        answersImpl H F t' = fullImpl f t' := by
      intro t' ht'
      refine hver p hp t' ?_
      rw [queriesUnder_bind_full, hdet]
      refine List.mem_append_right _ ?_
      rw [verify_keyed]
      refine queriesUnder_simulateQ f (keyedImpl G.program seed) _ t ?_ ht'
      rw [himpl]
      exact ht
    rcases t with x | s
    · show answers' x = answers x
      by_cases hiv : x = ivInput G.program
      · subst hiv
        exact hiv_eq
      · exact hkey x hiv (hv _ (hcall x hiv))
    · show F s = stateAnswers f s
      exact hv (.inr s) List.mem_cons_self
  have hagr : AgreeOn V answers answers' (stateAnswers f) F r.proofs.list p.2.2 := by
    refine ⟨h1, hrun, fun t ht ↦ ?_⟩
    rcases t with x | s
    · rfl
    · have hp' := queriesUnder_prefix (impl := answersImpl (listedTable V.prog answers
        r.proofs.list) (stateAnswers f)) (impl' := answersImpl answers (stateAnswers f))
        (fun t u hu ↦ by
          rcases t with x | s
          · show answers x = some u
            have : listedAnswers answers (ivInput G.program :: r.proofs.list) x = some u := hu
            unfold listedAnswers at this
            split_ifs at this
            exact this
          · exact hu) (verifierComp V.seed V.program p.2.2)
      exact hrun (.inr s) (hp'.subset ht)
  have hseedH : seedWith H G salt = some seed :=
    (hagree (.inl (digestBytes salt ++ ivInput G.program)) (by rw [hq]; exact List.mem_cons_self)).trans
      hseed
  refine ⟨seed, hseedH, fun x hx ↦ ?_, fun hc ↦ hncoll ?_, p, hp, digest, hdig',
    (accepted_listed_congrOf hagr).mpr hacc,
    hbad.imp (badGroup_congrOf hagr).mpr (queryPassComplete_congrOf hagr).mpr⟩
  · exact fun h ↦ hlisted x hx ((h1 x (List.mem_cons_of_mem _ hx)).symm.trans h)
  · obtain ⟨x, hx, y, hy, hxy, d, hxd, hyd⟩ := hc
    exact ⟨x, hx, y, hy, hxy, d, (h1 x hx).symm.trans hxd, (h1 y hy).symm.trans hyd⟩

/-! ## The four games -/

/-- **A game's check** for a salt and records. -/
def _root_.Recursion.Salted.LocalGame.check (G : SaltedGuest) (salt : Salt) (r : Records) :
    LocalGame → OracleComp KeccakCalls Unit
  | .collision => collisionCheck G salt r
  | .badProofChallenge => proofCheck G salt r
  | .badBatchingChallenge => batchingCheck G salt r
  | .badMembershipChallenge => matrixCheck G salt r

/-- **A game won with the answers `H` and `F`.** -/
def _root_.Recursion.Salted.LocalGame.WonWith (H : Bytes → Option Digest)
    (F : KeccakState → Option KeccakState)
    (G : SaltedGuest) (salt : Salt) (r : Records) : LocalGame → Prop
  | .collision => WinsCollisionWith H F G salt r.collisions
  | .badProofChallenge => WinsProofWith H F G salt r.proofs
  | .badBatchingChallenge => WinsBatchingWith H F G salt r.batchings
  | .badMembershipChallenge => WinsMembershipWith H F G salt r.matrices

/-- **A game won with `f`'s answers is won with the answers its check recorded against `f`.** -/
theorem won_log (game : LocalGame) (G : SaltedGuest) (f : Permutation) (salt : Salt) (r : Records)
    (h : game.WonFor G f salt r) :
    let ℓ := (simulateQ (detImpl f) (withLog (game.check G salt r)) : Id (Unit × Log)).2
    game.WonWith (lookH ℓ) (lookF ℓ) G salt r := by
  intro ℓ
  obtain ⟨hc, hag⟩ := log_agrees f (game.check G salt r)
  obtain ⟨hH, hF⟩ := extends_log hc
  have hrun : simulateQ (answersImpl (lookH ℓ) (lookF ℓ)) (game.check G salt r) =
      some (simulateQ (detImpl f) (game.check G salt r) : Id Unit) := by
    rw [simulateQ_congr _ hag, simulateQ_fullImpl]
  cases game with
  | collision => exact winsCollisionWith_of_check hH hF hrun h
  | badProofChallenge => exact winsProofWith_of_agree hag h
  | badBatchingChallenge => exact winsBatchingWith_of_check hH hF hrun h
  | badMembershipChallenge => exact winsMembershipWith_of_check hH hF hrun h

end Recursion.Bounded

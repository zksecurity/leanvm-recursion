/-
  Recursion.Salted.Ideal.Answers

  The salted games with answers keep being won when the answers grow.
-/

module

public import RecursionStatement.Salted.Ideal

/-!
# More answers

Answers `H'` extend answers `H` (`Extends H H'`) when every answer of `H` is one of `H'`. Every
computation of `RecursionStatement/Salted/Generic.lean` that has a value under `H` and `F` has the
same value under extensions of them, so each game won with answers is won with more
(`winsCollisionWith_mono`, `winsSeedLinkWith_mono`, `winsBatchingWith_mono`,
`winsMembershipWith_mono`). The experiment's event reads the answers the check was given, and the
two-oracle argument reads the answers of the whole log.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

/-- **`g` extends `f`**: every answer of `f` is one of `g`. -/
def Extends {α β : Type} (f g : α → Option β) : Prop := ∀ x y, f x = some y → g x = some y

variable {H H' : Bytes → Option Digest} {F F' : KeccakState → Option KeccakState}

/-! ## The sponge -/

theorem duplex_ext (hF : Extends F F') {sp sp' : Sponge}
    (h : Compile.duplex (m := Option) F sp = some sp') :
    Compile.duplex (m := Option) F' sp = some sp' := by
  simp only [Compile.duplex, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨s, hs, hsp⟩ := h
  exact ⟨s, hF _ _ hs, hsp⟩

theorem squeeze_ext (hF : Extends F F') {sp : Sponge} {r : E × Sponge}
    (h : Compile.squeeze (m := Option) F sp = some r) :
    Compile.squeeze (m := Option) F' sp = some r := by
  simp only [Compile.squeeze, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨s, hs, hr⟩ := h
  exact ⟨s, duplex_ext hF hs, hr⟩

theorem absorb_ext (hF : Extends F F') {sp sp' : Sponge} {x : E} {tag : ℕ}
    (h : Compile.absorb (m := Option) F sp x tag = some sp') :
    Compile.absorb (m := Option) F' sp x tag = some sp' := by
  unfold Compile.absorb at h ⊢
  by_cases hc : sp.pending.length = rateScalars
  · rw [ite_eq_left hc] at h ⊢
    simp only [bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨s, hs, hr⟩ := h
    exact ⟨s, duplex_ext hF hs, hr⟩
  · rw [ite_eq_right hc] at h ⊢
    exact h

theorem obsAllWith_ext (hF : Extends F F') :
    ∀ (xs : List E) {sp sp' : Sponge}, obsAllWith F sp xs = some sp' →
      obsAllWith F' sp xs = some sp'
  | [], _, _, h => h
  | x :: xs, sp, sp', h => by
    simp only [obsAllWith, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨s, hs, h⟩ := h
    exact ⟨s, absorb_ext hF hs, obsAllWith_ext hF xs h⟩

theorem roundStepWith_ext (hF : Extends F F') {st r : E × Sponge} {g : E × E}
    (h : roundStepWith F st g = some r) : roundStepWith F' st g = some r := by
  simp only [roundStepWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨sp, hsp, q, hq, hr⟩ := h
  exact ⟨sp, obsAllWith_ext hF _ hsp, q, squeeze_ext hF hq, hr⟩

theorem roundsWith_ext (hF : Extends F F') :
    ∀ (rounds : List (E × E)) {claim : E} {sp : Sponge} {res : (List E × E) × Sponge},
      roundsWith F rounds claim sp = some res → roundsWith F' rounds claim sp = some res
  | [], _, _, _, h => h
  | round :: rest, claim, sp, res, h => by
    simp only [roundsWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
    obtain ⟨st, hst, r, hr, hres⟩ := h
    exact ⟨st, roundStepWith_ext hF hst, r, roundsWith_ext hF rest hr, hres⟩

theorem roundStateWith_ext (hF : Extends F F') (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ (j : ℕ) {st : E × Sponge}, roundStateWith F rounds claim sp j = some st →
      roundStateWith F' rounds claim sp j = some st
  | 0, _, h => h
  | j + 1, st, h => by
    simp only [roundStateWith, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨s, hs, h⟩ := h
    exact ⟨s, roundStateWith_ext hF rounds claim sp j hs, roundStepWith_ext hF h⟩

theorem badRoundWith_ext (hF : Extends F F') {n : ℕ} {f : List E → E} {rounds : List (E × E)}
    {claim : E} {sp : Sponge} {j : ℕ} (h : BadRoundWith F n f rounds claim sp j) :
    BadRoundWith F' n f rounds claim sp j := by
  obtain ⟨st, res, hst, hres, h⟩ := h
  exact ⟨st, res, roundStateWith_ext hF rounds claim sp j hst, roundsWith_ext hF rounds hres, h⟩

theorem lambdasFromWith_ext (hF : Extends F F') {seedState : KeccakState} {cs : List ChildClaims}
    {r : List (E × E) × Sponge} (h : lambdasFromWith F seedState cs = some r) :
    lambdasFromWith F' seedState cs = some r := by
  simp only [lambdasFromWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨sp, hsp, q, hq, hr⟩ := h
  exact ⟨sp, obsAllWith_ext hF _ hsp, q, squeeze_ext hF hq, hr⟩

theorem batchBadFromWith_ext (hF : Extends F F') {seedState : KeccakState} {bytecode : List K}
    {cs : List ChildClaims} {h : BatchingHints} (hb : BatchBadFromWith F seedState bytecode cs h) :
    BatchBadFromWith F' seedState bytecode cs h := by
  obtain ⟨lambdas, sp, hl, hb⟩ := hb
  refine ⟨lambdas, sp, lambdasFromWith_ext hF hl, ?_⟩
  rcases hb with hb | ⟨j, hj, hb⟩
  · exact Or.inl hb
  · exact Or.inr ⟨j, hj, badRoundWith_ext hF hb⟩

/-! ## The salted functions -/

theorem seedWith_ext (hH : Extends H H') {G : SaltedGuest} {salt : Salt} {seed : Digest}
    (h : seedWith H G salt = some seed) : seedWith H' G salt = some seed :=
  hH _ _ h

theorem statementPreimageWith_ext (hH : Extends H H') {seed : Digest} {s : NodeStatement}
    {x : Bytes} (h : statementPreimageWith H seed s = some x) :
    statementPreimageWith H' seed s = some x := by
  simp only [statementPreimageWith, keyedHashWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨a, ha, b, hb, hx⟩ := h
  exact ⟨a, hH _ _ ha, b, hH _ _ hb, hx⟩

theorem statementDigestWith_ext (hH : Extends H H') {seed : Digest} {s : NodeStatement}
    {d : Digest} (h : statementDigestWith H seed s = some d) :
    statementDigestWith H' seed s = some d := by
  simp only [statementDigestWith, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨x, hx, hd⟩ := h
  exact ⟨x, statementPreimageWith_ext hH hx, hH _ _ hd⟩

theorem membershipChallengeWith_ext (hH : Extends H H') (hF : Extends F F') {seed root : Digest}
    {z : E} (h : membershipChallengeWith H F seed root = some z) :
    membershipChallengeWith H' F' seed root = some z := by
  simp only [membershipChallengeWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
  obtain ⟨label, hl, state, hs, r, hr, hz⟩ := h
  exact ⟨label, hH _ _ hl, state, hF _ _ hs, r, squeeze_ext hF hr, hz⟩

theorem batchingSeedWith_ext (hH : Extends H H') (hF : Extends F F') {seed : Digest}
    {state : KeccakState} (h : batchingSeedWith H F seed = some state) :
    batchingSeedWith H' F' seed = some state := by
  simp only [batchingSeedWith, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨label, hl, hs⟩ := h
  exact ⟨label, hH _ _ hl, hF _ _ hs⟩

theorem childClaimsWith_ext (hH : Extends H H') (seed : Digest) :
    ∀ (children : List Child) {cs : List ChildClaims}, childClaimsWith H seed children = some cs →
      childClaimsWith H' seed children = some cs
  | [], _, h => h
  | child :: children, cs, h => by
    simp only [childClaimsWith, List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h ⊢
    obtain ⟨c, ⟨d, hd, hc⟩, cs', hcs', hcs⟩ := h
    exact ⟨c, ⟨d, statementDigestWith_ext hH hd, hc⟩, cs',
      childClaimsWith_ext hH seed children hcs',
      hcs⟩

theorem stringsWith_ext (hH : Extends H H') (hF : Extends F F') {seed : Digest}
    {r : CollisionRecord} {xs : List Bytes} (h : r.stringsWith H F seed = some xs) :
    r.stringsWith H' F' seed = some xs := by
  cases r with
  | payloads inputs => exact h
  | statement s =>
    simp only [CollisionRecord.stringsWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
    obtain ⟨x, hx, hxs⟩ := h
    exact ⟨x, statementPreimageWith_ext hH hx, hxs⟩
  | daClaim claim => exact h
  | derivedDaClaim root =>
    simp only [CollisionRecord.stringsWith, bind, Option.bind_eq_some_iff, pure] at h ⊢
    obtain ⟨z, hz, hxs⟩ := h
    exact ⟨z, membershipChallengeWith_ext hH hF hz, hxs⟩

theorem mapM_stringsWith_ext (hH : Extends H H') (hF : Extends F F') (seed : Digest) :
    ∀ (records : List CollisionRecord) {named : List (List Bytes)},
      records.mapM (·.stringsWith H F seed) = some named →
        records.mapM (·.stringsWith H' F' seed) = some named
  | [], _, h => h
  | r :: rs, named, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h ⊢
    obtain ⟨xs, hxs, ns, hns, hn⟩ := h
    exact ⟨xs, stringsWith_ext hH hF hxs, ns, mapM_stringsWith_ext hH hF seed rs hns, hn⟩

/-! ## Merkle roots -/

theorem merkleRootM_ext {h h' : List UInt8 → Option Common.DigestBytes} (hh : Extends h h') :
    ∀ (d : ℕ) {f f' : ℕ → Option Common.DigestBytes}, (∀ i, Extends (fun _ : Unit ↦ f i)
        (fun _ : Unit ↦ f' i)) → ∀ {root : Common.DigestBytes},
      LeanDa.merkleRootMWithHash h d f = some root → LeanDa.merkleRootMWithHash h' d f' = some root
  | 0, f, f', hf, root, hr => hf 0 () root hr
  | d + 1, f, f', hf, root, hr => by
    refine merkleRootM_ext hh d (f := LeanDa.upMWithHash h f) (fun i _ v hv ↦ ?_) hr
    simp only [LeanDa.upMWithHash, bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨a, ha, b, hb, hv⟩ := hv
    exact ⟨a, hf _ () a ha, b, hf _ () b hb, hh _ _ hv⟩

theorem commitCellsM_ext {h h' : List UInt8 → Option Common.DigestBytes} (hh : Extends h h')
    {r : ℕ} (c : Fin (r * 128) → LeanDa.Cell) {root : Common.DigestBytes}
    (hc : LeanDa.commitCellsMWithHash h c = some root) :
    LeanDa.commitCellsMWithHash h' c = some root := by
  refine merkleRootM_ext hh _ (fun i _ v hv ↦ ?_) hc
  exact merkleRootM_ext hh 7 (fun j _ u hu ↦ hh _ _ hu) hv

theorem opensUnderWith_ext (hH : Extends H H') {seed root : Digest} {z : E}
    {matrix : Da.MatrixWitness} (h : OpensUnderWith H seed root z matrix) :
    OpensUnderWith H' seed root z matrix := by
  obtain ⟨h1, h2, h3, hc, h5⟩ := h
  refine ⟨h1, h2, h3, commitCellsM_ext (fun x y hy ↦ ?_) _ hc, h5⟩
  simp only [keyedHashWith, Option.map_eq_map, Option.map_eq_some_iff] at hy ⊢
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨d, hH _ _ hd, rfl⟩

/-! ## The games -/

theorem winsCollisionWith_mono (hH : Extends H H') (hF : Extends F F') {G : SaltedGuest}
    {salt : Salt} {records : List CollisionRecord} (h : WinsCollisionWith H F G salt records) :
    WinsCollisionWith H' F' G salt records := by
  obtain ⟨seed, hs, named, hn, hw⟩ := h
  refine ⟨seed, seedWith_ext hH hs, named, mapM_stringsWith_ext hH hF seed records hn, ?_⟩
  rcases hw with ⟨x, hx, y, hy, hne, d, hdx, hdy⟩ | ⟨x, hx, hz⟩
  · exact Or.inl ⟨x, hx, y, hy, hne, d, hH _ _ hdx, hH _ _ hdy⟩
  · exact Or.inr ⟨x, hx, hH _ _ hz⟩

theorem winsSeedLinkWith_mono (hH : Extends H H') {G : SaltedGuest} {salt : Salt}
    {records : List SeedLinkRecord} (h : WinsSeedLinkWith H G salt records) :
    WinsSeedLinkWith H' G salt records := by
  obtain ⟨seed, hs, r, hr, hne, d, h1, h2⟩ := h
  exact ⟨seed, seedWith_ext hH hs, r, hr, hne, d, statementDigestWith_ext hH h1,
    statementDigestWith_ext hH h2⟩

theorem winsBatchingWith_mono (hH : Extends H H') (hF : Extends F F') {G : SaltedGuest}
    {salt : Salt} {records : List BatchingRecord} (h : WinsBatchingWith H F G salt records) :
    WinsBatchingWith H' F' G salt records := by
  obtain ⟨seed, hs, r, hr, cs, hcs, h16, hshape, hn, state, hst, hbad⟩ := h
  exact ⟨seed, seedWith_ext hH hs, r, hr, cs, childClaimsWith_ext hH seed _ hcs, h16, hshape, hn,
    state, batchingSeedWith_ext hH hF hst, batchBadFromWith_ext hF hbad⟩

theorem winsMembershipWith_mono (hH : Extends H H') (hF : Extends F F') {G : SaltedGuest}
    {salt : Salt} {records : List MatrixRecord} (h : WinsMembershipWith H F G salt records) :
    WinsMembershipWith H' F' G salt records := by
  obtain ⟨seed, hs, r, hr, z, hz, ho, hn⟩ := h
  exact ⟨seed, seedWith_ext hH hs, r, hr, z, membershipChallengeWith_ext hH hF hz,
    opensUnderWith_ext hH ho, hn⟩

end
end Recursion.Salted

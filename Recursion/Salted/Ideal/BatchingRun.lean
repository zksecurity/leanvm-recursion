/-
  Recursion.Salted.Ideal.BatchingRun

  A won batching game, at answers, is an accepted run of the program that accepts on a bad
  batching challenge.
-/

module

public import Recursion.Salted.Ideal.BatchingCert
public import Recursion.Salted.Ideal.Answers

/-!
# The batching game as an accepted run

The compiled run of a verifier program with answers in `Option` (`runWithHash` at `Option`):
`runO_bind` runs a sequence, and `RunsW p sp xs a sp'` says that `p` runs from the sponge `sp` on
the scalars `xs`, whatever follows them, to the value `a` at the sponge `sp'`. A read absorbs, a
sample squeezes, so the count's and the children's reads run as the absorptions of their cells
(`runsW_readChildCount`, `runsW_readChildren`), and the rounds as `roundsWith`
(`runsW_badRounds`).

**`accepted_of_winsBatching`**: if the batching game is won at answers `H` and `F`, the program
that accepts on a bad batching challenge (`badBatchingProgram 17`), from the seeding of the seed
and the batching label's answer, accepts the proof whose stream is the cells of the record's
children, then, unless the lambdas are bad, its rounds' values; and that stream begins with fewer
than `17` children of the bytecode's shapes. A bad round of the game's transcript is a bad round of
the program's (`anyRoundBad_of_badRoundWith`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Rom LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-! ## The run with answers in `Option` -/

/-- The compiled run with answers in `Option`. -/
abbrev runO {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) :
    Option (Option (α × VerifierProgramState)) :=
  runWithHash (m := Option) H F p s

/-- **The run of a sequence**: the first program's, then the continuation's. -/
theorem runO_bind {α β : Type} (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState), runO H F (p.bind f) s =
      (runO H F p s).bind fun o ↦ match o with
        | some r => runO H F (f r.1) r.2
        | none => some none
  | .ret a, s => rfl
  | .fail, s => rfl
  | .read k, s => by
    simp only [runO, VerifierProgram.bind, Compile.runWithHash]
    split
    · rfl
    · simp only [bind, Option.bind_assoc]
      congr 1
      funext sp
      exact runO_bind f (k _) _
  | .sample k, s => by
    simp only [runO, VerifierProgram.bind, Compile.runWithHash]
    simp only [bind, Option.bind_assoc]
    congr 1
    funext r
    exact runO_bind f (k _) _
  | .grind b k, s => by
    simp only [runO, VerifierProgram.bind, Compile.runWithHash]
    split
    · rfl
    · simp only [bind, Option.bind_assoc]
      congr 1
      funext sp
      congr 1
      funext r
      split
      · exact runO_bind f k _
      · rfl
  | .commit ht w k, s => by
    simp only [runO, VerifierProgram.bind, Compile.runWithHash]
    split
    · simp only [bind, Option.bind_assoc]
      congr 1
      funext sp
      congr 1
      funext sp'
      split
      · exact runO_bind f k _
      · rfl
    · rfl
  | .query i ps k, s => by
    simp only [runO, VerifierProgram.bind, Compile.runWithHash]
    split
    · simp only [bind, Option.bind_assoc]
      congr 1
      funext rows
      split
      · exact runO_bind f (k _) _
      · rfl
    · rfl

/-- **`p` runs from `sp` on the scalars `xs` to `a` at `sp'`**, whatever follows in the proof. -/
def RunsW {α : Type} (p : VerifierProgram α) (sp : Sponge) (xs : List E) (a : α) (sp' : Sponge) :
    Prop :=
  ∀ (rest : List E) (os : List (List Opening)) (roots : List (Digest × ℕ × ℕ)),
    runO H F p ⟨sp, xs ++ rest, os, roots⟩ = some (some (a, ⟨sp', rest, os, roots⟩))

variable {H F}

theorem RunsW.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {sp sp1 sp2 : Sponge} {xs ys : List E} {a : α} {b : β} (hp : RunsW H F p sp xs a sp1)
    (hf : RunsW H F (f a) sp1 ys b sp2) : RunsW H F (p >>= f) sp (xs ++ ys) b sp2 := by
  intro rest os roots
  show runO H F (p.bind f) _ = _
  rw [runO_bind, List.append_assoc, hp]
  exact hf rest os roots

theorem RunsW.of_eq {α : Type} {p : VerifierProgram α} {sp sp' : Sponge} {xs ys : List E} {a : α}
    (h : RunsW H F p sp xs a sp') (hxy : xs = ys) : RunsW H F p sp ys a sp' := hxy ▸ h

theorem runsW_ret {α : Type} (a : α) (sp : Sponge) : RunsW H F (pure a) sp [] a sp :=
  fun _ _ _ ↦ rfl

theorem runsW_readScalar {sp sp' : Sponge} {x : E}
    (h : Compile.absorb (m := Option) F sp x dsObserve = some sp') :
    RunsW H F VerifierProgram.readScalar sp [x] x sp' := by
  intro rest os roots
  simp only [runO, VerifierProgram.readScalar, Compile.runWithHash, List.cons_append, bind, h]
  rfl

theorem runsW_sampleChallenge {sp sp' : Sponge} {c : E}
    (h : Compile.squeeze (m := Option) F sp = some (c, sp')) :
    RunsW H F VerifierProgram.sampleChallenge sp [] c sp' := by
  intro rest os roots
  simp only [runO, VerifierProgram.sampleChallenge, Compile.runWithHash, bind, h]
  rfl

theorem runsW_require {c : Prop} [Decidable c] (hc : c) (sp : Sponge) :
    RunsW H F (VerifierProgram.require c) sp [] () sp := by
  intro rest os roots
  simp only [runO, VerifierProgram.require, hc, ↓reduceIte]
  rfl

theorem runsW_liftOption {α : Type} (a : α) (sp : Sponge) :
    RunsW H F (liftOption (some a)) sp [] a sp :=
  runsW_ret a sp

theorem obsAllWith_cons {sp : Sponge} {x : E} {xs : List E} {sp' : Sponge}
    (h : obsAllWith F sp (x :: xs) = some sp') :
    ∃ sp1, Compile.absorb (m := Option) F sp x dsObserve = some sp1 ∧
      obsAllWith F sp1 xs = some sp' := by
  simp only [obsAllWith, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
  exact h

theorem obsAllWith_append {sp : Sponge} {xs ys : List E} {sp' : Sponge}
    (h : obsAllWith F sp (xs ++ ys) = some sp') :
    ∃ sp1, obsAllWith F sp xs = some sp1 ∧ obsAllWith F sp1 ys = some sp' := by
  simp only [obsAllWith, List.foldlM_append, bind, Option.bind_eq_some_iff] at h
  exact h

theorem runsW_readScalars : ∀ (xs : List E) {sp sp' : Sponge}, obsAllWith F sp xs = some sp' →
    RunsW H F (VerifierProgram.readScalars xs.length) sp xs xs sp'
  | [], sp, sp', h => by
    simp only [obsAllWith, List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact runsW_ret _ _
  | x :: xs, sp, sp', h => by
    obtain ⟨sp1, h1, h2⟩ := obsAllWith_cons h
    refine (RunsW.bind (ys := xs ++ []) (runsW_readScalar h1) ?_).of_eq (by simp)
    refine RunsW.bind (ys := []) (runsW_readScalars xs h2) ?_
    exact runsW_ret _ _

/-! ## The count and the children -/

theorem runsW_readChildCount {M n : ℕ} (hM : M ≤ 2 ^ 64 - 1) (hn : n < M) {sp sp' : Sponge}
    (h : obsAllWith F sp (childCountCells n) = some sp') :
    RunsW H F (readChildCount M) sp (childCountCells n) n sp' := by
  have hr := runsW_readScalars (H := H) _ h
  have hl : (childCountCells n).length = rateScalars := by simp [headCells_eq, rateScalars]
  rw [hl] at hr
  unfold readChildCount
  refine (RunsW.bind (ys := [] ++ []) hr (RunsW.bind (ys := [])
    (runsW_require (by simp [headCells_eq, rateScalars]) _) ?_)).of_eq (by simp)
  rw [show (childCountCells n).getD 0 0 = Verifier.gpow n by simp [headCells_eq],
    countOf_gpow hM hn]
  exact runsW_liftOption _ _

theorem runsW_readChild {bytecode : List K} {c : ChildClaims}
    (hc : ChildHasBytecodeShape bytecode c) {sp sp' : Sponge}
    (h : obsAllWith F sp (childCells c) = some sp') :
    RunsW H F (readChild (Nat.log2 bytecode.length)) sp (childCells c) c sp' := by
  have hr := runsW_readScalars (H := H) _ h
  rw [length_childCells hc] at hr
  unfold readChild
  refine (RunsW.bind (ys := [] ++ []) hr (RunsW.bind (ys := [])
    (runsW_require (drop_childCells hc) _) ?_)).of_eq (by simp)
  rw [parseChild_childCells hc]
  exact runsW_liftOption _ _

theorem runsW_readChildren {bytecode : List K} :
    ∀ (cs : List ChildClaims), (∀ c ∈ cs, ChildHasBytecodeShape bytecode c) →
      ∀ {sp sp' : Sponge}, obsAllWith F sp (cs.flatMap childCells) = some sp' →
        RunsW H F (readChildren (Nat.log2 bytecode.length) cs.length) sp (cs.flatMap childCells)
          cs sp'
  | [], _, sp, sp', h => by
    simp only [List.flatMap_nil, obsAllWith, List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact runsW_ret _ _
  | c :: cs, hs, sp, sp', h => by
    rw [List.flatMap_cons] at h
    obtain ⟨sp1, h1, h2⟩ := obsAllWith_append h
    refine (RunsW.bind (ys := cs.flatMap childCells ++ [])
      (runsW_readChild (hs c List.mem_cons_self) h1) ?_).of_eq (by simp)
    refine RunsW.bind (ys := [])
      (runsW_readChildren cs (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)) h2) ?_
    exact runsW_ret _ _

/-! ## The rounds -/

theorem squeeze_fst {sp : Sponge} {r : E × Sponge}
    (h : Compile.squeeze (m := Option) F sp = some r) :
    r.1 = challengeOf r.2.state := by
  simp only [Compile.squeeze, Compile.duplex, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨_, ⟨s, -, rfl⟩, rfl⟩ := h
  rfl

theorem roundStepWith_eq {claim : E} {sp : Sponge} {g : E × E} {st : E × Sponge}
    (h : roundStepWith F (claim, sp) g = some st) :
    ∃ sp1 sp2, Compile.absorb (m := Option) F sp g.1 dsObserve = some sp1 ∧
      Compile.absorb (m := Option) F sp1 g.2 dsObserve = some sp2 ∧
      Compile.squeeze (m := Option) F sp2 = some (challengeOf st.2.state, st.2) ∧
      st.1 = sumcheckRoundPolynomial claim g (challengeOf st.2.state) := by
  simp only [roundStepWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨sp2, hsp2, r, hr, rfl⟩ := h
  obtain ⟨sp1, h1, h2⟩ := obsAllWith_cons hsp2
  have h2' := obsAllWith_cons h2
  obtain ⟨sp3, h3, h4⟩ := h2'
  simp only [obsAllWith, List.foldlM_nil, pure, Option.some.injEq] at h4
  subst h4
  have hc := squeeze_fst hr
  refine ⟨sp1, sp3, h1, h3, ?_, ?_⟩
  · rw [← hc]
    exact hr
  · simp only [hc]

theorem runsW_badRounds : ∀ (rounds : List (E × E)) {claim : E} {sp : Sponge}
    {res : (List E × E) × Sponge}, roundsWith F rounds claim sp = some res →
      RunsW H F (badRoundsProgram claim rounds.length) sp (rounds.flatMap fun g ↦ [g.1, g.2])
        (rounds.zip res.1.1) res.2
  | [], claim, sp, res, h => by
    simp only [roundsWith, Option.some.injEq] at h
    subst h
    exact runsW_ret _ _
  | gr :: rounds, claim, sp, res, h => by
    simp only [roundsWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨st, hst, r, hr, rfl⟩ := h
    obtain ⟨sp1, sp2, h1, h2, h3, h4⟩ := roundStepWith_eq hst
    have hrest := runsW_badRounds rounds hr
    rw [h4] at hrest
    refine (RunsW.bind (ys := [gr.2] ++ ([] ++ ((rounds.flatMap fun g ↦ [g.1, g.2]) ++ [])))
      (runsW_readScalar h1) ?_).of_eq (by simp)
    refine RunsW.bind (ys := [] ++ ((rounds.flatMap fun g ↦ [g.1, g.2]) ++ []))
      (runsW_readScalar h2) ?_
    refine RunsW.bind (ys := (rounds.flatMap fun g ↦ [g.1, g.2]) ++ [])
      (runsW_sampleChallenge h3) ?_
    refine RunsW.bind (ys := []) hrest ?_
    exact runsW_ret _ _

theorem roundStateWith_cons (gr : E × E) (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ j : ℕ, roundStateWith F (gr :: rounds) claim sp (j + 1) =
      (roundStepWith F (claim, sp) gr).bind fun st ↦ roundStateWith F rounds st.1 st.2 j
  | 0 => by
    simp only [roundStateWith, Option.bind_some, List.getD_cons_zero]
    rcases roundStepWith F (claim, sp) gr <;> rfl
  | j + 1 => by
    rw [roundStateWith, roundStateWith_cons gr rounds claim sp j]
    simp only [roundStateWith, Option.bind_assoc, List.getD_cons_succ]

/-- **A bad round of the transcript is a bad round of the program's.** -/
theorem anyRoundBad_of_badRoundWith {n : ℕ} {f : List E → E} :
    ∀ (rounds : List (E × E)) (claim : E) (pre : List E) (sp : Sponge)
      (res : (List E × E) × Sponge) (j : ℕ) (st : E × Sponge),
      roundsWith F rounds claim sp = some res → roundStateWith F rounds claim sp j = some st →
      j < rounds.length →
      RoundBadAt n f st.1 (pre ++ res.1.1.take j) (rounds.getD j (0, 0)) (res.1.1.getD j 0) →
      AnyRoundBad n f claim pre (rounds.zip res.1.1)
  | [], _, _, _, _, _, _, _, _, hj, _ => absurd hj (by simp)
  | gr :: rounds, claim, pre, sp, res, j, st, hres, hst, hj, hbad => by
    simp only [roundsWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hres
    obtain ⟨st1, hst1, r, hr, rfl⟩ := hres
    obtain ⟨-, -, -, -, -, h4⟩ := roundStepWith_eq hst1
    rcases j with _ | j
    · simp only [roundStateWith, Option.some.injEq] at hst
      subst hst
      left
      simpa using hbad
    · right
      rw [roundStateWith_cons, Option.bind_eq_some_iff] at hst
      obtain ⟨st1', hst1', hst⟩ := hst
      rw [hst1, Option.some.injEq] at hst1'
      subst hst1'
      rw [← h4]
      refine anyRoundBad_of_badRoundWith rounds st1.1 (pre ++ [challengeOf st1.2.state]) st1.2 r
        j st hr hst (by simpa using hj) ?_
      simpa [List.append_assoc] using hbad

/-! ## The accepted run -/

theorem length_childClaimsWith {seed : Digest} (children : List Child) (counts : List ℕ)
    {cs : List ChildClaims} (h : childClaimsWith H seed children counts = some cs) :
    cs.length ≤ children.length := by
  unfold childClaimsWith at h
  have hz : (children.zip counts).length ≤ children.length := by
    rw [List.length_zip]
    exact Nat.min_le_left _ _
  refine le_trans (le_of_eq ?_) hz
  generalize children.zip counts = ps at h
  induction ps generalizing cs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, -, cs', hcs', rfl⟩ := h
    simp [ih hcs']

open Classical in
/-- **A won batching game is an accepted run**: the program that accepts on a bad batching
challenge, from the seeding of the seed and the batching label's answer, accepts a proof whose
stream begins with fewer than `17` children of the bytecode's shapes. -/
theorem accepted_of_winsBatching {G : SaltedGuest} {salt : Salt} {records : List BatchingRecord}
    (h : WinsBatchingWith H F G salt records) :
    ∃ z : (Digest × Digest) × Proof,
      Rom.verify H F (saltedBatchSeeds.seed z.1)
          (nodeAt (badBatchingProgram 17 G.bytecode) (saltedBatchSeeds.root z.1)) z.2 =
        some true ∧ ShapedStream G.bytecode 17 z.2 := by
  obtain ⟨seed, -, r, -, cs, hcs, h16, hshape, hn, state, hst, lambdas, sp, hl, hbad⟩ := h
  have hstate : F (seedInput seed (keccak256 batchingLabel)) = some state := hst
  simp only [lambdasFromWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at hl
  obtain ⟨sp0, hsp0, ⟨lam, sp'⟩, hq, hlam, rfl⟩ := hl
  subst hlam
  have hlt : cs.length < 17 := by have := length_childClaimsWith _ _ hcs; omega
  have hM : (17 : ℕ) ≤ 2 ^ 64 - 1 := by norm_num
  rw [cellsBeforeChallenge] at hsp0
  obtain ⟨sp1, hc1, hc2⟩ := obsAllWith_append hsp0
  set bytecode := G.bytecode
  set nB := Nat.log2 bytecode.length
  set lambdas := lambdaPowers lam cs.length
  -- the run of the count and the children, then of the rest from `sp0` on `tail`
  have hrun : ∀ (tail : List E) (spf : Sponge),
      RunsW H F (badAfterChildren bytecode cs) sp0 tail true spf →
      Rom.verify H F (saltedBatchSeeds.seed (seed, keccak256 batchingLabel))
          (nodeAt (badBatchingProgram 17 bytecode) (saltedBatchSeeds.root (seed, keccak256 batchingLabel)))
          ⟨cellsBeforeChallenge cs ++ tail, []⟩ = some true := by
    intro tail spf hrest
    have hR : RunsW H F (badBatchingProgram 17 bytecode) ⟨state, []⟩
        (cellsBeforeChallenge cs ++ tail) true spf := by
      refine (RunsW.bind (ys := cs.flatMap childCells ++ tail)
        (runsW_readChildCount hM hlt hc1) ?_).of_eq (by simp [cellsBeforeChallenge])
      exact RunsW.bind (runsW_readChildren cs hshape hc2) hrest
    have hr := hR [] [] []
    rw [List.append_nil] at hr
    dsimp only [runO] at hr
    simp only [Rom.verify, Seed.run, Seed.hsRun, saltedBatchSeeds, bind, pure, Option.bind,
      hstate, runProofWithHash]
    have hP : nodeAt (badBatchingProgram 17 bytecode) [] = badBatchingProgram 17 bytecode := rfl
    rw [hP, hr]
    rfl
  have hshaped : ∀ tail : List E, ShapedStream bytecode 17 ⟨cellsBeforeChallenge cs ++ tail, []⟩ :=
    fun tail ↦ ⟨cs, hlt, hshape, List.prefix_append _ _⟩
  by_cases hlb : LambdaBad (gapsB bytecode cs) (flat2 lambdas)
  · refine ⟨((seed, keccak256 batchingLabel), ⟨cellsBeforeChallenge cs ++ [], []⟩), hrun [] sp' ?_, hshaped []⟩
    unfold badAfterChildren
    refine RunsW.bind (ys := []) (runsW_sampleChallenge hq) ?_
    simp only [lambdas] at hlb
    simp only [hlb, ↓reduceIte]
    exact runsW_ret _ _
  · rcases hbad with hbad | ⟨j, hj, st, res, hst, hres, hne, hz⟩
    · exact absurd hbad hlb
    set rounds := r.hints.sumcheckMessages
    have hany : AnyRoundBad nB (bytecodePoly bytecode cs lambdas) (batchedClaim cs lambdas) []
        (rounds.zip res.1.1) := by
      rw [show nB = rounds.length from hn.symm]
      exact anyRoundBad_of_badRoundWith rounds _ [] sp' res j st hres hst hj
        ⟨by simpa using hne, by simpa using hz⟩
    refine ⟨((seed, keccak256 batchingLabel), ⟨cellsBeforeChallenge cs ++ (rounds.flatMap fun g ↦ [g.1, g.2]), []⟩),
      hrun _ res.2 ?_, hshaped _⟩
    unfold badAfterChildren
    refine (RunsW.bind (ys := (rounds.flatMap fun g ↦ [g.1, g.2]) ++ [])
      (runsW_sampleChallenge hq) ?_).of_eq (by simp)
    simp only [lambdas] at hlb
    simp only [hlb, ↓reduceIte]
    have hrs := runsW_badRounds (H := H) rounds hres
    rw [hn] at hrs
    refine RunsW.bind (ys := [] ++ []) hrs ?_
    refine RunsW.bind (ys := []) (runsW_require hany _) ?_
    exact runsW_ret _ _

end
end Recursion.Salted

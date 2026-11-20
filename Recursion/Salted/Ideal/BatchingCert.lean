/-
  Recursion.Salted.Ideal.BatchingCert

  The batching's bad challenges as the acceptance of a verifier program, and its doom
  certificate.
-/

module

public import LeanVM.Guest.Batch.Rom

/-!
# A program that accepts on a bad challenge

leanVM's random-oracle theorem (`Compile.Rom`) bounds the probability that a verifier program,
its challenges answered by random functions, accepts a proof whose extracted history passes
through the doom of a certificate. The batching game's event is not an acceptance: it is a bad
challenge, the lambdas or a round's. So the event is made one: `badBatchingProgram M bytecode`
reads the count and fewer than `M` children as leanVM's bounded batching program does, squeezes
`λ`, runs the sumcheck's rounds reading each round's two values and squeezing its challenge
(`badRoundsProgram`), and accepts exactly when `λ`'s powers are bad for the gaps (`LambdaBad`) or a
round is bad (`AnyRoundBad`, round by round `RoundBadAt`: the round's polynomial less the cube sum
along its coordinate is not zero, and vanishes at the round's challenge).

**The certificate** (`badCert`): past the reads of the count and of fewer than `M` children of the
bytecode's shapes (`ShapedPre`), doom is that no challenge has been bad so far; it holds at the
start, and the program does not accept from it. A challenge breaks it at a root of a nonzero
polynomial fixed before the challenge: `λ` at fewer than `2n` values for `n < M` children
(leanVM's `lam_bad_card`), a round's challenge at at most two (`quadratic_roots`). So every escape
bound is at most `batchε M` (`badCert_bound`), leanVM's `2 max(M, 1)/|E|`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Rom LeanVM.Node LeanVM.Guest.Batch
open scoped ENNReal

@[expose] public section

/-! ## The bad rounds -/

/-- **A round is bad**: from `claim` after the challenges `pre`, the round's polynomial of the
values `g` less the cube sum of `f` along the round's coordinate is not zero, and vanishes at the
round's challenge `r`. -/
def RoundBadAt (n : ℕ) (f : List E → E) (claim : E) (pre : List E) (g : E × E) (r : E) : Prop :=
  (∃ x, sumcheckRoundPolynomial claim g x - cubeSum n f (pre ++ [x]) ≠ 0) ∧
    sumcheckRoundPolynomial claim g r - cubeSum n f (pre ++ [r]) = 0

/-- **Some round is bad**, of the rounds' values and challenges `rs` from `claim` after `pre`. -/
def AnyRoundBad (n : ℕ) (f : List E → E) : E → List E → List ((E × E) × E) → Prop
  | _, _, [] => False
  | claim, pre, (g, r) :: rs =>
    RoundBadAt n f claim pre g r ∨
      AnyRoundBad n f (sumcheckRoundPolynomial claim g r) (pre ++ [r]) rs

/-! ## The program -/

/-- **The sumcheck's rounds**, keeping each round's two values and its challenge. -/
def badRoundsProgram : E → ℕ → VerifierProgram (List ((E × E) × E))
  | _, 0 => pure []
  | claim, k + 1 => do
    let g1 ← VerifierProgram.readScalar
    let gInfinity ← VerifierProgram.readScalar
    let challenge ← VerifierProgram.sampleChallenge
    let rest ← badRoundsProgram (sumcheckRoundPolynomial claim (g1, gInfinity) challenge) k
    return ((g1, gInfinity), challenge) :: rest

/-- **A bad challenge after the children `cs`**, with the challenge `lam` and the rounds `rs`:
the lambdas are bad for the gaps, or a round is bad. -/
def BadAfter (bytecode : List K) (cs : List ChildClaims) (lam : E) (rs : List ((E × E) × E)) :
    Prop :=
  let lambdas := lambdaPowers lam cs.length
  LambdaBad (gapsB bytecode cs) (flat2 lambdas) ∨
    AnyRoundBad (Nat.log2 bytecode.length) (bytecodePoly bytecode cs lambdas)
      (batchedClaim cs lambdas) [] rs

open Classical in
/-- **The program after the children**: squeeze `λ`, run the rounds, accept on a bad challenge. -/
noncomputable def badAfterChildren (bytecode : List K) (cs : List ChildClaims) :
    VerifierProgram Bool := do
  let lam ← VerifierProgram.sampleChallenge
  let rs ← badRoundsProgram (batchedClaim cs (lambdaPowers lam cs.length))
    (Nat.log2 bytecode.length)
  VerifierProgram.require (BadAfter bytecode cs lam rs)
  return true

/-- **The program that accepts on a bad batching challenge**, of fewer than `M` children: the
count and the children as in leanVM's bounded batching program, then `badAfterChildren`. -/
noncomputable def badBatchingProgram (M : ℕ) (bytecode : List K) : VerifierProgram Bool := do
  let n ← readChildCount M
  let cs ← readChildren (Nat.log2 bytecode.length) n
  badAfterChildren bytecode cs

/-! ## The specification after the children -/

/-- **The challenge `λ`**: doom kept unless `λ`'s powers are bad for the gaps, at fewer than `2n`
values for `n < M` children. -/
noncomputable def badLamSpec (G : List E) {n M : ℕ} (hG : G.length = 2 * n) (hn : n < M) :
    Spec VerifierProgram.sampleChallenge (fun _ ↦ True)
      (fun c _ ↦ ¬ LambdaBad G (flat2 (lambdaPowers c n))) (batchε M) (batchε M) 0 :=
  (Spec.sampleE (Pre := fun _ ↦ True)
      (Post := fun c _ ↦ ¬ LambdaBad G (flat2 (lambdaPowers c n))) (T := 0) (batchε M)
      fun _ _ ↦ by
        by_cases hg : ∃ g ∈ G, g ≠ 0
        · have hs : {c | ¬ ¬ LambdaBad G (flat2 (lambdaPowers c n))}.ncard ≤ 2 * n - 1 := by
            refine le_of_eq_of_le (congrArg Set.ncard ?_) (lam_bad_card hG hg)
            ext c
            simp [LambdaBad, hg]
          refine (card_filter_le hs).trans ?_
          rw [batchε_eq]
          gcongr
          exact_mod_cast (show 2 * n - 1 ≤ 2 * max M 1 by omega)
        · have he : {c | ¬ ¬ LambdaBad G (flat2 (lambdaPowers c n))} = ∅ := by
            ext c
            simp only [not_not, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun h ↦ hg h.1
          have hs : {c | ¬ ¬ LambdaBad G (flat2 (lambdaPowers c n))}.ncard ≤ 0 := by
            rw [he, Set.ncard_empty]
          refine (card_filter_le hs).trans ?_
          simp).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (add_zero _).le le_rfl

/-- A bad round's challenge is one of at most two roots. -/
theorem roundBad_card {n : ℕ} {f : List E → E} (hf : QuadraticIn n f) {claim : E} {pre : List E}
    (hl : pre.length < n) (g : E × E) (φ : Prop) :
    {r | ¬ (φ ∧ ¬ RoundBadAt n f claim pre g r)}.ncard ≤ 2 ∨ ¬ φ := by
  by_cases hφ : φ
  · left
    have hq : Quadratic fun x ↦ sumcheckRoundPolynomial claim g x - cubeSum n f (pre ++ [x]) :=
      Quadratic.sub ⟨g.2, claim + g.1 + g.1 + g.2, claim + g.1, fun x ↦ by
        simp only [sumcheckRoundPolynomial]; ring⟩ (quadratic_cubeSum hf hl)
    by_cases hne : ∃ x, sumcheckRoundPolynomial claim g x - cubeSum n f (pre ++ [x]) ≠ 0
    · refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (quadratic_roots hq hne)
      intro r hr
      simp only [Set.mem_ofPred_eq, not_and, not_not] at hr
      exact (hr hφ).2
    · have he : {r | ¬ (φ ∧ ¬ RoundBadAt n f claim pre g r)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h ↦ hne (h hφ).1
      rw [he, Set.ncard_empty]
      exact Nat.zero_le _
  · exact Or.inr hφ

/-- **The rounds**: doom kept unless a round is bad, each challenge breaking it at at most two
values. -/
noncomputable def badRoundsSpec (M : ℕ) {n : ℕ} {f : List E → E} (hf : QuadraticIn n f) :
    (k : ℕ) → (φ : Prop) → (claim : E) → (pre : List E) → pre.length + k = n →
    Spec (badRoundsProgram claim k) (fun _ ↦ φ) (fun rs _ ↦ φ ∧ ¬ AnyRoundBad n f claim pre rs)
      (batchε M) 0 0
  | 0, φ, claim, pre, _ =>
    (Spec.ret (Post := fun rs _ ↦ φ ∧ ¬ AnyRoundBad n f claim pre rs) []).mono
      (fun _ h ↦ ⟨h, by simp [AnyRoundBad]⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | k + 1, φ, claim, pre, hk =>
    (Spec.readE (Pre := fun _ ↦ φ) (Post := fun _ _ ↦ φ) (T := 0) (fun _ _ h ↦ h)
        (zero_le)).bind' fun g1 ↦
      (Spec.readE (Pre := fun _ ↦ φ) (Post := fun _ _ ↦ φ) (T := batchε M + 0) (fun _ _ h ↦ h)
          (add_zero _).le).bind' fun gInf ↦
        (Spec.sampleE (Pre := fun _ ↦ φ)
            (Post := fun r _ ↦ φ ∧ ¬ RoundBadAt n f claim pre (g1, gInf) r) (T := 0) (batchε M)
            fun _ hφ ↦ by
              have hs := (roundBad_card hf (claim := claim) (pre := pre) (by omega) (g1, gInf) φ).resolve_right (not_not.mpr hφ)
              exact (card_filter_le hs).trans (le_of_eq_of_le (by simp)
                (invE_two_le_batchε M))).bind' fun r ↦
          (badRoundsSpec M hf k (φ ∧ ¬ RoundBadAt n f claim pre (g1, gInf) r)
              (sumcheckRoundPolynomial claim (g1, gInf) r) (pre ++ [r])
              (by simp; omega)).bind' fun rest ↦
            (Spec.ret (Post := fun rs _ ↦ φ ∧ ¬ AnyRoundBad n f claim pre rs)
                (((g1, gInf), r) :: rest)).mono
              (fun _ h ↦ ⟨h.1.1, by simp only [AnyRoundBad, not_or]; exact ⟨h.1.2, h.2⟩⟩)
              (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The end**: from doom, the program does not accept. -/
noncomputable def badEndSpec (M : ℕ) (φ C : Prop) (h : φ → C → False) :
    Spec (do
        VerifierProgram.require C
        return true) (fun _ ↦ φ) (fun b _ ↦ b = false) (batchε M) 0 0 :=
  (Spec.require (Post := fun _ _ ↦ False) fun _ hφ hc ↦ h hφ hc).bind' fun _ ↦ Spec.dead

/-- **The specification after `n < M` children of the bytecode's shapes**: doom from the start,
kept unless a challenge is bad. -/
noncomputable def badRestSpec {M : ℕ} {bytecode : List K}
    (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length) {cs : List ChildClaims}
    (hn : cs.length < M) (hs : ∀ c ∈ cs, ChildHasBytecodeShape bytecode c) :
    Spec (badAfterChildren bytecode cs) (fun h ↦ h = []) (fun b _ ↦ b = false) (batchε M)
      (batchε M) 0 :=
  ((badLamSpec (gapsB bytecode cs) (length_gapsB bytecode cs) hn).bind' fun lam ↦
    (badRoundsSpec M (bytecode_quadraticIn hb (bytecodePoints hs) (lambdaPowers lam cs.length))
        _ (¬ LambdaBad (gapsB bytecode cs) (flat2 (lambdaPowers lam cs.length)))
        (batchedClaim cs (lambdaPowers lam cs.length)) [] (by simp)).bind' fun rs ↦
      badEndSpec M _ (BadAfter bytecode cs lam rs) fun hφ hc ↦ by
        rcases hc with hc | hc
        · exact hφ.1 hc
        · exact hφ.2 hc).mono
    (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The program after the children -/

/-- **Past the count's and the children's cells, the program is `badAfterChildren`.** -/
theorem after_badBatching {M : ℕ} (hM : M ≤ 2 ^ 64 - 1) {bytecode : List K}
    {cs : List ChildClaims} (hn : cs.length < M) (hs : ∀ c ∈ cs, ChildHasBytecodeShape bytecode c)
    (l : List Ev) :
    (badBatchingProgram M bytecode).after ((cellsBeforeChallenge cs).map Ev.read ++ l) =
      (badAfterChildren bytecode cs).after l := by
  rw [cellsBeforeChallenge, List.map_append, List.append_assoc]
  exact (VerifierProgram.after_bind_append _ (after_readCount hM hn) _).trans
    (VerifierProgram.after_bind_append _ (after_readChildren hs) l)

theorem movesOK_badRounds : ∀ (k : ℕ) (claim : E),
    MovesOK (· ≤ 64) False (badRoundsProgram claim k)
  | 0, _ => trivial
  | k + 1, _ => MovesOK.seq MovesOK.readE fun _ ↦ MovesOK.seq MovesOK.readE fun _ ↦
      MovesOK.seq MovesOK.sampleE fun _ ↦ MovesOK.seq (movesOK_badRounds k _) fun _ ↦ trivial

open Classical in
theorem movesOK_badAfterChildren (bytecode : List K) (cs : List ChildClaims) :
    MovesOK (· ≤ 64) False (badAfterChildren bytecode cs) := by
  unfold badAfterChildren
  refine MovesOK.seq MovesOK.sampleE fun _ ↦ ?_
  refine MovesOK.seq (movesOK_badRounds _ _) fun _ ↦ ?_
  exact MovesOK.seq (MovesOK.require _) fun _ ↦ trivial

/-! ## The certificate -/

/-- **A shaped prefix**: fewer than `M` children of the bytecode's shapes. -/
structure ShapedPre (M : ℕ) (bytecode : List K) where
  /-- The children. -/
  cs : List ChildClaims
  /-- Fewer than `M`. -/
  lt : cs.length < M
  /-- They have the bytecode's shapes. -/
  shaped : ∀ c ∈ cs, ChildHasBytecodeShape bytecode c

namespace ShapedPre

variable {M : ℕ} {bytecode : List K}

/-- The history of a prefix: the count's and the children's cells read. -/
def hist (p : ShapedPre M bytecode) : List Ev := (cellsBeforeChallenge p.cs).map Ev.read

/-- The certificate after a prefix's children: `badRestSpec`'s. -/
noncomputable def cert (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length)
    (p : ShapedPre M bytecode) : Cert (badAfterChildren bytecode p.cs) :=
  (badRestSpec hb p.lt p.shaped).toCertOfLead

theorem after_hist (hM : M ≤ 2 ^ 64 - 1) (p : ShapedPre M bytecode) :
    (badBatchingProgram M bytecode).after p.hist = some (badAfterChildren bytecode p.cs) := by
  rw [hist, ← List.append_nil (List.map _ _), after_badBatching hM p.lt p.shaped]
  simp [VerifierProgram.after]

theorem commits_hist (p : ShapedPre M bytecode) : commits p.hist = [] := commits_map_read _

theorem grindBits_hist (p : ShapedPre M bytecode) (h' : List Ev) :
    grindBits (p.hist ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

/-- **Prefixes are prefix-free**: two prefixes on one history are one prefix. -/
theorem hist_inj (hM : M ≤ 2 ^ 64 - 1) {p q : ShapedPre M bytecode} {h' h'' : List Ev}
    (he : p.hist ++ h' = q.hist ++ h'') : p = q ∧ h' = h'' := by
  simp only [hist, cellsBeforeChallenge, headCells_eq, List.map_cons, List.cons_append,
    List.nil_append, List.cons.injEq, Ev.read.injEq] at he
  obtain ⟨h0, -, -, -, he⟩ := he
  have hl : p.cs.length = q.cs.length := by
    have := congrArg (childCountOfGeneratorPower M) h0
    rwa [countOf_gpow hM p.lt, countOf_gpow hM q.lt, Option.some.injEq] at this
  obtain ⟨e1, e2⟩ := List.append_inj he (by
    simp only [List.length_map, length_flatMap_childCells p.shaped,
      length_flatMap_childCells q.shaped, hl])
  have hcs := eq_of_flatMap_childCells p.shaped q.shaped
    (List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) e1)
  refine ⟨?_, e2⟩
  cases p
  cases q
  subst hcs
  rfl

end ShapedPre

variable {M : ℕ} {bytecode : List K}

/-- **Doom of the program**: past a prefix, the doom of its certificate on the rest. -/
def badD (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length) (h : List Ev) : Prop :=
  ∃ (p : ShapedPre M bytecode) (h' : List Ev), h = p.hist ++ h' ∧ (p.cert hb).D h'

open Classical in
/-- The escape bound: the certificate's past a prefix, `0` elsewhere. -/
noncomputable def badCertε (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length)
    (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ (p : ShapedPre M bytecode) (h' : List Ev), h = p.hist ++ h' then
    (hx.choose.cert hb).ε hx.choose_spec.choose
  else 0

section Cert

variable (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length)

theorem badD_iff (hM : M ≤ 2 ^ 64 - 1) (p : ShapedPre M bytecode) (h' : List Ev) :
    badD (M := M) hb (p.hist ++ h') ↔ (p.cert hb).D h' := by
  constructor
  · rintro ⟨q, h'', he, hD⟩
    obtain ⟨rfl, rfl⟩ := ShapedPre.hist_inj hM he
    exact hD
  · intro hD
    exact ⟨p, h', rfl, hD⟩

theorem badCertε_eq (hM : M ≤ 2 ^ 64 - 1) (p : ShapedPre M bytecode) (h' : List Ev) :
    badCertε (M := M) hb (p.hist ++ h') = (p.cert hb).ε h' := by
  have key : ∀ (q : ShapedPre M bytecode) (h'' : List Ev), p.hist ++ h' = q.hist ++ h'' →
      (q.cert hb).ε h'' = (p.cert hb).ε h' := by
    intro q h'' he
    obtain ⟨rfl, rfl⟩ := ShapedPre.hist_inj hM he
    rfl
  unfold badCertε
  split
  · rename_i hx
    exact key _ _ hx.choose_spec.choose_spec
  · rename_i hx
    exact absurd ⟨p, h', rfl⟩ hx

/-- **The certificate of the program that accepts on a bad batching challenge.** -/
noncomputable def badCert (hM : M ≤ 2 ^ 64 - 1) : Cert (badBatchingProgram M bytecode) where
  D := badD (M := M) hb
  ε := badCertε (M := M) hb
  read := by
    intro h k e hr ha hD
    obtain ⟨p, h', rfl, hDp⟩ := hD
    have hap := p.after_hist hM
    rw [List.append_assoc, badD_iff hb hM]
    exact (p.cert hb).read e (reachable_drop hap p.commits_hist hr h' rfl)
      (by rwa [after_drop hap] at ha) hDp
  grind := by
    intro h b k hr ha hD
    obtain ⟨p, h', rfl, hDp⟩ := hD
    have hap := p.after_hist hM
    rw [List.append_assoc, badD_iff hb hM]
    exact (p.cert hb).grind (reachable_drop hap p.commits_hist hr h' rfl)
      (by rwa [after_drop hap] at ha) hDp
  commit := by
    intro h ht w k word hr ha hw hD
    obtain ⟨p, h', rfl, hDp⟩ := hD
    have hap := p.after_hist hM
    rw [List.append_assoc, badD_iff hb hM]
    exact (p.cert hb).commit word (reachable_drop hap p.commits_hist hr h' rfl)
      (by rwa [after_drop hap] at ha) hw hDp
  group := by
    intro h q hr hbd ha hq hD
    obtain ⟨p, h', rfl, hDp⟩ := hD
    have hap := p.after_hist hM
    rw [esc_drop (h₀ := p.hist) p.commits_hist (badD_iff hb hM p), badCertε_eq hb hM]
    exact (p.cert hb).group (reachable_drop hap p.commits_hist hr h' rfl)
      (boundary_drop hbd) (by rwa [after_drop hap] at ha) hq hDp
  final := by
    intro h hr ha hD
    obtain ⟨p, h', rfl, hDp⟩ := hD
    have hap := p.after_hist hM
    exact (p.cert hb).final (reachable_drop hap p.commits_hist hr h' rfl)
      (by rwa [after_drop hap] at ha) hDp

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
challenge, is at most `batchε M`. -/
theorem badCert_bound (hM : M ≤ 2 ^ 64 - 1) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (badCert hb hM).ε h ≤ batchε M := by
  by_cases hx : ∃ (p : ShapedPre M bytecode) (h' : List Ev), h = p.hist ++ h'
  · obtain ⟨p, h', rfl⟩ := hx
    show _ * badCertε hb _ ≤ _
    rw [badCertε_eq hb hM, p.grindBits_hist]
    by_cases hr : (badAfterChildren bytecode p.cs).Reachable h'
    · rw [min_eq_left ((movesOK_badAfterChildren bytecode p.cs).grindBits_le hr)]
      exact Spec.toCertOfLead_bound _ le_rfl h'
    · simp only [ShapedPre.cert, Spec.toCertOfLead, Spec.toCert_ε, hr, false_and, ↓reduceIte,
        mul_zero, zero_le]
  · show _ * badCertε hb _ ≤ _
    simp only [badCertε, hx, ↓reduceDIte, mul_zero, zero_le]

end Cert

/-! ## The seedings -/

/-- **The salted batching's seedings**: one per pair of a seed and a label digest, the permutation
of the seed's four words and the label digest's, with no hash step; the root is the empty
history. -/
def saltedBatchSeeds : Seeds (Digest × Digest) where
  seed x := ⟨[], fun _ ↦ seedInput x.1 x.2⟩
  root _ := []
  offs := []
  refs _ ds hds i hi := by
    have : ds.length = 0 := hds
    omega
  cap0 _ _ := capOf_seedInput _ _
  inj _ _ x x' _ _ _ _ he := by
    have h1 := congrArg laneDigest he
    have h2 := congrArg pdOf he
    simp only [laneDigest_seedInput, pdOf_seedInput] at h1 h2
    exact Prod.ext h1 h2

theorem rootOk_badBatching (M : ℕ) (bytecode : List K) :
    RootOk (badBatchingProgram M bytecode) [] :=
  ⟨VerifierProgram.Reachable.nil, trivial, rfl, rfl, rfl⟩

/-- **The proof's stream begins with fewer than `M` children of the bytecode's shapes.** -/
def ShapedStream (bytecode : List K) (M : ℕ) (π : Proof) : Prop :=
  ∃ cs : List ChildClaims, cs.length < M ∧ (∀ c ∈ cs, ChildHasBytecodeShape bytecode c) ∧
    cellsBeforeChallenge cs <+: π.stream

/-- **Shaped children doom an accepted run**: past their reads, no challenge has been bad. -/
theorem doomed_of_shaped (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length)
    (hM : M ≤ 2 ^ 64 - 1) {z : (Digest × Digest) × Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (saltedBatchSeeds.seed z.1)
      (nodeAt (badBatchingProgram M bytecode) (saltedBatchSeeds.root z.1)) z.2 = some true)
    (hf : ShapedStream bytecode M z.2) : Doomed (badCert hb hM) saltedBatchSeeds z c := by
  obtain ⟨cs, hlt, hs, hpre⟩ := hf
  let p : ShapedPre M bytecode := ⟨cs, hlt, hs⟩
  refine ⟨p.hist, ?_, Nat.zero_le _, ?_, ?_⟩
  · obtain ⟨seed, s, -, hxr⟩ := xrun_of_verify_from [] hv
    have ha : (badBatchingProgram M bytecode).after ((cellsBeforeChallenge cs).map Ev.read) =
        some (badAfterChildren bytecode cs) := p.after_hist hM
    have h := xrun_reads _ _ _ _ _ [] ha hpre hxr
    rw [List.nil_append] at h
    exact h
  · exact boundary_map_read (by simp [cellsBeforeChallenge, headCells_eq])
  · exact ⟨p, [], by rw [List.append_nil], (badRestSpec hb p.lt p.shaped).start_D [] rfl⟩

end
end Recursion.Salted

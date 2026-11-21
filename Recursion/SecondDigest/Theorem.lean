/-
  Recursion.SecondDigest.Theorem

  The certificate of the verifier with a second public digest: its bound, its doom after the
  stack's root, and an accepted proof without an extracted stack that holds both digests is doomed.
-/

module

public import Recursion.SecondDigest.Assemble
public import RecursionStatement.SecondDigest.Certificate

/-!
# The certificate of the verifier with a second public digest

The counterparts of leanVM's `LeanVM.Protocol.EndToEnd.Sound.Theorem` for `leanVmCert₂`:

* `leanVmCert₂_bound`: every escape bound of `leanVmCert₂`, discounted by the proof of work before
  its group, is at most `2^-128`.
* `leanVmSpec₂_D_commit`: after the stack's root, the certificate's doom is the root's
  postcondition `CommitPost₂`: no candidate that holds the second digest satisfies the relation.
* `doomed_of_not_extracted₂`: a proof accepted while the extractor `extractStack₂` finds no
  candidate that satisfies the relation for the first digest and holds the second has a doomed
  boundary prefix, the history up to the stack's root.
* `leanVmCertificate₂`: the statement `LeanVmCertificate₂` at `leanVmCert₂`.
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

variable (prog : LeanIsaProgram) (input : PublicInput₂)

/-! ## The doom bound -/

/-- Doom never holds at the empty history: the announced sizes are not at stake. -/
theorem leanVmSpec₂_D_nil : ¬ (leanVmSpec₂ prog input).D [] [] := by
  intro hD
  rw [leanVmSpec₂, Spec.congr_D] at hD
  have hs : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).retSplit [] = none :=
    retSplit_eq_none_of_after rfl (verifyExecution₂_ne_ret _ _ _)
  have h1 : (veSpec₂ prog input).D [] [] := (Spec.bindD_none hs).1 hD
  have hs' : (readAnnouncedSizes (bytecodeWords prog)).retSplit [] = none :=
    retSplit_eq_none_of_after rfl (readSizes_ne_ret _)
  exact (Spec.bindD_none hs').1 h1

/-- **The certificate's bound**: every escape bound of `leanVmCert₂`, discounted by the proof of
work before its group (`2^-min(b, 64)`), is at most `2^-128`. -/
theorem leanVmCert₂_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (leanVmCert₂ prog input).ε h ≤ εLean := by
  by_cases hr : (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
      (publicInputDigest input.second)).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable₂ _ _ _ hr)]
    exact Spec.toCert_bound _ (fun hD ↦ absurd hD (leanVmSpec₂_D_nil prog input)) h
  · simp only [leanVmCert₂, Spec.toCert_ε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

/-! ## The doom after the stack's root -/

/-- The doom of `verify_execution` with a second public digest after the announced sizes, at good
sizes, right after the stack's root: the root's postcondition. -/
theorem realSpec₂_D {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) {l₁ : List Ev} {e : Ev}
    (hce : (commitStack (verifierLayout prog s).stackLog ρ).after [e] = some (.ret ()))
    (hpost : CommitPost₂ prog input (verifierLayout prog s, ρ) () (l₁ ++ [e])) :
    (realSpec₂ input hw hlb).D l₁ [e] := by
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2 ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hw
    exact (commitSpec_D _ _ hc l₁ e).2 hpost
  · exact (restSpec₂ input hw hlb).start_D _ hpost

/-- **After the stack's root, the certificate's doom is the root's postcondition**: along a
history where `readAnnouncedSizes` returned a good value `a` and the root was committed by `e`, the
doom holds if no candidate of the root that holds the second digest satisfies the relation and the
stack's is the only commitment. -/
theorem leanVmSpec₂_D_commit {l₁ : List Ev} {a : Verifier.Layout × ℕ}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a)) {s : Sizes}
    (hg : Good prog a s) {e : Ev}
    (hce : (commitStack a.1.stackLog a.2).after [e] = some (.ret ()))
    (hpost : CommitPost₂ prog input a () (l₁ ++ [e])) :
    (leanVmSpec₂ prog input).D [] (l₁ ++ [e]) := by
  obtain ⟨lay, ρ⟩ := a
  have hve : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).after (l₁ ++ [e]) =
      some ((verifyBusBalance computedBytecodeValue lay).bind fun bus ↦
        (tablePhaseClaims lay bus).bind fun cl ↦
        (publicInputPhase₂ lay (publicInputDigest input.first)
          (publicInputDigest input.second)).bind fun pc ↦
        (keccakPhaseClaims lay (cl ++ pc)).bind fun r ↦
        (ringSwitch r.2.1 r.2.2).bind fun y ↦ verifyStackedOpening lay.stackLog ρ
          (ringSwitchClaim lay y.1 y.2 :: r.1.map (·.stackClaim lay))) := by
    rw [verifyExecution₂_eq, VerifierProgram.after_bind_append _ hl₁]
    exact VerifierProgram.after_bind_append _ hce []
  have hs : (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)).retSplit (l₁ ++ [e]) =
      none := by
    refine retSplit_eq_none_of_after hve fun u h ↦ ?_
    obtain ⟨b, hb, -⟩ := bind_eq_ret_iff h
    exact verifyBusBalance_ne_ret _ _ hb
  rw [leanVmSpec₂, Spec.congr_D]
  refine (Spec.bindD_none hs).2 ?_
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ l₁ [e] hl₁) (List.cons_ne_nil _
      _)).2 ?_
  have hex : ∃ s, Good prog (lay, ρ) s := ⟨s, hg⟩
  have hlay : lay = verifierLayout prog hex.choose := hex.choose_spec.1
  simp only [bodySpec₂, hex, ↓reduceDIte, Spec.congr_D]
  refine realSpec₂_D prog input _ _ (by rw [← hlay]; exact hce) ?_
  rw [← hlay]
  exact hpost

/-! ## Accepted (leanVmVerifier without extraction) is doomed -/

/-- **Accepted, and the extractor finds no stack that holds both digests, is doomed**: the prefix
of the extracted history up to the stack's root is a boundary at which the certificate's doom
holds. -/
theorem doomed_of_not_extracted₂ {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (seedOf₂ prog input)
      (programOf₂ prog input) π = some true)
    (hne : ¬ Extracted₂ prog input c π) :
    DoomedRun (leanVmCert₂ prog input) (seedOf₂ prog input) π c := by
  set hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (seedOf₂ prog input)
    (programOf₂ prog input) π with hhist
  obtain ⟨hafter, hws⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  rw [← hhist] at hafter hws
  rw [programOf₂, leanVmProgram₂_eq] at hafter
  -- The run: the announced sizes, the root, the rest.
  obtain ⟨u, m, m', hm, hve, -⟩ := after_bind_ret hafter
  rw [verifyExecution₂_eq] at hve
  obtain ⟨a, l₁, r, rfl, hl₁, hbody⟩ := after_bind_ret hve
  obtain ⟨v, r₁, r₂, rfl, hce, -⟩ := after_bind_ret hbody
  obtain ⟨level, rest, W, hc, rfl⟩ := commitStack_after_ret hce
  set e := Ev.commit (levelShape a.1.stackLog level (2 ^ level.fold)).1
    (levelShape a.1.stackLog level (2 ^ level.fold)).2 W with he
  have hpre : l₁ ++ [e] <+: hist := by
    rw [hm]
    exact ⟨r₂ ++ m', by simp⟩
  obtain ⟨s, hg⟩ := good_of_readSizes prog hl₁
  obtain ⟨s', -, -, -, hreads⟩ := readSizes_ret_sizes prog hl₁
  -- The root's shape.
  have hcomm : commits (l₁ ++ [e]) = [((levelShape a.1.stackLog level (2 ^ level.fold)).1,
      (levelShape a.1.stackLog level (2 ^ level.fold)).2, W)] := by
    rw [hreads]; exact commits_reads_commit _ _ _ _
  obtain ⟨q₀, rest', hc', -⟩ := Whir.Complete.exists_ladder hg.2.2.1
  rw [hc] at hc'
  simp only [Option.some.injEq, List.cons.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  obtain ⟨-, -, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hg.2.2.1 hc
  have hshape : StackShape a.1.stackLog a.2 (l₁ ++ [e]) := by
    have hmem : e ∈ hist := by rw [hm]; simp
    have hWs : PartShaped (2 ^ laneBits) W := by rw [he] at hmem; exact hws _ _ W hmem
    refine ⟨by rw [hcomm]; rfl, W, ?_, hWs⟩
    rw [hcomm]
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, levelShape, wdOf,
      ↓reduceIte, and_true]
    simp only [code₀, hκ, hR]
  -- The first word.
  have hfw : firstWord (l₁ ++ [e]) = some W := by
    simp [firstWord, hcomm]
  -- No candidate that holds the second digest satisfies the relation.
  have hdoom : CommitDoom₂ prog input thrOf a (l₁ ++ [e]) := by
    refine ⟨s, W, hg.1, hfw, fun q hq hsec hM ↦ hne ?_⟩
    have hann : announced prog hist = some (s, a.2) :=
      announced_eq prog ((List.prefix_append l₁ [e]).trans hpre) hl₁ hg.1
    have hfw' : firstWord hist = some W := by
      rw [hm]
      have := firstWord_append hfw (r₂ ++ m')
      simpa [he] using this
    have hq' : ∃ q ∈ Candidates (leanIsaμ prog s) a.2 (thrOf (leanIsaμ prog s) a.2) W,
        M3Holds (leanIsaInstance prog s) input.first q ∧
          StackHoldsSecondDigest prog s input.second q := ⟨q, hq, hM, hsec⟩
    refine ⟨s, hq'.choose, ?_, hg.2.1, hq'.choose_spec.2.1, hq'.choose_spec.2.2⟩
    simp only [extractStack₂, ← hhist, hann, hfw', hq', ↓reduceDIte]
  exact ⟨l₁ ++ [e], hpre, by simp [Boundary, he], (leanVmSpec₂_D_commit prog input hl₁ hg
    (by cases v; exact hce) ⟨hdoom, hshape⟩)⟩

/-! ## The statement -/

/-- **The certificate of the verifier with a second public digest**: `LeanVmCertificate₂` at
`leanVmCert₂`. -/
theorem leanVmCertificate₂ : LeanVmCertificate₂ := fun prog input ↦
  ⟨leanVmCert₂ prog input, leanVmCert₂_bound prog input,
    fun _ _ hv hne ↦ doomed_of_not_extracted₂ prog input hv hne⟩

end
end Recursion.SecondDigest

/-
  Recursion.Density.Nest

  The executable doom after the announced sizes, with a source of candidates and a tail: a
  conjunction over the first word's candidates, or such a conjunction and the tail.
-/

module

public import Recursion.Density.FrontKeccak
public import Recursion.Doom.Pub
public import Recursion.Doom.Ring

/-!
# The doom after the announced sizes

The doom `leanVmWith deployedSegments cands tail` is indexed by
`o = (cands, tail) : SourceTail prog`; at sizes `s` and rate `ρ` it reads the candidates
`o.1 s ρ W` of the first word `W`.

* `TailAtM s ρ p d h₀ l m`: the first `m` events of `l` run `p` up to the WHIR opening after the
  stacked opening's batching challenge, with a multilinear ring claim, and at every point whose
  first `m` local events are alike, `d o` is a conjunction over the candidates and `o`'s tail on
  the rest.
* `SplitD s ρ p d`: at every point, `d` is a conjunction over the candidates (`FormAt`) or is
  `TailAtM` for some `m`.

The nest of the doom from the stacked opening to the stack's root has this form, phase by phase:
`splitD_stacked`, `splitD_ringPart`, `splitD_keccakPart`, `splitD_pubPart`, `splitD_restPub`,
`splitD_rest`, and `splitD_real` (where the opening's prefix holds the stack's root).

The program lemmas: `reach_after` (a run after a prefix is a run of the program the prefix leads
to), `after_ne_none_of_reach`, `after_bind_const_ret`, `reach_of_reach_bind_const`,
`commitStack_reach`.
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa Recursion.Doom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-! ## Programs -/

section Programs

variable {α : Type}

/-- **A run after a prefix is a run of the program the prefix leads to.** -/
theorem reach_after {P : VerifierProgram α} {h₀ L : List Ev} (hL : P.Reach h₀ L) :
    ∀ {l₁ l₂ : List Ev} {Q : VerifierProgram α}, L = l₁ ++ l₂ → P.after l₁ = some Q →
      Q.Reach (h₀ ++ l₁) l₂ := by
  induction hL with
  | nil =>
    intro l₁ l₂ Q he _
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
    exact .nil
  | @read l k x _ ha ih =>
    intro l₁ l₂ Q he hQ
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨L', e, rfl⟩
    · exact .nil
    · simp only [List.concat_eq_append] at he ⊢
      rw [← List.append_assoc] at he
      obtain ⟨hl, he'⟩ := List.append_inj' he rfl
      obtain rfl := (List.singleton_inj.1 he').symm
      refine .read (k := k) x (ih hl hQ) ?_
      rw [← ha, hl, VerifierProgram.after_append, hQ, Option.bind_some]
  | @sample l k c _ ha ih =>
    intro l₁ l₂ Q he hQ
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨L', e, rfl⟩
    · exact .nil
    · simp only [List.concat_eq_append] at he ⊢
      rw [← List.append_assoc] at he
      obtain ⟨hl, he'⟩ := List.append_inj' he rfl
      obtain rfl := (List.singleton_inj.1 he').symm
      refine .sample (k := k) c (ih hl hQ) ?_
      rw [← ha, hl, VerifierProgram.after_append, hQ, Option.bind_some]
  | @grind l b k _ ha ih =>
    intro l₁ l₂ Q he hQ
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨L', e, rfl⟩
    · exact .nil
    · simp only [List.concat_eq_append] at he ⊢
      rw [← List.append_assoc] at he
      obtain ⟨hl, he'⟩ := List.append_inj' he rfl
      obtain rfl := (List.singleton_inj.1 he').symm
      refine .grind (k := k) (ih hl hQ) ?_
      rw [← ha, hl, VerifierProgram.after_append, hQ, Option.bind_some]
  | @commit l ht w k word _ ha hw ih =>
    intro l₁ l₂ Q he hQ
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨L', e, rfl⟩
    · exact .nil
    · simp only [List.concat_eq_append] at he ⊢
      rw [← List.append_assoc] at he
      obtain ⟨hl, he'⟩ := List.append_inj' he rfl
      obtain rfl := (List.singleton_inj.1 he').symm
      refine .commit (k := k) word (ih hl hQ) ?_ hw
      rw [← ha, hl, VerifierProgram.after_append, hQ, Option.bind_some]
  | @query l i ps k rows _ ha hans ih =>
    intro l₁ l₂ Q he hQ
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨L', e, rfl⟩
    · exact .nil
    · simp only [List.concat_eq_append] at he ⊢
      rw [← List.append_assoc] at he
      obtain ⟨hl, he'⟩ := List.append_inj' he rfl
      obtain rfl := (List.singleton_inj.1 he').symm
      refine .query (i := i) (ps := ps) (k := k) (ih hl hQ) ?_ ?_
      · rw [← ha, hl, VerifierProgram.after_append, hQ, Option.bind_some]
      · rw [List.append_assoc, ← hl]
        exact hans

/-- **A run is followed by its program.** -/
theorem after_ne_none_of_reach {P : VerifierProgram α} {h₀ L : List Ev} (hL : P.Reach h₀ L) :
    P.after L ≠ none := by
  induction hL with
  | nil => simp [VerifierProgram.after]
  | read x _ ha _ =>
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  | sample c _ ha _ =>
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  | grind _ ha _ =>
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  | commit word _ ha _ _ =>
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  | query _ ha _ _ =>
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]

/-- **A program followed by a constant return**, after a history. -/
theorem after_bind_const_ret {β : Type} (b : β) :
    ∀ (q : VerifierProgram α) (l : List Ev),
      (q.bind fun _ ↦ VerifierProgram.ret b).after l =
        (q.after l).map (·.bind fun _ ↦ VerifierProgram.ret b)
  | _, [] => by simp [VerifierProgram.after]
  | q, e :: es => by
    cases q <;> cases e <;>
      simp only [VerifierProgram.bind, VerifierProgram.after, Option.map_none] <;>
      first
      | exact after_bind_const_ret b _ es
      | (split <;> simp only [after_bind_const_ret b _ es, Option.map_none])

/-- **A run of a program followed by a constant return is a run of the program.** -/
theorem reach_of_reach_bind_const {β : Type} {b : β} {q : VerifierProgram α} {h₀ l : List Ev}
    (hl : (q.bind fun _ ↦ VerifierProgram.ret b).Reach h₀ l) : q.Reach h₀ l := by
  rcases hs : q.retSplit l with _ | ⟨a, l₁, l₂⟩
  · exact VerifierProgram.reach_of_reach_bind hl hs
  · obtain ⟨h1, h2⟩ := VerifierProgram.reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨rfl, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    rw [reach_ret h2, List.append_nil]
    exact h1

/-- **The runs of the stack's root**: none, or one commitment. -/
theorem commitStack_reach {μ R : ℕ} {h₀ l : List Ev} (hl : (commitStack μ R).Reach h₀ l) :
    l = [] ∨ ∃ ht w W, l = [Ev.commit ht w W] := by
  unfold commitStack at hl
  rcases hc : Whir.ladder μ R with _ | ⟨_ | ⟨level, rest⟩⟩ <;>
    simp only [hc, Verifier.liftOption, VerifierProgram.bind_eq, VerifierProgram.ret_bind] at hl
  · exact .inl (reach_fail hl)
  · exact .inl (reach_fail hl)
  · rcases reach_readCommitment hl with h | ⟨W, -, h⟩
    · exact .inl h
    · exact .inr ⟨_, _, W, h⟩

end Programs

/-! ## The doom with a source and a tail -/

variable (prog : LeanIsaProgram)

/-- **A source of candidates and a tail.** -/
abbrev SourceTail : Type := CandSource prog × DoomTail prog

/-- The candidates the source of `o` gives at sizes `s` and rate `ρ`. -/
abbrev rdAt (s : Sizes) (ρ : ℕ) :
    SourceTail prog → Word → List (Column (verifierLayout prog s).stackLog) :=
  fun o ↦ o.1 s ρ

/-- **The WHIR opening after the batching challenge `ρ'`** of the stacked opening of the claims
`cl` and ring switching's value `y`. -/
abbrev whirAt (s : Sizes) (ρ : ℕ) (cl : List ColumnClaim) (y : E × (List E → E)) (ρ' : E) :
    VerifierProgram Unit :=
  verifyWhirT (verifierLayout prog s).stackLog ρ (batchedT (stackClaims prog s cl y) ρ')
    (batchedW (stackClaims prog s cl y) ρ')

/-- **The doom is a conjunction over the candidates, then the tail**, past the first `m` local
events, which run `p` up to the WHIR opening. -/
def TailAtM (s : Sizes) (ρ : ℕ) (p : VerifierProgram Unit)
    (d : SourceTail prog → List Ev → List Ev → Bool) (h₀ l : List Ev) (m : ℕ) : Prop :=
  m < l.length ∧ ∃ (cl : List ColumnClaim) (y : E × (List E → E)) (ρ' : E) (b : Bool)
    (f : Column (verifierLayout prog s).stackLog → Bool),
    p.after (l.take m) = some (whirAt prog s ρ cl y ρ') ∧
    IsMultilinearFn (verifierLayout prog s).stackLog
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2).1 ∧
    ∀ (o : SourceTail prog) (h₀' l' r : List Ev) (W : Word), SameH h₀ h₀' →
      SameH (l.take m) (l'.take m) → m < l'.length → firstWord (h₀' ++ l' ++ r) = some W →
      d o h₀' l' = ((b && (o.1 s ρ W).all f) && o.2 s ρ cl y ρ' (h₀' ++ l'.take m) (l'.drop m))

/-- **At every point, a conjunction over the candidates, or that and the tail.** -/
def SplitD (s : Sizes) (ρ : ℕ) (p : VerifierProgram Unit)
    (d : SourceTail prog → List Ev → List Ev → Bool) : Prop :=
  ∀ h₀ l, FormAt (rdAt prog s ρ) d h₀ l ∨ ∃ m, TailAtM prog s ρ p d h₀ l m

/-- `SplitD` on non-empty local histories. -/
def SplitNe (s : Sizes) (ρ : ℕ) (p : VerifierProgram Unit)
    (d : SourceTail prog → List Ev → List Ev → Bool) : Prop :=
  ∀ h₀ l, l ≠ [] → FormAt (rdAt prog s ρ) d h₀ l ∨ ∃ m, TailAtM prog s ρ p d h₀ l m

variable {prog} {s : Sizes} {ρ : ℕ}

theorem SplitD.ne {p : VerifierProgram Unit} {d : SourceTail prog → List Ev → List Ev → Bool}
    (h : SplitD prog s ρ p d) : SplitNe prog s ρ p d :=
  fun h₀ l _ ↦ h h₀ l

theorem splitD_congr {p p' : VerifierProgram Unit} (hp : p = p')
    {d : SourceTail prog → List Ev → List Ev → Bool} (h : SplitD prog s ρ p d) :
    SplitD prog s ρ p' d := by
  subst hp
  exact h

theorem splitD_ite_false {c : Prop} [Decidable c] {p : VerifierProgram Unit}
    {d : SourceTail prog → List Ev → List Ev → Bool} (h : SplitD prog s ρ p d) :
    SplitD prog s ρ p fun o ↦ if c then d o else fun _ _ ↦ false := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using h
  · simp only [hc, ↓reduceIte]
    exact fun h₀ l ↦ .inl (formD_false h₀ l)

theorem take_add_of_append {l₁ l₂ : List Ev} (m : ℕ) :
    (l₁ ++ l₂).take (l₁.length + m) = l₁ ++ l₂.take m := by
  simp [List.take_append]

/-- **`bindB` with the tail after the return.** -/
theorem tailAtM_bindB_cons {α : Type} {p : VerifierProgram α} {q : α → VerifierProgram Unit}
    {dS : SourceTail prog → List Ev → List Ev → Bool}
    {dF : α → SourceTail prog → List Ev → List Ev → Bool} {h₀ l : List Ev} {a : α}
    {l₁ l₂ : List Ev} {m : ℕ} (hs : p.retSplit l = some (a, l₁, l₂))
    (ht : TailAtM prog s ρ (q a) (dF a) (h₀ ++ l₁) l₂ m) :
    TailAtM prog s ρ (p.bind q) (fun o ↦ bindB p (dS o) fun a ↦ dF a o) h₀ l (l₁.length + m) := by
  obtain ⟨rfl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
  obtain ⟨hm, cl, y, ρ', b, f, hafter, hml, H⟩ := ht
  refine ⟨by simp; omega, cl, y, ρ', b, f, ?_, hml, ?_⟩
  · rw [take_add_of_append, VerifierProgram.after_bind_append _ ha]
    exact hafter
  · intro o h₀' l' r W h0 hl hlen hW
    rw [take_add_of_append] at hl
    obtain ⟨h1, h2, -⟩ := hl.split
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at *
    have ha' : p.after (l'.take l₁.length) = some (.ret a) := by
      rw [← after_sameH h1]
      exact ha
    have hs' : p.retSplit l' = some (a, l'.take l₁.length, l'.drop l₁.length) :=
      VerifierProgram.retSplit_eq_some_iff.2 ⟨(List.take_append_drop _ _).symm, ha'⟩
    have hne : (l'.drop l₁.length).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
      simp only [List.length_drop]
      omega
    simp only [bindB, hs', hne, Bool.false_eq_true, ↓reduceIte]
    rw [H o _ _ r W (h0.append h1) (by rwa [Nat.add_sub_cancel_left] at h2)
      (by simp only [List.length_drop]; omega) (by
        rw [← List.take_append_drop l₁.length l'] at hW
        simpa only [List.append_assoc] using hW),
      List.append_assoc, ← List.take_add, List.drop_drop]

/-- **`bindB`**, the continuation of `SplitNe` form at the values `p` returns. -/
theorem splitD_bindB {α : Type} (p : VerifierProgram α) (q : α → VerifierProgram Unit)
    {dS : SourceTail prog → List Ev → List Ev → Bool}
    {dF : α → SourceTail prog → List Ev → List Ev → Bool} (hS : FormD (rdAt prog s ρ) dS)
    (hF : ∀ a l₁, p.after l₁ = some (.ret a) → SplitNe prog s ρ (q a) (dF a)) :
    SplitD prog s ρ (p.bind q) fun o ↦ bindB p (dS o) fun a ↦ dF a o := by
  intro h₀ l
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · exact .inl (formAt_bindB_none hs (hS h₀ l))
  · by_cases hl₂ : l₂ = []
    · subst hl₂
      exact .inl (formAt_bindB_nil hs (hS h₀ l₁))
    · obtain ⟨-, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
      rcases hF a l₁ ha (h₀ ++ l₁) l₂ hl₂ with hf | ⟨m, ht⟩
      · exact .inl (formAt_bindB_cons hs hl₂ hf)
      · exact .inr ⟨_, tailAtM_bindB_cons hs ht⟩

/-- **A history predicate at the start, then a doom.** -/
theorem splitD_andH {p : VerifierProgram Unit} {g : SourceTail prog → List Ev → Bool}
    {d : SourceTail prog → List Ev → List Ev → Bool} (hg : FormH (rdAt prog s ρ) g)
    (hd : SplitD prog s ρ p d) : SplitD prog s ρ p fun o h₀ l ↦ g o h₀ && d o h₀ l := by
  intro h₀ l
  rcases hd h₀ l with hf | ⟨m, hm, cl, y, ρ', b, f, hafter, hml, H⟩
  · exact .inl (formAt_andH hg hf)
  · obtain ⟨b₁, f₁, H₁⟩ := hg h₀
    refine .inr ⟨m, hm, cl, y, ρ', b₁ && b, fun q ↦ f₁ q && f q, hafter, hml,
      fun o h₀' l' r W h0 hl hlen hW ↦ ?_⟩
    dsimp only
    rw [H₁ o h₀' (l' ++ r) W h0 (by rwa [← List.append_assoc]), H o h₀' l' r W h0 hl hlen hW,
      ← Bool.and_assoc, and_all_and]

theorem splitD_stackShape {p : VerifierProgram Unit}
    {d : SourceTail prog → List Ev → List Ev → Bool}
    (μ R : ℕ) (hd : SplitD prog s ρ p d) :
    SplitD prog s ρ p fun o ↦ frameB (stackShapeB μ R) (d o) :=
  splitD_andH (g := fun _ ↦ stackShapeB μ R) (formH_stackShapeB μ R) hd

/-! ## The nest -/

variable (prog s ρ) (input : PublicInput)

/-- The stacked opening's doom at the claims `cl` and ring switching's value `y`, from the source
and with the tail of `o`. -/
abbrev stackedAt (o : SourceTail prog) (cl : List ColumnClaim) (y : E × (List E → E)) :
    List Ev → List Ev → Bool :=
  stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (o.1 s ρ) (o.2 s ρ cl y)

/-- What follows the public input, from the source and with the tail of `o`. -/
abbrev keccakAt (o : SourceTail prog) (cl : List ColumnClaim) : List Ev → List Ev → Bool :=
  keccakPartB deployedSegments prog s ρ (firstCandsWith (o.1 s ρ)) (stackedAt prog s ρ o) cl

theorem tailAtM_base {cl : List ColumnClaim} {y : E × (List E → E)} {ρ' : E}
    (hm : IsMultilinearFn (verifierLayout prog s).stackLog
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2).1) {h₀ l : List Ev} (hl : l ≠ []) :
    TailAtM prog s ρ (whirAt prog s ρ cl y ρ') (fun o ↦ o.2 s ρ cl y ρ') h₀ l 0 := by
  refine ⟨List.length_pos_iff.2 hl, cl, y, ρ', true, fun _ ↦ true,
    by simp [VerifierProgram.after], hm,
    fun o h₀' l' r W _ _ _ _ ↦ ?_⟩
  simp

/-- **The stacked opening.** -/
theorem splitD_stacked (cl : List ColumnClaim) (y : E × (List E → E))
    (hm : IsMultilinearFn (verifierLayout prog s).stackLog
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2).1) :
    SplitD prog s ρ
      (verifyStackedOpening (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y))
      fun o ↦ stackedAt prog s ρ o cl y := by
  refine splitD_congr (LeanVM.Protocol.Whir.Sound.verifyStackedOpening_eq _ _ _).symm ?_
  unfold stackedAt stackedWithB
  exact splitD_bindB _ (fun ρ' ↦ whirAt prog s ρ cl y ρ')
    (formD_sampleB fun _ ↦ formH_whirPreWithB _ _ _)
    fun _ _ _ _ _ hl ↦ .inr ⟨0, tailAtM_base prog s ρ hm hl⟩

/-- **Ring switching, then the stacked opening.** -/
theorem splitD_ringPart (cl : List ColumnClaim) (pt sv : List E) :
    SplitD prog s ρ ((ringSwitch pt sv).bind fun y ↦
        verifyStackedOpening (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y))
      fun o ↦ ringPartB prog s ρ (firstCandsWith (o.1 s ρ)) (stackedAt prog s ρ o) cl pt sv := by
  unfold ringPartB
  exact splitD_bindB _ _ (formD_stackShape (formD_ringB prog s cl pt sv)) fun y l₁ ha ↦
    (splitD_stacked prog s ρ cl y (ringSwitch_ret_multilinear _ pt sv l₁ y ha)).ne

/-- **The Keccak reduction, ring switching and the stacked opening.** -/
theorem splitD_keccakPart (cl : List ColumnClaim) :
    SplitD prog s ρ (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      fun o ↦ keccakAt prog s ρ o cl := by
  unfold keccakAt keccakPartB
  exact splitD_bindB _ _ (formD_stackShape (formD_keccakPhaseKB deployedSegments prog s cl))
    fun r _ _ ↦
    (splitD_ite_false (splitD_ringPart prog s ρ r.1 r.2.1 r.2.2)).ne

/-- **The public input at a point, then the Keccak reduction.** -/
theorem splitD_pubPart (cl : List ColumnClaim) (p : List E) :
    SplitD prog s ρ (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ pubPartB deployedSegments prog s ρ (firstCandsWith (o.1 s ρ)) input cl p
        (keccakAt prog s ρ o) := by
  unfold pubPartB
  exact splitD_ite_false (splitD_bindB _ _ (formD_stackShape
    (formD_pubPhaseB deployedSegments prog s input cl p))
    fun pc _ _ ↦ (splitD_ite_false (splitD_keccakPart prog s ρ (cl ++ pc))).ne)

/-- **The public input at the table point, then the Keccak reduction.** -/
theorem splitD_restPub (cl : List ColumnClaim) :
    SplitD prog s ρ (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ restPubB deployedSegments prog s ρ (firstCandsWith (o.1 s ρ)) input cl
        (keccakAt prog s ρ o) := by
  unfold restPubB pubGuardB
  rcases pubPointOf cl with _ | p₀
  · exact fun h₀ l ↦ .inl (formD_false h₀ l)
  · dsimp only
    exact splitD_andH (formH_and (formH_and (formH_const _ fun _ _ _ ↦ rfl)
      (formH_pubPreB deployedSegments prog s cl input _)) (formH_stackShapeB _ _))
      (splitD_pubPart prog s ρ input cl _)

/-- **The bus phase and the table sumcheck, then the public input.** -/
theorem splitD_rest :
    SplitD prog s ρ ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
          pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      fun o ↦ restB deployedSegments prog input o.1 s ρ (keccakAt prog s ρ o) := by
  refine splitD_congr (VerifierProgram.bind_assoc _ _ _) ?_
  unfold restB
  exact splitD_bindB _ _ (formD_stackShape (formD_map (φ := fun q _ ↦ toI prog s q)
    (formD_busTableB deployedSegments prog s input))) fun cl _ _ ↦
    (splitD_ite_false (splitD_restPub prog s ρ input cl)).ne

/-- **The stack's root, then the rest**: the opening's prefix holds the stack's root. -/
theorem splitD_real :
    ∀ h₀ l, FormAt (rdAt prog s ρ)
      (fun o ↦ realB deployedSegments prog input o.1 s ρ (keccakAt prog s ρ o)) h₀ l ∨
      ∃ m, TailAtM prog s ρ (veBody (publicInputDigest input) (verifierLayout prog s) ρ)
        (fun o ↦ realB deployedSegments prog input o.1 s ρ (keccakAt prog s ρ o)) h₀ l m ∧
        (firstWord (l.take m)).isSome := by
  intro h₀ l
  have hS : FormD (rdAt prog s ρ) fun o ↦
      commitB deployedSegments prog input o.1 (verifierLayout prog s, ρ) :=
    formD_commitB deployedSegments prog input s ρ
  unfold realB
  rcases hs : (commitStack (verifierLayout prog s).stackLog ρ).retSplit l with _ | ⟨u, l₁, l₂⟩
  · exact .inl (formAt_bindB_none hs (hS h₀ l))
  · by_cases hl₂ : l₂ = []
    · subst hl₂
      exact .inl (formAt_bindB_nil hs (hS h₀ l₁))
    · obtain ⟨hl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
      rcases splitD_rest prog s ρ input (h₀ ++ l₁) l₂ with hf | ⟨m, ht⟩
      · exact .inl (formAt_bindB_cons hs hl₂ hf)
      · refine .inr ⟨_, tailAtM_bindB_cons hs ht, ?_⟩
        obtain ⟨level, rest, W, -, rfl⟩ := commitStack_after_ret ha
        rw [hl, take_add_of_append]
        simp [firstWord, commits]

end
end Recursion.Density

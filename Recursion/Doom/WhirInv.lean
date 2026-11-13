/-
  Recursion.Doom.WhirInv

  The WHIR invariants computed at the levels' certificates are leanVM's.
-/

module

public import RecursionStatement.Doom.WhirInv
public import Recursion.Doom.WhirList
public import Recursion.Doom.Pub
public import LeanVM.Protocol.Extraction.Params

/-!
# The WHIR invariants

`certThr_eq`: a certified code's threshold is `certThr`. For a level code `P` with the
certificate's variables, rate and threshold (`CertOf P c`), each computed invariant is leanVM's:
`violC_iff`, `oodSepC_iff`, `foldInvB_iff`, `foldMidB_iff`, `afterFoldB_iff`, `midCB_iff`,
`oodCB_iff`, `glueCB_iff`, `glueFinCB_iff`, and `tailInvB_iff`, `tailMidB_iff`, `whirPreB_iff`;
the shapes on partly shaped words.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir LeanVM.Protocol.Verifier

@[expose] public section

/-- **A certified code's threshold.** -/
theorem certThr_eq (c : Params.Cert) (h : c.OK) : (c.toCode h).thr = certThr c := by
  show ⌈ReedSolomon.HiddenDerivative.johnsonAgreement (2 ^ (c.κ + c.R)) (2 ^ c.κ - 1) c.eta *
    ((2 ^ (c.κ + c.R) : ℕ) : ℝ)⌉₊ = _
  unfold ReedSolomon.HiddenDerivative.johnsonAgreement ReedSolomon.HiddenDerivative.johnsonRhoMinus
    Params.Cert.eta certThr
  exact Extraction.ceil_johnson_eq _ _ _ (Nat.two_pow_pos _)

/-- A level code with a certificate's variables, rate and threshold. -/
structure CertOf (P : LevelCode) (c : Params.Cert) : Prop where
  κ : P.κ = c.κ
  R : P.R = c.R
  thr : P.thr = certThr c

theorem mem_allLists : ∀ (n : ℕ) (l : List E), l.length = n → l ∈ allLists n
  | 0, [], _ => List.mem_singleton_self _
  | n + 1, x :: l, h => by
    simp only [allLists, List.mem_flatMap, List.mem_map]
    exact ⟨l, mem_allLists n l (by simpa using h), x, mem_allE x, rfl⟩

theorem length_of_mem_allLists : ∀ (n : ℕ) (l : List E), l ∈ allLists n → l.length = n
  | 0, l, h => by simpa [allLists] using h
  | n + 1, l, h => by
    simp only [allLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨l', hl', x, -, rfl⟩ := h
    simp [length_of_mem_allLists n l' hl']

theorem isMultiaffineB_iff (n : ℕ) (Φ : List E → E) :
    isMultiaffineB n Φ = true ↔ IsMultiaffine n Φ := by
  simp only [isMultiaffineB, List.all_eq_true, List.mem_range, decide_eq_true_eq, IsMultiaffine]
  exact ⟨fun H l hl k hk X ↦ H l (mem_allLists n l hl) k hk X (mem_allE X),
    fun H l hl k hk X _ ↦ H l (length_of_mem_allLists n l hl) k hk X⟩

theorem gluedOKB_iff (μ : ℕ) (s : WhirStateT) : gluedOKB μ s = true ↔ GluedOK μ s := by
  simp only [gluedOKB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, isMultiaffineB_iff,
    GluedOK]

theorem quadOKB_iff (quad : List E) (σ : E) : quadOKB quad σ = true ↔ QuadOK quad σ := by
  unfold quadOKB QuadOK
  match quad with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp
  | [a, b, d] => simp

theorem foldsN_fin {n : ℕ} : ∀ (lf : List E) (O : ℕ → ℕ → E),
    foldsN lf (fun j (v : Fin n) ↦ O j v) = fun j (v : Fin n) ↦ foldsN lf O j v
  | [], _ => rfl
  | c :: lf, O => foldsN_fin lf (foldN c O)

theorem rowsOf_laneO0 {n : ℕ} (m i : ℕ) (cs : List (ℕ × ℕ × Word)) :
    Whir.Sound.rowsOf m (laneO i cs n) =
      fun u (x : Fin n) ↦ Whir.Sound.rowsOf m (laneOI i cs) u x := rfl

theorem rowsOf_laneO {n : ℕ} (m : ℕ) (lf : List E) (i : ℕ) (cs : List (ℕ × ℕ × Word)) :
    Whir.Sound.rowsOf m (foldsN lf (laneO i cs n)) =
      fun u (x : Fin n) ↦ Whir.Sound.rowsOf m (foldsN lf (laneOI i cs)) u x := by
  have : laneO i cs n = fun j (v : Fin n) ↦ laneOI i cs j v := rfl
  rw [this, foldsN_fin]
  rfl

/-- **`Viol`, decided** at a certificate's code. -/
theorem violC_iff {P : LevelCode} {c : Params.Cert} (hP : CertOf P c)
    (Λ : (n : ℕ) → Finset (Fin n)) {m : ℕ} (O : (Fin m → Bool) → ℕ → E) (Φ : List E → E) (σ : E) :
    violC c (Λ _) O Φ σ = true ↔ Viol P (Λ P.n) (fun u (x : Fin P.n) ↦ O u x) Φ σ := by
  obtain ⟨hκ, hR, ht⟩ := hP
  obtain ⟨κ, R, η, h64, hκ1, hR1, hη, hagr⟩ := P
  dsimp only at hκ hR
  subst hκ hR
  unfold violC
  rw [← ht]
  exact violB_iff ⟨c.κ, c.R, η, h64, hκ1, hR1, hη, hagr⟩ _ _ _ _

/-- **`OodSep`, decided** at a certificate's code. -/
theorem oodSepC_iff {P : LevelCode} {c : Params.Cert} (hP : CertOf P c)
    (Λ : (n : ℕ) → Finset (Fin n)) {m : ℕ} (Q : (Fin m → Bool) → ℕ → E) (z : List E) :
    oodSepC c (Λ _) Q z = true ↔ OodSep P (Λ P.n) (fun u (x : Fin P.n) ↦ Q u x) z := by
  obtain ⟨hκ, hR, ht⟩ := hP
  obtain ⟨κ, R, η, h64, hκ1, hR1, hη, hagr⟩ := P
  dsimp only at hκ hR
  subst hκ hR
  set P : LevelCode := ⟨c.κ, c.R, η, h64, hκ1, hR1, hη, hagr⟩
  unfold oodSepC
  rw [← ht]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', closeB, decide_eq_false_iff_not,
    decide_eq_true_eq, OodSep]
  constructor
  · intro H V hV V' hV' hne
    obtain ⟨g, rfl, hcl⟩ := (mem_iListOn_iff P _ _ V).1 hV
    obtain ⟨g', rfl, hcl'⟩ := (mem_iListOn_iff P _ _ V').1 hV'
    rw [decode_enc, decode_enc]
    rcases H g (mem_allMsgs g) g' (mem_allMsgs g') with ((h | h) | h) | h
    · exact absurd hcl h
    · exact absurd hcl' h
    · exact absurd (by rw [h]) hne
    · exact h
  · intro H g _ g' _
    by_cases hc : P.thr ≤
        (Λ P.n ∩ agreeSet (fun u (x : Fin P.n) ↦ Q u x) fun u ↦ enc P.κ P.R (g u)).card
    · by_cases hc' : P.thr ≤
          (Λ P.n ∩ agreeSet (fun u (x : Fin P.n) ↦ Q u x) fun u ↦ enc P.κ P.R (g' u)).card
      · by_cases hgg : g = g'
        · exact .inl (.inr hgg)
        · refine .inr ?_
          have := H _ ((mem_iListOn_iff P _ _ _).2 ⟨g, rfl, hc⟩) _
            ((mem_iListOn_iff P _ _ _).2 ⟨g', rfl, hc'⟩) fun he ↦ hgg (by
              have := congrArg (decode P) he
              rwa [decode_enc, decode_enc] at this)
          rwa [decode_enc, decode_enc] at this
      · exact .inl (.inl (.inr hc'))
    · exact .inl (.inl (.inl hc))

/-- **`ShapeOK`, decided** on a partly shaped commitment. -/
theorem shapeOKB_iff {i : ℕ} {P : LevelCode} {ℓ : ℕ} {cs : List (ℕ × ℕ × Word)}
    (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    shapeOKB i (P.κ + P.R) (wdOf i ℓ) cs = true ↔ ShapeOK i P ℓ cs := by
  unfold shapeOKB ShapeOK
  rcases hci : cs[i]? with _ | ⟨ht, wd, W⟩
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, rfl, rfl⟩
      exact ⟨hl, W, ⟨rfl, rfl, rfl⟩, hs _ (List.mem_of_getElem? hci)⟩
    · rintro ⟨hl, W', ⟨h1, h2, -⟩, -⟩
      exact ⟨hl, h1, h2⟩

section Inv

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {c c' : Params.Cert}
  (hP : CertOf P c) (hP' : CertOf P' c') {ℓ ℓ' pre : ℕ}

include hP

theorem foldInvB_iff (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) :
    foldInvB μ ℓ₀ w i c ℓ pre s lf cs = true ↔ FoldInv μ ℓ₀ w i P ℓ pre s lf cs := by
  simp only [foldInvB, FoldInv, Bool.and_eq_true, decide_eq_true_eq, gluedOKB_iff, quadOKB_iff,
    hP.κ, rowsOf_laneO, violC_iff hP (listedO i cs), and_assoc]

theorem foldMidB_iff (s : WhirStateT) (lf : List E) (ch : E) (cs : List (ℕ × ℕ × Word)) :
    foldMidB μ ℓ₀ w i c ℓ pre s lf ch cs = true ↔ FoldMid μ ℓ₀ w i P ℓ pre s lf ch cs := by
  simp only [foldMidB, FoldMid, Bool.and_eq_true, decide_eq_true_eq, gluedOKB_iff, hP.κ,
    rowsOf_laneO, violC_iff hP (listedO i cs), and_assoc]

theorem afterFoldB_iff (r : WhirStateT × List E) {cs : List (ℕ × ℕ × Word)}
    (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    afterFoldB μ ℓ₀ w i c ℓ pre r cs = true ↔ AfterFold μ ℓ₀ w i P ℓ pre r cs := by
  simp only [afterFoldB, AfterFold, Bool.and_eq_true, decide_eq_true_eq, foldInvB_iff hP,
    ← hP.κ, ← hP.R, shapeOKB_iff hs]

include hP'

theorem midCB_iff (r : WhirStateT × List E) {cs : List (ℕ × ℕ × Word)}
    (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    midCB μ ℓ₀ w i c c' ℓ ℓ' pre r cs = true ↔ MidC μ ℓ₀ w i P P' ℓ ℓ' pre r cs := by
  unfold midCB MidC
  rcases hl : cs.getLast? with _ | ⟨ht, wd, W⟩
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro cs₀ W' hcs
    rw [hcs, List.getLast?_append] at hl
    simp at hl
  · obtain ⟨cs₀, hcs⟩ : ∃ cs₀, cs = cs₀ ++ [(ht, wd, W)] :=
      ⟨cs.dropLast, (List.dropLast_append_getLast? _ hl).symm⟩
    subst hcs
    have hs₀ : ∀ x ∈ cs₀, PartShaped x.2.1 x.2.2 := fun x hx ↦ hs x (List.mem_append_left _ hx)
    simp only [List.dropLast_concat, Bool.and_eq_true, decide_eq_true_eq, afterFoldB_iff hP r hs₀,
      ← hP'.κ, ← hP'.R]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, haf⟩
      exact ⟨cs₀, W, rfl, hs _ (List.mem_append_right _ (List.mem_singleton_self _)), haf⟩
    · rintro ⟨cs₁, W', he, -, haf⟩
      obtain ⟨he1, he2⟩ := List.append_inj' he rfl
      subst he1
      obtain ⟨hh, -⟩ := List.cons.inj he2
      obtain ⟨h1, h2⟩ := Prod.mk.inj hh
      exact ⟨⟨h1, (Prod.mk.inj h2).1⟩, haf⟩

theorem oodCB_iff (r : WhirStateT × List E) (z : List E) {cs : List (ℕ × ℕ × Word)}
    (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    oodCB μ ℓ₀ w i c c' ℓ ℓ' pre r z cs = true ↔ OodC μ ℓ₀ w i P P' ℓ ℓ' pre r z cs := by
  simp only [oodCB, OodC, Bool.and_eq_true, decide_eq_true_eq, midCB_iff hP hP' r hs, ← hP.κ,
    rowsOf_laneO0, oodSepC_iff hP' (listedO (i + 1) cs), and_assoc]

theorem glueCB_iff (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) {cs : List (ℕ × ℕ × Word)}
    (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    glueCB μ ℓ₀ w i c c' ℓ ℓ' pre r z y hy g cs = true ↔
      GlueC μ ℓ₀ w i P P' ℓ ℓ' pre r z y hy g cs := by
  simp only [glueCB, GlueC, Bool.and_eq_true, quadOKB_iff, oodCB_iff hP hP' r z hs, rowsOf_laneO0,
    violC_iff hP' (listedO (i + 1) cs)]

omit hP' in
theorem glueFinCB_iff (r : WhirStateT × List E) (res : List E) (g : List ℕ × E × List (List K))
    {cs : List (ℕ × ℕ × Word)} (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    glueFinCB μ ℓ₀ w i c ℓ pre r res g cs = true ↔ GlueFinC μ ℓ₀ w i P ℓ pre r res g cs := by
  have haf := afterFoldB_iff (μ := μ) (ℓ₀ := ℓ₀) (w := w) (i := i) (ℓ := ℓ) (pre := pre) hP r hs
  cases P with
  | mk κ R η h64 hκ1 hR1 hη hagr =>
    have hκ : κ = c.κ := hP.κ
    subst hκ
    simp only [glueFinCB, GlueFinC, Bool.and_eq_true, decide_eq_true_eq, haf]

end Inv

theorem tailInvB_iff (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res τ : List E) (n : ℕ)
    (target : E) (quad : List E) :
    tailInvB ℓ₀ w s res τ n target quad = true ↔ TailInv ℓ₀ w s res τ n target quad := by
  simp only [tailInvB, TailInv, Bool.and_eq_true, decide_eq_true_eq, isMultiaffineB_iff,
    quadOKB_iff, and_assoc]

theorem tailMidB_iff (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res τ : List E) (n : ℕ)
    (ch : E) (quad : List E) :
    tailMidB ℓ₀ w s res τ n ch quad = true ↔ TailMid ℓ₀ w s res τ n ch quad := by
  simp only [tailMidB, TailMid, Bool.and_eq_true, decide_eq_true_eq, isMultiaffineB_iff, and_assoc]

/-- **`WhirPre`, decided** on partly shaped words, at the stack's level-0 code. -/
theorem whirPreB_iff {μ R : ℕ} (hw : Whir.Admissible μ R) {P₀ : LevelCode}
    (hκ : P₀.κ = μ - EndToEnd.laneBits) (hR : P₀.R = R) (hthr : P₀.thr = EndToEnd.Sound.thrOf μ R)
    (w : List E → E) (t : E) {cs : List (ℕ × ℕ × Word)} (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    whirPreB μ w R t cs = true ↔ WhirPre μ R P₀ w t cs := by
  have hwd : (2 ^ EndToEnd.laneBits : ℕ) = wdOf 0 EndToEnd.laneBits := by simp [wdOf]
  unfold whirPreB WhirPre
  rw [Bool.and_eq_true, show μ - EndToEnd.laneBits + R = P₀.κ + P₀.R by rw [hκ, hR], hwd,
    shapeOKB_iff hs, hthr]
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, mem_candList_thrOf hw]

end
end Recursion.Doom

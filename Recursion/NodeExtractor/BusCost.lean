/-
  Recursion.NodeExtractor.BusCost

  The price of the verifier's bus balance, compiled.
-/

module

public import Recursion.NodeExtractor.BusC
public import Recursion.NodeExtractor.RingCost
public import LeanVM.Cost.Bounds.TranscriptReplay
public import LeanVM.Cost.Bounds.Replay
public import LeanVM.Protocol.Verifier.Cost

/-!
# The price of the bus balance

Forms of bounded data (`TermsOk`: monomials of degree at most two in word-sized columns) and the
layout's bus blocks of bounded data (`BlockOk`):

* a term added, a form added at a weight, a block's form (`addTermC_cost`, `formAddScaledC_cost`,
  `blockFormC_cost`), a table's padding row and a padding weight (`paddingDC_cost`,
  `paddingWeightDC_cost`);
* one side of the leaf decomposition (`accumulateSideDC_cost`);
* **the bus balance** (`busPrice`, `busSC_cost`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable (P : MachineProgram)

/-! ## Forms -/

/-- **Terms of bounded data**: monomials of degree at most two in word-sized columns. -/
def TermsOk (terms : List (List ℕ × E)) : Prop :=
  ∀ t ∈ terms, t.1.length ≤ 2 ∧ ∀ i ∈ t.1, i < 2 ^ 64

theorem addTerm_length : ∀ (l : List (List ℕ × E)) (m : List ℕ) (c : E),
    (addTerm l m c).length ≤ l.length + 1
  | [], _, _ => by simp [addTerm]
  | (m', c') :: rest, m, c => by
    unfold addTerm
    split
    · simp
    · simp only [List.length_cons]; have := addTerm_length rest m c; omega

theorem addTerm_ok : ∀ (l : List (List ℕ × E)) (m : List ℕ) (c : E), TermsOk l →
    m.length ≤ 2 → (∀ i ∈ m, i < 2 ^ 64) → TermsOk (addTerm l m c)
  | [], m, c, _, hm, hm' => by
    intro t ht; simp only [addTerm, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨hm, hm'⟩
  | (m', c') :: rest, m, c, hl, hm, hm' => by
    unfold addTerm
    split
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hl (m', c') List.mem_cons_self
      · exact hl t (List.mem_cons_of_mem _ ht)
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hl _ List.mem_cons_self
      · exact addTerm_ok rest m c (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) hm hm' t ht

theorem addTermC_cost (hP : Includes P addTermC.costDeps) : ∀ (l : List (List ℕ × E))
    (m : List ℕ) (c : E), TermsOk l → m.length ≤ 2 → (∀ i ∈ m, i < 2 ^ 64) →
    machineCost P addTermC.costIdx [encodeValue l, encodeValue m, encodeValue c] ≤
      80 * l.length + 50
  | [], _, _, _, _, _ => by rw [addTermC.costEq_nil P hP]; simp
  | (m', c') :: rest, m, c, hl, hm, hm' => by
    rw [addTermC.costEq_cons P hP]
    obtain ⟨h1, h2⟩ := hl _ List.mem_cons_self
    have b := listBeqN_cost P (by includes) m' m h2 hm'
    have r := addTermC_cost hP rest m c (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) hm hm'
    simp only [List.length_cons] at *
    split <;> omega

theorem addScaled_terms (f other : Form) (w : E) :
    (f.addScaled other w).terms.length ≤ f.terms.length + other.terms.length ∧
      (TermsOk f.terms → TermsOk other.terms → TermsOk (f.addScaled other w).terms) := by
  unfold Form.addScaled
  simp only
  suffices h : ∀ (ts acc : List (List ℕ × E)), (ts.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2))
      acc).length ≤ acc.length + ts.length ∧ (TermsOk acc → TermsOk ts →
        TermsOk (ts.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2)) acc)) from h other.terms f.terms
  intro ts
  induction ts with
  | nil => intro acc; exact ⟨by simp, fun h _ ↦ by simpa using h⟩
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨l1, o1⟩ := ih (addTerm acc t.1 (w * t.2))
    have := addTerm_length acc t.1 (w * t.2)
    refine ⟨by omega, fun ha ht ↦ o1 ?_ fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)⟩
    exact addTerm_ok acc t.1 _ ha (ht t List.mem_cons_self).1 (ht t List.mem_cons_self).2

theorem formAddScaledC_cost (hP : Includes P formAddScaledC.costDeps) (f other : Form) (w : E)
    (hf : TermsOk f.terms) (ho : TermsOk other.terms) {M : ℕ}
    (hM : f.terms.length + other.terms.length ≤ M) :
    machineCost P formAddScaledC.costIdx [encodeValue f, encodeValue other, encodeValue w] ≤
      (80 * M + 400) * other.terms.length + 13 := by
  rw [formAddScaledC.costEq P hP]
  have hspec : ∀ (a : List (List ℕ × E)) (b : List ℕ × E), RunsApp P
      (.closure formAddScaledC.lam0.costIdx [encodeValue w]) [encodeValue a, encodeValue b]
      (encodeValue (addTerm a b.1 (w * b.2))) := fun a b ↦
    RunsApp.of_spec (formAddScaledC.lam0.costSpec P (by includes) w a b)
  have := listFoldl_le_idx P (by includes) (fun acc t ↦ addTerm acc t.1 (w * t.2))
    (.closure formAddScaledC.lam0.costIdx [encodeValue w]) hspec (80 * M + 389)
    (fun k acc ↦ TermsOk acc ∧ acc.length + k ≤ M) other.terms
    (fun k acc ⟨ha, hl⟩ t ht ↦ by
      have ht' := ho t ht
      have l1 := addTerm_length acc t.1 (w * t.2)
      refine ⟨⟨addTerm_ok acc t.1 _ ha ht'.1 ht'.2, by omega⟩, ?_⟩
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [formAddScaledC.lam0.costEq P (by includes)]
      have := addTermC_cost P (by includes) acc t.1 (w * t.2) ha ht'.1 ht'.2
      simp only [List.length_cons, List.length_nil]
      omega) other.terms f.terms (fun _ h ↦ h) ⟨hf, by omega⟩
  rw [show 80 * M + 389 + 11 = 80 * M + 400 by ring] at this
  omega

/-! ## A block's form -/

/-- **A bus block of bounded data**: a log-height of at most `30`, a word-sized row count, a table's
opcode, at most `16` coordinates of at most `5` terms of bounded data. -/
def BlockOk (b : BusBlock) : Prop :=
  b.logRows ≤ 30 ∧ b.rows < 2 ^ 64 ∧ b.owner < 6 ∧ b.coordinates.length ≤ 16 ∧
    ∀ c ∈ b.coordinates, c.terms.length ≤ 5 ∧ TermsOk c.terms

theorem foldl_terms {α : Type} (g : Form → α → Form) (size : α → ℕ) (ok : α → Prop)
    (hg : ∀ acc a, (g acc a).terms.length ≤ acc.terms.length + size a ∧
      (TermsOk acc.terms → ok a → TermsOk (g acc a).terms)) (B : ℕ) :
    ∀ (cs : List α) (acc : Form), (∀ c ∈ cs, size c ≤ B ∧ ok c) → TermsOk acc.terms →
      (cs.foldl g acc).terms.length ≤ acc.terms.length + B * cs.length ∧
        TermsOk (cs.foldl g acc).terms
  | [], acc, _, ha => by simp [ha]
  | c :: cs, acc, hcs, ha => by
    rw [List.foldl_cons, List.length_cons]
    obtain ⟨c1, c2⟩ := hcs c List.mem_cons_self
    obtain ⟨l1, o1⟩ := hg acc c
    obtain ⟨l2, o2⟩ := foldl_terms g size ok hg B cs (g acc c)
      (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx)) (o1 ha c2)
    exact ⟨by rw [Nat.mul_succ]; omega, o2⟩

theorem blockForm_terms (b : BusBlock) (sw : List E) (beta : E) (hb : BlockOk b) :
    (blockForm b sw beta).terms.length ≤ 81 ∧ TermsOk (blockForm b sw beta).terms := by
  obtain ⟨-, -, -, hc, hc'⟩ := hb
  have hcs : ∀ c ∈ b.coordinates.zipIdx, c.1.terms.length ≤ 5 ∧ TermsOk c.1.terms :=
    fun c hc ↦ hc' c.1 (List.fst_mem_of_mem_zipIdx hc)
  have hc0 : TermsOk (Form.const beta).terms := fun t ht ↦ by
    simp [Form.const] at ht; subst ht; simp
  have e1 : (Form.const beta).terms.length = 1 := rfl
  have hl : b.coordinates.zipIdx.length ≤ 16 := by rw [List.length_zipIdx]; exact hc
  unfold blockForm
  refine ⟨le_trans (foldl_terms _ (fun x : Form × ℕ ↦ x.1.terms.length) (fun x ↦ TermsOk x.1.terms)
    (fun acc x ↦ ?_) 5 _ _ hcs hc0).1 ?_, (foldl_terms _ (fun x : Form × ℕ ↦ x.1.terms.length)
    (fun x ↦ TermsOk x.1.terms) (fun acc x ↦ ?_) 5 _ _ hcs hc0).2⟩
  · obtain ⟨c, k⟩ := x; exact addScaled_terms acc c _
  · rw [e1]; omega
  · obtain ⟨c, k⟩ := x; exact addScaled_terms acc c _

theorem blockFormC_cost (hP : Includes P blockFormC.costDeps) (b : BusBlock) (sw : List E)
    (beta : E) (hb : BlockOk b) (hsw : sw.length ≤ 16) :
    machineCost P blockFormC.costIdx [encodeValue b, encodeValue sw, encodeValue beta] ≤ 600000 := by
  obtain ⟨-, -, -, hc, hc'⟩ := hb
  rw [blockFormC.costEq P hP]
  have z := zipIdx_cost P (by includes) b.coordinates 0 (by omega)
  have hcs : ∀ c ∈ b.coordinates.zipIdx, c.1.terms.length ≤ 5 ∧ TermsOk c.1.terms :=
    fun c hc ↦ hc' c.1 (List.fst_mem_of_mem_zipIdx hc)
  have hc0 : TermsOk (Form.const beta).terms := fun t ht ↦ by
    simp [Form.const] at ht; subst ht; simp
  have f := listFoldl_le_idx P (by includes) _ (.closure blockFormC.lam0.costIdx [encodeValue sw])
    (fun a x ↦ RunsApp.of_spec (blockFormC.lam0.costSpec P (by includes) sw a x)) 36700
    (fun k (acc : Form) ↦ TermsOk acc.terms ∧ acc.terms.length + 5 * k ≤ 81) b.coordinates.zipIdx
    (fun k acc ⟨ha, hl⟩ x hx ↦ by
      obtain ⟨c, slot⟩ := x
      obtain ⟨c1, c2⟩ := hcs _ hx
      simp only at c1 c2
      obtain ⟨l1, o1⟩ := addScaled_terms acc c (sw.getD slot 0)
      dsimp only
      refine ⟨⟨o1 ha c2, by omega⟩, ?_⟩
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [blockFormC.lam0.costEq P (by includes)]
      have g := getD_cost P (by includes) sw slot 0
        (lt_of_lt_of_le (List.snd_lt_of_mem_zipIdx hx) (by omega))
      have a := formAddScaledC_cost P (by includes) acc c (sw.getD slot 0) ha c2
        (M := 86) (by omega)
      have : (80 * 86 + 400) * c.terms.length ≤ (80 * 86 + 400) * 5 := Nat.mul_le_mul_left _ c1
      simp only [List.length_cons, List.length_nil]
      omega) b.coordinates.zipIdx (Form.const beta) (fun _ h ↦ h)
    ⟨hc0, by rw [List.length_zipIdx]; simp only [Form.const, List.length_singleton]; omega⟩
  rw [List.length_zipIdx] at f
  have : (36700 + 11) * b.coordinates.length ≤ 36711 * 16 := Nat.mul_le_mul_left _ hc
  omega

theorem widthD_le (opcode : ℕ) : widthD opcode ≤ 92 := by
  unfold widthD
  have h : ∀ x ∈ tablesD, x.2.1 ≤ 92 := by decide
  rcases getD_mem_or tablesD opcode (0, 0, 0) with hm | hm
  · exact h _ hm
  · rw [hm]; norm_num

theorem paddingDC_cost (hP : Includes P paddingDC.costDeps) (opcode : ℕ) (ho : opcode < 2 ^ 64) :
    machineCost P paddingDC.costIdx [encodeValue opcode] ≤ 400000 := by
  rw [paddingDC.costEq P hP, Auto.LeanVM.Parameters.keccakRC.c295.costEq P (by includes),
    widthDC.costEq P (by includes), Auto.Recursion.NodeExtractor.tablesD.c1319.costEq P (by includes)]
  have k := keccakF_cost P (by includes) (by includes) (Vector.replicate 25 0)
  have g := getD_cost P (by includes) tablesD opcode (0, 0, 0) ho
  have hl : tablesD.length = 6 := rfl
  have hw := widthD_le opcode
  have r := rangeLoop_cost P (by includes) (widthD opcode) [] (by omega)
  have m := map_cost P (by includes) _ (.closure paddingDC.lam0.costIdx [encodeValue opcode,
      encodeValue (Semantics.keccakF1600 (Vector.replicate 25 0))])
    (fun i ↦ RunsApp.of_spec (paddingDC.lam0.costSpec P (by includes) opcode _ i)) 40
    (List.range (widthD opcode)) (fun i hi ↦ by
      have hi := List.mem_range.1 hi
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [paddingDC.lam0.costEq P (by includes), limbs_of_lt ho, limbs_of_lt (by omega : i < 2 ^ 64),
        limbs_of_lt (UInt64.toNat_lt _)]
      simp only [List.length_cons, List.length_nil]
      split_ifs <;> omega)
  rw [List.length_range] at m
  have : (40 + 13) * widthD opcode ≤ 53 * 92 := Nat.mul_le_mul_left _ hw
  omega

theorem paddingWeightDC_cost (hP : Includes P paddingWeightDC.costDeps) (point : List E) (n : ℕ)
    (hp : point.length ≤ 40) (hn : n < 2 ^ 64) :
    machineCost P paddingWeightDC.costIdx [encodeValue point, encodeValue n] ≤ 30000 := by
  rw [paddingWeightDC.costEq P hP]
  have l := length_cost P (by includes) point
  have z := zipIdx_cost P (by includes) point 0 (by omega)
  have hs : ∀ k, n >>> k < 2 ^ 64 := fun k ↦ lt_of_le_of_lt (Nat.shiftRight_le _ _) hn
  have f := listFoldl_le P (by includes) _ (.closure paddingWeightDC.lam0.costIdx [encodeValue n])
    (fun a x ↦ RunsApp.of_spec (paddingWeightDC.lam0.costSpec P (by includes) n a x)) 700
    (fun _ ↦ True) point.zipIdx 1 trivial (fun acc _ x hx ↦ ⟨trivial, by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [paddingWeightDC.lam0.costEq P (by includes)]
      obtain ⟨r, k⟩ := x
      have hk := List.snd_lt_of_mem_zipIdx hx
      simp only at hk ⊢
      rw [limbs_of_lt hn, limbs_of_lt (by omega : k < 2 ^ 64), limbs_of_lt (hs k),
        limbs_of_lt (by omega : n >>> k % 2 < 2 ^ 64)]
      simp⟩)
  rw [List.length_zipIdx] at f
  rw [limbs_of_lt hn, limbs_of_lt (by omega : point.length < 2 ^ 64), limbs_of_lt (hs _),
    limbs_of_lt (by omega : n >>> point.length % 2 < 2 ^ 64)]
  have : (700 + 11) * point.length ≤ 711 * 40 := Nat.mul_le_mul_left _ hp
  omega

/-! ## Modifying lists -/

theorem modifyTailIdx_cost' (hP : Includes P Auto.List.modifyTailIdx.go.c175.costDeps)
    {α : Type} [MachineEncoding α] (f : List α → List α) (fVal : MachineValue)
    (hf : ∀ a : List α, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : ℕ) :
    ∀ (n : ℕ) (l : List α), n < 2 ^ 64 → (∀ k, appCost P fVal [encodeValue (l.drop k)] ≤ B) →
      machineCost P Auto.List.modifyTailIdx.go.c175.costIdx [fVal, encodeValue n, encodeValue l] ≤
        20 * n + B + 7
  | 0, l, _, hB => by
    rw [Auto.List.modifyTailIdx.go.c175.costEq P hP f fVal hf]
    have := hB 0
    simp only [Nat.rec_zero, limbs_zero, List.drop_zero] at this ⊢
    omega
  | n + 1, l, hn, hB => by
    rw [Auto.List.modifyTailIdx.go.c175.costEq P hP f fVal hf, limbs_of_lt hn]
    cases l with
    | nil => dsimp only; omega
    | cons x l =>
      have := modifyTailIdx_cost' hP f fVal hf B n l (by omega) (fun k ↦ hB (k + 1))
      dsimp only; omega

theorem modifyHead_cost' (hP : Includes P Auto.List.modifyHead.c177.costDeps) {α : Type}
    [MachineEncoding α] (f : α → α) (fVal : MachineValue)
    (hf : ∀ a : α, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : ℕ) (l : List α)
    (hB : ∀ a ∈ l, appCost P fVal [encodeValue a] ≤ B) :
    machineCost P Auto.List.modifyHead.c177.costIdx [fVal, encodeValue l] ≤ B + 11 := by
  rw [Auto.List.modifyHead.c177.costEq P hP f fVal hf]
  cases l with
  | nil => dsimp only; omega
  | cons x l => have := hB x List.mem_cons_self; dsimp only; omega

theorem mem_modify {α : Type} (g : α → α) : ∀ (l : List α) (i : ℕ) (x : α), x ∈ l.modify i g →
    x ∈ l ∨ ∃ y ∈ l, x = g y
  | [], _, _, h => by simp at h
  | a :: l, 0, x, h => by
    rw [List.modify_zero_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | a :: l, i + 1, x, h => by
    rw [List.modify_succ_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases mem_modify g l i x h with h | ⟨y, hy, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem mem_drop_of {α : Type} {l : List α} {k : ℕ} {x : α} (h : x ∈ l.drop k) : x ∈ l :=
  List.mem_of_mem_drop h

/-! ## A side -/

/-- **The bus's forms have bounded data**: at most three forms a row, each of at most `M` terms of
bounded data. -/
def FormRowsOk (M : ℕ) (forms : List (List Form)) : Prop :=
  ∀ row ∈ forms, row.length ≤ 3 ∧ ∀ f ∈ row, f.terms.length ≤ M ∧ TermsOk f.terms

theorem formRowsOk_modify {M : ℕ} {forms : List (List Form)} (h : FormRowsOk M forms) (o side : ℕ)
    (form : Form) (w : E) (hf : form.terms.length ≤ 81) (hf' : TermsOk form.terms) :
    FormRowsOk (M + 81) (forms.modify o fun row ↦ row.modify side fun f ↦ f.addScaled form w) := by
  intro row hrow
  have hrows : ∀ r ∈ forms, r.length ≤ 3 ∧ ∀ f ∈ r, f.terms.length ≤ M + 81 ∧ TermsOk f.terms :=
    fun r hr ↦ ⟨(h r hr).1, fun f hf ↦ ⟨by have := ((h r hr).2 f hf).1; omega, ((h r hr).2 f hf).2⟩⟩
  rcases mem_modify _ forms o row hrow with hr | ⟨r, hr, rfl⟩
  · exact hrows row hr
  · refine ⟨by rw [List.length_modify]; exact (h r hr).1, fun f hfm ↦ ?_⟩
    rcases mem_modify _ r side f hfm with hfr | ⟨g, hg, rfl⟩
    · exact hrows r hr |>.2 f hfr
    · obtain ⟨l1, o1⟩ := addScaled_terms g form w
      obtain ⟨g1, g2⟩ := (h r hr).2 g hg
      exact ⟨by omega, o1 g2 hf'⟩

theorem formRowsOk_mono {M N : ℕ} (h : M ≤ N) {forms : List (List Form)} (hf : FormRowsOk M forms) :
    FormRowsOk N forms :=
  fun row hr ↦ ⟨(hf row hr).1, fun f h' ↦ ⟨le_trans ((hf row hr).2 f h').1 h, ((hf row hr).2 f h').2⟩⟩

/-- **A side's placements of bounded data**: at most `3` framework and `60` table placements,
word-sized offsets and at most `64` variables. -/
def SideLayoutOk (l : BusLayout) : Prop :=
  l.framework.length ≤ 3 ∧ l.tables.length ≤ 60 ∧
    ∀ pl ∈ l.framework ++ l.tables, pl.index < 2 ^ 64 ∧ pl.variableCount ≤ 64

/-- **A block's step of a side**, its forms of at most `M` terms. -/
def sideStepPrice (M : ℕ) : ℕ := (80 * (M + 81) + 400) * 81 + 2000000

/-- **One side of the leaf decomposition**: `n` blocks, its forms of at most `M` terms before. -/
def sidePrice (M n : ℕ) : ℕ := n * (sideStepPrice (M + 81 * n) + 11) + 400000

theorem sideStep_cost (side : ℕ) (hs : side ≤ 2) (sw : List E) (beta : E) (point : List E)
    (hsw : sw.length ≤ 16) (hp : point.length ≤ 40) (M : ℕ) (acc : List (List Form) × E)
    (hacc : FormRowsOk M acc.1) (sel : E) (b : BusBlock) (hb : BlockOk b)
    (hP : Includes P sideFoldDC.lam0.costDeps) :
    machineCost P sideFoldDC.lam0.costIdx [encodeValue side, encodeValue sw,
      encodeValue beta, encodeValue point, encodeValue acc, encodeValue (sel, b)] ≤
      sideStepPrice M - 11 := by
  rw [sideFoldDC.lam0.costEq P hP]
  dsimp only
  obtain ⟨hlr, hrows, how, hcl, hcs⟩ := hb
  obtain ⟨hft, hfo⟩ := blockForm_terms b sw beta ⟨hlr, hrows, how, hcl, hcs⟩
  have c1 := blockFormC_cost P (by includes) b sw beta ⟨hlr, hrows, how, hcl, hcs⟩ hsw
  have c2 := paddingDC_cost P (by includes) b.owner (by omega)
  have c3 := take_cost P (by includes) b.logRows point (by omega)
  have c4 := paddingWeightDC_cost P (by includes) (point.take b.logRows) b.rows
    (by rw [List.length_take]; omega) hrows
  have hpl : (paddingD b.owner).length ≤ 92 := by
    simp only [paddingD, List.length_map, List.length_range]; exact widthD_le _
  have c5 := formEvaluateC_cost P (by includes) (blockForm b sw beta)
    (fun x ↦ (paddingD b.owner).getD x 0)
    (.closure tableTermsSC.lam0.lam0.costIdx [encodeValue (paddingD b.owner)])
    (fun a ↦ RunsApp.of_spec (tableTermsSC.lam0.lam0.costSpec P (by includes) _ a)) 1500 81
    (fun t ht i hi ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append,
        tableTermsSC.lam0.lam0.costEq P (by includes)]
      have := getD_cost P (by includes) (paddingD b.owner) i 0 ((hfo t ht).2 i hi)
      simp only [List.length_cons, List.length_nil]
      omega) hft (fun t ht ↦ (hfo t ht).1)
  have c6 := modifyTailIdx_cost' P (by includes) _
    (.closure sideFoldDC.lam0.lam0.costIdx [encodeValue sel, encodeValue side,
      encodeValue (blockForm b sw beta)])
    (fun a ↦ RunsApp.of_spec (sideFoldDC.lam0.lam0.costSpec P (by includes) sel side _ a))
    ((80 * (M + 81) + 400) * 81 + 200) b.owner acc.1 (by omega) (fun k ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [sideFoldDC.lam0.lam0.costEq P (by includes)]
      have := modifyHead_cost' P (by includes) _
        (.closure sideFoldDC.lam0.lam0.lam0.costIdx [encodeValue sel, encodeValue side,
          encodeValue (blockForm b sw beta)])
        (fun a ↦ RunsApp.of_spec (sideFoldDC.lam0.lam0.lam0.costSpec P (by includes) sel side
          _ a)) ((80 * (M + 81) + 400) * 81 + 150) (acc.1.drop k) (fun row hrow ↦ by
          have hrow' := hacc row (List.mem_of_mem_drop hrow)
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [sideFoldDC.lam0.lam0.lam0.costEq P (by includes)]
          have := modifyTailIdx_cost' P (by includes) _
            (.closure sideFoldDC.lam0.lam0.lam0.lam0.costIdx [encodeValue sel,
              encodeValue (blockForm b sw beta)])
            (fun a ↦ RunsApp.of_spec (sideFoldDC.lam0.lam0.lam0.lam0.costSpec P (by includes)
              sel _ a)) ((80 * (M + 81) + 400) * 81 + 60) side row (by omega) (fun k' ↦ by
              rw [appCost_fn]
              simp only [List.cons_append, List.nil_append]
              rw [sideFoldDC.lam0.lam0.lam0.lam0.costEq P (by includes)]
              have := modifyHead_cost' P (by includes) _
                (.closure sideFoldDC.lam0.lam0.lam0.lam0.lam0.costIdx [encodeValue sel,
                  encodeValue (blockForm b sw beta)])
                (fun a ↦ RunsApp.of_spec (sideFoldDC.lam0.lam0.lam0.lam0.lam0.costSpec P
                  (by includes) sel _ a)) ((80 * (M + 81) + 400) * 81 + 20) (row.drop k')
                (fun f hf ↦ by
                  obtain ⟨hfl, hfok⟩ := hrow'.2 f (List.mem_of_mem_drop hf)
                  rw [appCost_fn]
                  simp only [List.cons_append, List.nil_append]
                  rw [sideFoldDC.lam0.lam0.lam0.lam0.lam0.costEq P (by includes)]
                  have := formAddScaledC_cost P (by includes) f (blockForm b sw beta) sel hfok hfo
                    (M := M + 81) (by omega)
                  have : (80 * (M + 81) + 400) * (blockForm b sw beta).terms.length ≤
                      (80 * (M + 81) + 400) * 81 := Nat.mul_le_mul_left _ hft
                  simp only [List.length_cons, List.length_nil]
                  omega)
              simp only [List.length_cons, List.length_nil]
              omega)
          simp only [List.length_cons, List.length_nil]
          omega)
      simp only [List.length_cons, List.length_nil]
      omega)
  unfold sideStepPrice
  unfold formPrice at c5
  have : (80 * (M + 81) + 400) * 81 ≥ 0 := Nat.zero_le _
  omega

theorem sideFold_ok (g : List (List Form) × E → E × BusBlock → List (List Form) × E)
    (hg : ∀ M acc x, BlockOk x.2 → FormRowsOk M acc.1 → FormRowsOk (M + 81) (g acc x).1) :
    ∀ (l : List (E × BusBlock)) (M : ℕ) (acc : List (List Form) × E), (∀ x ∈ l, BlockOk x.2) →
      FormRowsOk M acc.1 → FormRowsOk (M + 81 * l.length) (l.foldl g acc).1
  | [], M, acc, _, h => by simpa using h
  | x :: l, M, acc, hl, h => by
    rw [List.foldl_cons, List.length_cons]
    have := sideFold_ok g hg l (M + 81) (g acc x) (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (hg M acc x (hl x List.mem_cons_self) h)
    rwa [show M + 81 + 81 * l.length = M + 81 * (l.length + 1) by ring] at this

theorem accumulateSideD_ok (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock)
    (sideLayout : BusLayout) (fps sw : List E) (beta : E) (point : List E) (treeValue : E) (M : ℕ)
    (hf : FormRowsOk M forms) (hb : ∀ b ∈ blocks, BlockOk b) :
    FormRowsOk (M + 81 * blocks.length)
      (accumulateSideD forms side blocks sideLayout fps sw beta point treeValue).1 := by
  have hl : ((sideLayout.tables.map (·.eqAbove point)).zip blocks).length ≤ blocks.length := by
    rw [List.length_zip]; exact min_le_right _ _
  unfold accumulateSideD sideFoldD
  dsimp only
  refine formRowsOk_mono (show M + 81 * ((sideLayout.tables.map (·.eqAbove point)).zip
    blocks).length ≤ M + 81 * blocks.length by omega) (sideFold_ok _ ?_ _ M (forms, 0)
      (fun x hx ↦ hb x.2 (List.of_mem_zip hx).2) hf)
  intro M acc x hx hacc
  obtain ⟨sel, b⟩ := x
  obtain ⟨hft, hfo⟩ := blockForm_terms b sw beta hx
  exact formRowsOk_modify hacc b.owner side _ sel hft hfo

theorem prodCasesOn_eq {α β γ : Type} (p : α × β) (f : α → β → γ) :
    Prod.casesOn (motive := fun _ ↦ γ) p f = f p.1 p.2 := by
  cases p; rfl

theorem sideStepPrice_mono {M N : ℕ} (h : M ≤ N) : sideStepPrice M ≤ sideStepPrice N := by
  unfold sideStepPrice
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem sideFoldDC_cost (hP : Includes P sideFoldDC.costDeps)
    (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock) (sels sw : List E) (beta : E)
    (point : List E) (M : ℕ) (hs : side ≤ 2) (hsw : sw.length ≤ 16) (hp : point.length ≤ 40)
    (hf : FormRowsOk M forms) (hb : ∀ b ∈ blocks, BlockOk b) (hn : blocks.length ≤ 60) :
    machineCost P sideFoldDC.costIdx [encodeValue forms, encodeValue side, encodeValue blocks,
      encodeValue sels, encodeValue sw, encodeValue beta, encodeValue point] ≤
      blocks.length * (sideStepPrice (M + 81 * blocks.length) + 11) + 2000 := by
  rw [sideFoldDC.costEq P hP]
  have z := listZipWith_le P (by includes) (fun a b ↦ (a, b)) (.closure sideFoldDC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (sideFoldDC.lam1.costSpec P (by includes) a b)) 5 sels blocks
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, sideFoldDC.lam1.costEq P (by includes)]
      simp)
  have z' : (5 + 19) * min sels.length blocks.length ≤ 24 * 60 :=
    Nat.mul_le_mul_left _ (le_trans (min_le_right _ _) hn)
  have hzs : (sels.zip blocks).length ≤ blocks.length := by
    rw [List.length_zip]; exact min_le_right _ _
  have hzb : ∀ x ∈ sels.zip blocks, BlockOk x.2 := fun x hx ↦ hb x.2 (List.of_mem_zip hx).2
  obtain ⟨Mend, hMend⟩ : ∃ x, x = M + 81 * blocks.length := ⟨_, rfl⟩
  rw [← hMend]
  have f := listFoldl_le_idx P (by includes) _ (.closure sideFoldDC.lam0.costIdx
      [encodeValue side, encodeValue sw, encodeValue beta, encodeValue point])
    (fun a x ↦ RunsApp.of_spec (sideFoldDC.lam0.costSpec P (by includes) side sw beta point a x))
    (sideStepPrice Mend)
    (fun k (acc : List (List Form) × E) ↦ k ≤ (sels.zip blocks).length ∧
      FormRowsOk (Mend - 81 * k) acc.1) (sels.zip blocks)
    (fun k acc ⟨hk, hacc⟩ x hx ↦ by
      obtain ⟨sel, b⟩ := x
      have hb' := hzb _ hx
      simp only at hb'
      obtain ⟨hft, hfo⟩ := blockForm_terms b sw beta hb'
      refine ⟨⟨Nat.le_of_succ_le hk, ?_⟩, ?_⟩
      · dsimp only
        have := formRowsOk_modify hacc b.owner side (blockForm b sw beta) sel hft hfo
        exact formRowsOk_mono (by omega) this
      · rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        have := sideStep_cost P side hs sw beta point hsw hp (Mend - 81 * (k + 1)) acc hacc sel b hb'
          (by includes)
        have := sideStepPrice_mono (show Mend - 81 * (k + 1) ≤ Mend by omega)
        have : 2000000 ≤ sideStepPrice (Mend - 81 * (k + 1)) := by unfold sideStepPrice; omega
        simp only [List.length_cons, List.length_nil]
        omega) (sels.zip blocks) (forms, 0) (fun _ h ↦ h)
    ⟨le_rfl, formRowsOk_mono (by omega) hf⟩
  have hfold : (sideStepPrice Mend + 11) * (sels.zip blocks).length ≤
      blocks.length * (sideStepPrice Mend + 11) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul hzs le_rfl
  omega

theorem accumulateSideDC_cost (hP : Includes P accumulateSideDC.costDeps)
    (forms : List (List Form)) (side : ℕ) (blocks : List BusBlock) (sideLayout : BusLayout)
    (fps sw : List E) (beta : E) (point : List E) (treeValue : E) (M : ℕ) (hs : side ≤ 2)
    (hsw : sw.length ≤ 16) (hp : point.length ≤ 40) (hf : FormRowsOk M forms)
    (hb : ∀ b ∈ blocks, BlockOk b) (hn : blocks.length ≤ 60) (hl : SideLayoutOk sideLayout)
    (hfp : fps.length ≤ 3) :
    machineCost P accumulateSideDC.costIdx [encodeValue forms, encodeValue side, encodeValue blocks,
      encodeValue sideLayout, encodeValue fps, encodeValue sw, encodeValue beta, encodeValue point,
      encodeValue treeValue] ≤ sidePrice M blocks.length + 3000000 := by
  obtain ⟨hlf, hlt, hpl⟩ := hl
  rw [accumulateSideDC.costEq P hP]
  have hea : ∀ pl ∈ sideLayout.framework ++ sideLayout.tables,
      appCost P (.closure accumulateSideDC.lam0.costIdx [encodeValue point]) [encodeValue pl] ≤
        49310 := fun pl hpl' ↦ by
    rw [appCost_fn]
    simp only [List.cons_append, List.nil_append]
    rw [accumulateSideDC.lam0.costEq P (by includes)]
    have := eqAboveC_cost P (by includes) pl point (hpl pl hpl').1 (hpl pl hpl').2 (by omega)
    simp only [List.length_cons, List.length_nil]
    omega
  have m1 := map_cost P (by includes) (fun x : Placement ↦ x.eqAbove point)
    (.closure accumulateSideDC.lam0.costIdx [encodeValue point])
    (fun x ↦ RunsApp.of_spec (accumulateSideDC.lam0.costSpec P (by includes) point x)) 49310
    sideLayout.framework (fun pl h ↦ hea pl (List.mem_append_left _ h))
  have m2 := map_cost P (by includes) (fun x : Placement ↦ x.eqAbove point)
    (.closure accumulateSideDC.lam0.costIdx [encodeValue point])
    (fun x ↦ RunsApp.of_spec (accumulateSideDC.lam0.costSpec P (by includes) point x)) 49310
    sideLayout.tables (fun pl h ↦ hea pl (List.mem_append_right _ h))
  have m3 := map_cost P (by includes) (fun x : E ↦ beta + x)
    (.closure sumEC.lam0.costIdx [encodeValue beta])
    (fun x ↦ RunsApp.of_spec (sumEC.lam0.costSpec P (by includes) beta x)) 30 fps (fun x _ ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [sumEC.lam0.costEq P (by includes)]
      simp)
  have d1 := dotC_cost P (by includes) (sideLayout.framework.map fun x ↦ x.eqAbove point)
    (fps.map fun x ↦ beta + x)
  have d1' : min (sideLayout.framework.map fun x ↦ x.eqAbove point).length
      (fps.map fun x ↦ beta + x).length ≤ 3 := by
    rw [List.length_map]; exact le_trans (min_le_left _ _) hlf
  have sf := sideFoldDC_cost P (by includes) forms side blocks
    (sideLayout.tables.map fun x ↦ x.eqAbove point) sw beta point M hs hsw hp hf hb hn
  have a1 := append_cost P (by includes) (sideLayout.framework.map fun x ↦ x.eqAbove point)
    (sideLayout.tables.map fun x ↦ x.eqAbove point)
  have s1 := sumEC_cost P (by includes) ((sideLayout.framework.map fun x ↦ x.eqAbove point) ++
    sideLayout.tables.map fun x ↦ x.eqAbove point)
  simp only [List.length_append, List.length_map] at a1 s1 m1 m2 m3
  rcases sideFoldD forms side blocks (sideLayout.tables.map fun x ↦ x.eqAbove point) sw beta point
    with ⟨fr1, fr2⟩
  dsimp only
  unfold sidePrice
  have : (49310 + 13) * sideLayout.framework.length ≤ 49323 * 3 := Nat.mul_le_mul_left _ hlf
  have : (49310 + 13) * sideLayout.tables.length ≤ 49323 * 60 := Nat.mul_le_mul_left _ hlt
  have : (30 + 13) * fps.length ≤ 43 * 3 := Nat.mul_le_mul_left _ hfp
  omega

/-! ## The bus layouts -/

theorem mem_zipWith' {α β γ : Type} (f : α → β → γ) : ∀ (l₁ : List α) (l₂ : List β) (x : γ),
    x ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b ∈ l₂, x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, b :: l₂, x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha, b', hb, rfl⟩ := mem_zipWith' f l₁ l₂ x h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', List.mem_cons_of_mem _ hb, rfl⟩

theorem busLayout_ok (frs : List ℕ) (blocks : List BusBlock) (hf : frs.length ≤ 3)
    (hf' : ∀ x ∈ frs, x ≤ 30) (hn : blocks.length ≤ 57) (hb : ∀ b ∈ blocks, b.logRows ≤ 30) :
    SideLayoutOk (busLayout frs blocks) := by
  have hs : ∀ x ∈ frs ++ blocks.map (·.logRows), x ≤ 30 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hf' x hx
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx; exact hb b hb'
  have hl : (frs ++ blocks.map (·.logRows)).length ≤ 60 := by simp; omega
  obtain ⟨hoff, -⟩ := stackOffsets_bounds (frs ++ blocks.map (·.logRows)) (by omega)
    (fun x hx ↦ by have := hs x hx; omega)
  have hmem : ∀ pl ∈ List.zipWith (fun size offset ↦ (⟨size, offset⟩ : Placement))
      (frs ++ blocks.map (·.logRows)) (stackOffsets (frs ++ blocks.map (·.logRows))).1,
      pl.index < 2 ^ 64 ∧ pl.variableCount ≤ 64 := by
    intro pl hpl
    obtain ⟨a, ha, b, hb', rfl⟩ := mem_zipWith' _ _ _ _ hpl
    have := hoff b hb'
    have := hs a ha
    exact ⟨by simp only; omega, by simp only; omega⟩
  have hz := List.length_zipWith (f := fun size offset ↦ (⟨size, offset⟩ : Placement))
    (l₁ := frs ++ blocks.map (·.logRows)) (l₂ := (stackOffsets (frs ++ blocks.map (·.logRows))).1)
  have hz' := min_le_left (frs ++ blocks.map (·.logRows)).length
    (stackOffsets (frs ++ blocks.map (·.logRows))).1.length
  simp only [List.length_append, List.length_map] at hz hz'
  refine ⟨?_, ?_, fun pl hpl ↦ ?_⟩
  · simp only [busLayout, List.length_take]; omega
  · simp only [busLayout, List.length_drop]; omega
  · simp only [busLayout, List.mem_append] at hpl
    rcases hpl with h | h
    · exact hmem pl (List.mem_of_mem_take h)
    · exact hmem pl (List.mem_of_mem_drop h)

theorem busLayoutC_cost (hP : Includes P busLayoutC.costDeps) (frs : List ℕ) (blocks : List BusBlock)
    (hf : frs.length ≤ 3) (hf' : ∀ x ∈ frs, x ≤ 30) (hn : blocks.length ≤ 57)
    (hb : ∀ b ∈ blocks, b.logRows ≤ 30) :
    machineCost P busLayoutC.costIdx [encodeValue frs, encodeValue blocks] ≤ 973800000 := by
  rw [busLayoutC.costEq P hP]
  have hs : ∀ x ∈ frs ++ blocks.map (·.logRows), x ≤ 40 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hf' x hx; omega
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx; have := hb b hb'; omega
  have hl : (frs ++ blocks.map (·.logRows)).length ≤ 60 := by simp; omega
  have c1 := map_cost P (by includes) (fun x : BusBlock ↦ x.logRows)
    (.closure busLayoutC.lam0.costIdx []) (fun x ↦ RunsApp.of_spec (busLayoutC.lam0.costSpec P
      (by includes) x)) 5 blocks (fun x _ ↦ by
      rw [appCost_fn, List.nil_append, busLayoutC.lam0.costEq P (by includes)]; simp)
  have c2 := append_cost P (by includes) frs (blocks.map fun x ↦ x.logRows)
  have c3 := stackOffsets_cost P (by includes) (frs ++ blocks.map fun x ↦ x.logRows) (by omega) hs
  rcases stackOffsets (frs ++ blocks.map fun x ↦ x.logRows) with ⟨off, d⟩
  dsimp only
  have z := listZipWith_le P (by includes) (fun size offset ↦ (⟨size, offset⟩ : Placement))
    (.closure busLayoutC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (busLayoutC.lam1.costSpec P (by includes) a b)) 5
    (frs ++ blocks.map fun x ↦ x.logRows) off (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, busLayoutC.lam1.costEq P (by includes)]; simp)
  have z' : (5 + 19) * min (frs ++ blocks.map fun x ↦ x.logRows).length off.length ≤ 24 * 60 :=
    Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hl)
  have l1 := length_cost P (by includes) frs
  have t1 := take_cost P (by includes) frs.length (List.zipWith (fun size offset ↦
    (⟨size, offset⟩ : Placement)) (frs ++ blocks.map fun x ↦ x.logRows) off) (by omega)
  have d1 := drop_cost P (by includes) frs.length (List.zipWith (fun size offset ↦
    (⟨size, offset⟩ : Placement)) (frs ++ blocks.map fun x ↦ x.logRows) off) (by omega)
  have : (5 + 13) * blocks.length ≤ 18 * 57 := Nat.mul_le_mul_left _ hn
  omega

/-! ## The fingerprints -/

theorem indexMleFromC_cost (hP : Includes P indexMleFromC.costDeps) :
    ∀ (gp : E) (point : List E) (acc : E),
      machineCost P indexMleFromC.costIdx [encodeValue gp, encodeValue point, encodeValue acc] ≤
        5300 * point.length + 3
  | _, [], _ => by rw [indexMleFromC.costEq_nil P hP]; simp
  | gp, r :: rs, acc => by
    rw [indexMleFromC.costEq_cons P hP]
    have := Guest.powSqE_cost_lt P (by includes) gp 2 2 (by norm_num) (by norm_num) (by norm_num)
    have := indexMleFromC_cost hP (gp ^ 2) rs (acc * (1 + r * (1 + gp)))
    simp only [List.length_cons]
    omega

theorem gpowC_cost (hP : Includes P gpowC.costDeps) (index : ℕ) (hi : index < 2 ^ 31) :
    machineCost P gpowC.costIdx [encodeValue index] ≤ 18820 := by
  rw [gpowC.costEq P hP]
  have := Guest.powSqE_cost_lt P (by includes) gen index 31 (by norm_num) (by norm_num) hi
  omega

theorem fingerprintsDC_cost (hP : Includes P fingerprintsDC.costDeps)
    (weights memory memoryLow bytecodeLow : List E) (bytecodeValue pc memoryCount bytecodeCount : E)
    (hml : memoryLow.length ≤ 40) (hbl : bytecodeLow.length ≤ 40) :
    machineCost P fingerprintsDC.costIdx [encodeValue weights, encodeValue memory,
      encodeValue memoryLow, encodeValue bytecodeLow, encodeValue bytecodeValue, encodeValue pc,
      encodeValue memoryCount, encodeValue bytecodeCount] ≤ 500000 := by
  rw [fingerprintsDC.costEq P hP, Auto.LeanVM.Protocol.Verifier.sepBytecode.c1409.costEq P
    (by includes)]
  have := take_cost P (by includes) 3 weights (by norm_num)
  have := take_cost P (by includes) 6 weights (by norm_num)
  have := gpowC_cost P (by includes) 0 (by norm_num)
  have := indexMleFromC_cost P (by includes) gen memoryLow 1
  have := indexMleFromC_cost P (by includes) gen bytecodeLow 1
  have := Guest.powSqE_cost_lt P (by includes) gen 2 2 (by norm_num) (by norm_num) (by norm_num)
  have d1 := dotC_cost P (by includes) (weights.take 3) [sepBytecode, indexMle bytecodeLow,
    bytecodeCount]
  have d2 := dotC_cost P (by includes) (weights.take 3) [sepState, pc, gpow 0]
  have a1 := append_cost P (by includes) [sepMem, indexMle memoryLow, memoryCount] memory
  have d3 := dotC_cost P (by includes) (weights.take 6) ([sepMem, indexMle memoryLow, memoryCount] ++
    memory)
  have h1 : ∀ l : List E, min (weights.take 3).length l.length ≤ 3 := fun l ↦
    le_trans (min_le_left _ _) (by rw [List.length_take]; omega)
  have h2 : min (weights.take 6).length ([sepMem, indexMle memoryLow, memoryCount] ++ memory).length
      ≤ 6 := le_trans (min_le_left _ _) (by rw [List.length_take]; omega)
  have := h1 [sepBytecode, indexMle bytecodeLow, bytecodeCount]
  have := h1 [sepState, pc, gpow 0]
  have : 5300 * memoryLow.length ≤ 5300 * 40 := Nat.mul_le_mul_left _ hml
  have : 5300 * bytecodeLow.length ≤ 5300 * 40 := Nat.mul_le_mul_left _ hbl
  simp only [List.length_cons, List.length_nil] at a1
  omega

/-! ## The GKR walk's point -/

theorem gkrLayersS_spec : ∀ (n d : ℕ), d ≤ n → ∀ (gs : GkrState) (s : VerifierProgramState) {L : ℕ}
    {r : GkrState × VerifierProgramState}, Inv L s → gkrLayersS d gs s = some r →
    Inv L r.2 ∧ r.1.point.length = gs.point.length + d
  | 0, d, hd, gs, s, L, r, h, hr => by
    obtain rfl : d = 0 := by omega
    simp only [gkrLayersS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl⟩
  | n + 1, d, hd, gs, s, L, r, h, hr => by
    rcases d with _ | _ | k
    · simp only [gkrLayersS, Option.some.injEq] at hr; subst hr; exact ⟨h, rfl⟩
    · simp only [gkrLayersS] at hr
      rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
      · simp [h1] at hr
      simp only [h1] at hr
      obtain ⟨i1, -, p1⟩ := gkrStepS_spec 1 gs h h1
      obtain ⟨i2, p2⟩ := gkrLayersS_spec n 0 (by omega) g1 s1 i1 hr
      simp only at p1 p2 ⊢
      exact ⟨i2, by omega⟩
    · simp only [gkrLayersS] at hr
      split at hr
      · rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
        · simp [h1] at hr
        simp only [h1] at hr
        obtain ⟨i1, -, p1⟩ := gkrStepS_spec 1 gs h h1
        obtain ⟨i2, p2⟩ := gkrLayersS_spec n (k + 1) (by omega) g1 s1 i1 hr
        simp only at p1 p2 ⊢
        exact ⟨i2, by omega⟩
      · rcases h1 : gkrStepS 2 gs s with _ | ⟨g1, s1⟩
        · simp [h1] at hr
        simp only [h1] at hr
        obtain ⟨i1, -, p1⟩ := gkrStepS_spec 2 gs h h1
        obtain ⟨i2, p2⟩ := gkrLayersS_spec n k (by omega) g1 s1 i1 hr
        simp only at p1 p2 ⊢
        exact ⟨i2, by omega⟩

theorem gkrS_spec (d : ℕ) {L : ℕ} {s : VerifierProgramState}
    {r : (E × List E × List E) × VerifierProgramState} (h : Inv L s) (hr : gkrS d s = some r) :
    Inv L r.2 ∧ r.1.2.1.length = d := by
  unfold gkrS at hr
  rcases h1 : readS s with _ | ⟨shared, s1⟩
  · simp [h1] at hr
  simp only [h1] at hr
  obtain ⟨i1, -⟩ := readS_inv h h1
  rcases h2 : readS s1 with _ | ⟨count, s2⟩
  · simp [h2] at hr
  simp only [h2] at hr
  obtain ⟨i2, -⟩ := readS_inv i1 h2
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨i3, p3⟩ := gkrLayersS_spec d d le_rfl _ _ i2 ht
  exact ⟨i3, by simpa using p3⟩

theorem busLayout_depth (frs : List ℕ) (blocks : List BusBlock) (hf : frs.length ≤ 3)
    (hf' : ∀ x ∈ frs, x ≤ 30) (hn : blocks.length ≤ 57) (hb : ∀ b ∈ blocks, b.logRows ≤ 30) :
    (busLayout frs blocks).depth ≤ 36 := by
  have hs : ∀ x ∈ frs ++ blocks.map (·.logRows), x ≤ 30 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hf' x hx
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hx; exact hb b hb'
  have := stackOffsets_snd_le (frs ++ blocks.map (·.logRows)) 30 6 hs (by simp; omega)
  simpa [busLayout] using this

/-! ## The bus balance -/

/-- **A layout's bus of bounded data**: memory and bytecode of log-sizes at most `30`, at most `57`
blocks a side, each of bounded data. -/
def BusOk (layout : Layout) : Prop :=
  layout.logMemory ≤ 30 ∧ layout.logBytecode ≤ 30 ∧ layout.push.length ≤ 57 ∧
    layout.pull.length ≤ 57 ∧ layout.count.length ≤ 57 ∧
    ∀ b ∈ layout.push ++ layout.pull ++ layout.count, BlockOk b

theorem sidePrice_mono {M M' n n' : ℕ} (hM : M ≤ M') (hn : n ≤ n') :
    sidePrice M n ≤ sidePrice M' n' := by
  unfold sidePrice
  have := sideStepPrice_mono (show M + 81 * n ≤ M' + 81 * n' by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul hn (by omega)) _

theorem gkrPrice_mono {d d' : ℕ} (h : d ≤ d') : gkrPrice d ≤ gkrPrice d' := by
  unfold gkrPrice gkrLayersPrice
  have := Nat.mul_le_mul_right (gkrStepPrice 40 + 100) h
  omega

/-- **The bus balance** at a bytecode of at most `BL` words. -/
def busPrice (BL : ℕ) : ℕ :=
  3 * 973800000 + 4 * (sampleSPrice + 30) + sampleSPrice + gkrPrice 36 + (readSPrice + 60) * 5 +
    34 * (1100 * BL + 30) + 20 * BL + 3 * (sidePrice (81 * 114) 57 + 3000000) + 10000000

theorem busSC_cost (hP : Includes P busSC.costDeps) (layout : Layout) (s : VerifierProgramState)
    {L BL : ℕ} (h : Inv L s) (hl : BusOk layout) (hbl : layout.bytecode.length ≤ BL) :
    machineCost P busSC.costIdx [encodeValue layout, encodeValue s] ≤ busPrice BL := by
  obtain ⟨hm, hb, hpu, hpl, hco, hblocks⟩ := hl
  have hbp : ∀ b ∈ layout.push, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hbq : ∀ b ∈ layout.pull, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hbc : ∀ b ∈ layout.count, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hfr : ∀ x ∈ [0, layout.logMemory, layout.logBytecode], x ≤ 30 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hnil : ∀ x ∈ ([] : List ℕ), x ≤ 30 := by simp
  rw [busSC.costEq P hP]
  have b1 := busLayoutC_cost P (by includes) [0, layout.logMemory, layout.logBytecode] layout.push
    (by simp) hfr hpu (fun b h ↦ (hbp b h).1)
  have b2 := busLayoutC_cost P (by includes) [0, layout.logMemory, layout.logBytecode] layout.pull
    (by simp) hfr hpl (fun b h ↦ (hbq b h).1)
  have b3 := busLayoutC_cost P (by includes) [] layout.count (by simp) hnil hco
    (fun b h ↦ (hbc b h).1)
  have hdep := busLayout_depth [0, layout.logMemory, layout.logBytecode] layout.push (by simp) hfr
    hpu (fun b h ↦ (hbp b h).1)
  have c1 := sampleNS_cost P (by includes) 4 s (by norm_num) h.1
  unfold busPrice
  rcases h1 : sampleNS 4 s with ⟨alphas, s1⟩
  obtain ⟨i1, -⟩ := sampleNS_inv 4 h
  have l1 := length_sampleNS 4 s
  rw [h1] at i1 l1
  simp only at i1 l1 ⊢
  have c2 := eqKernelC_cost P (by includes) alphas
  rw [l1] at c2
  have c3 := sampleSC_cost P (by includes) s1 i1.1
  rcases h2 : sampleS s1 with ⟨beta, s2⟩
  obtain ⟨i2, -⟩ := sampleS_inv i1
  rw [h2] at i2
  simp only at i2 ⊢
  have c4 := gkrSC_cost P (by includes)
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth (by omega) s2 i2
  have c4' := gkrPrice_mono hdep
  rcases h3 : gkrS (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth s2 with
    _ | ⟨⟨countRoot, point, treeValues⟩, s3⟩
  · simp only; omega
  simp only
  obtain ⟨i3, p3⟩ := gkrS_spec _ i2 h3
  simp only at i3 p3
  by_cases h0 : countRoot = 0
  · simp only [h0, ↓reduceIte]; omega
  simp only [h0, ↓reduceIte]
  have t1 := take_cost P (by includes) layout.logMemory point (by omega)
  have t2 := take_cost P (by includes) layout.logBytecode point (by omega)
  have c5 := readNS_cost P (by includes) 3 s3 (by norm_num) i3.1
  rcases h5 : readNS 3 s3 with _ | ⟨memory, s4⟩
  · simp only; split_ifs <;> omega
  simp only
  obtain ⟨i4, -⟩ := readNS_inv _ i3 h5
  have l4 := readNS_length _ _ h5
  simp only at l4
  have c6 := readSC_cost P (by includes) s4 i4.1
  rcases h6 : readS s4 with _ | ⟨memoryFinal, s5⟩
  · simp only; split_ifs <;> omega
  simp only
  obtain ⟨i5, -⟩ := readS_inv i4 h6
  have c7 := readSC_cost P (by includes) s5 i5.1
  rcases h7 : readS s5 with _ | ⟨bytecodeFinal, s6⟩
  · simp only; split_ifs <;> omega
  simp only
  have hml : (point.take layout.logMemory).length ≤ 30 := by rw [List.length_take]; omega
  have hbl' : (point.take layout.logBytecode).length ≤ 30 := by rw [List.length_take]; omega
  have z1 := listZipWith_le P (by includes)
    (fun column value ↦ (⟨column, point.take layout.logMemory, value⟩ : ColumnClaim))
    (.closure publicPhaseSC.lam0.costIdx [encodeValue (point.take layout.logMemory)])
    (fun a b ↦ RunsApp.of_spec (publicPhaseSC.lam0.costSpec P (by includes) _ a b)) 10 [0, 1, 2]
    memory (fun a _ b _ ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [publicPhaseSC.lam0.costEq P (by includes)]
      simp)
  have a1 := append_cost P (by includes) (List.zipWith (fun column value ↦
    (⟨column, point.take layout.logMemory, value⟩ : ColumnClaim)) [0, 1, 2] memory)
    [⟨3, point.take layout.logMemory, memoryFinal⟩, ⟨4, point.take layout.logBytecode, bytecodeFinal⟩]
  have hz1 : (List.zipWith (fun column value ↦
      (⟨column, point.take layout.logMemory, value⟩ : ColumnClaim)) [0, 1, 2] memory).length ≤ 3 := by
    rw [List.length_zipWith]; exact min_le_left _ _
  have m1 := map_cost P (by includes) ofK (.closure Recursion.ErasureCost.lanesOfC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (Recursion.ErasureCost.lanesOfC.lam0.costSpec P (by includes) a)) 7
    layout.bytecode (fun a _ ↦ by
      rw [appCost_fn, List.nil_append, Recursion.ErasureCost.lanesOfC.lam0.costEq P (by includes)]
      simp)
  have a2 := append_cost P (by includes) (point.take layout.logBytecode) alphas
  have c8 := multilinearEvalC_cost P (by includes) (layout.bytecode.map ofK)
    (point.take layout.logBytecode ++ alphas)
  have c8' : (point.take layout.logBytecode ++ alphas).length * (1100 * (layout.bytecode.map ofK).length
      + 30) ≤ 34 * (1100 * BL + 30) := by
    rw [List.length_map]
    exact Nat.mul_le_mul (by rw [List.length_append]; omega) (by omega)
  have hp2 : 2 ^ layout.logBytecode < 2 ^ 31 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c9 := gpowC_cost P (by includes) (2 ^ layout.logBytecode - 1) (by omega)
  have c10 := gpowC_cost P (by includes) 0 (by norm_num)
  have f1 := fingerprintsDC_cost P (by includes) (eqKernel alphas) memory
    (point.take layout.logMemory) (point.take layout.logBytecode)
    (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas)) (gpow 0) 1 1
    (by omega) (by omega)
  have f2 := fingerprintsDC_cost P (by includes) (eqKernel alphas) memory
    (point.take layout.logMemory) (point.take layout.logBytecode)
    (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas))
    (gpow (2 ^ layout.logBytecode - 1)) memoryFinal bytecodeFinal (by omega) (by omega)
  have r6 := replicate_cost P (by includes) ([{}, {}, {}] : List Form) 6 (by norm_num)
  have g0 := getD_cost_idx P (by includes) treeValues 0 0 (by norm_num)
  have g1 := getD_cost_idx P (by includes) treeValues 1 0 (by norm_num)
  have g2 := getD_cost_idx P (by includes) treeValues 2 0 (by norm_num)
  have hk : (eqKernel alphas).length = 16 := by rw [length_eqKernel, l1]; rfl
  have hf0 : FormRowsOk 0 (List.replicate 6 [{}, {}, {}]) := by
    intro row hr
    rw [List.eq_of_mem_replicate hr]
    refine ⟨by simp, fun f hf ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact ⟨le_rfl, fun t ht ↦ by simp at ht⟩
  have hfp1 : (fingerprintsD (eqKernel alphas) memory (point.take layout.logMemory)
      (point.take layout.logBytecode) (multilinearEval (layout.bytecode.map ofK)
        (point.take layout.logBytecode ++ alphas)) (gpow 0) 1 1).length ≤ 3 := by simp [fingerprintsD]
  have s1 := accumulateSideDC_cost P (by includes) (List.replicate 6 [{}, {}, {}]) 0 layout.push
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push) _ (eqKernel alphas) beta point
    (treeValues.getD 0 0) 0 (by norm_num) (by omega) (by omega) hf0 hbp (by omega)
    (busLayout_ok _ _ (by simp) hfr hpu (fun b h ↦ (hbp b h).1)) hfp1
  have s1' := sidePrice_mono (M' := 81 * 114) (n' := 57) (Nat.zero_le _) hpu
  have o1 := accumulateSideD_ok (List.replicate 6 [{}, {}, {}]) 0 layout.push
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push) (fingerprintsD (eqKernel alphas)
      memory (point.take layout.logMemory) (point.take layout.logBytecode)
      (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas)) (gpow 0) 1 1)
    (eqKernel alphas) beta point (treeValues.getD 0 0) 0 hf0 hbp
  rcases h8 : accumulateSideD (List.replicate 6 [{}, {}, {}]) 0 layout.push
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push) (fingerprintsD (eqKernel alphas)
      memory (point.take layout.logMemory) (point.take layout.logBytecode)
      (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas)) (gpow 0) 1 1)
    (eqKernel alphas) beta point (treeValues.getD 0 0) with ⟨forms1, total0⟩
  rw [h8] at o1
  simp only at o1 ⊢
  have hfp2 : (fingerprintsD (eqKernel alphas) memory (point.take layout.logMemory)
      (point.take layout.logBytecode) (multilinearEval (layout.bytecode.map ofK)
        (point.take layout.logBytecode ++ alphas)) (gpow (2 ^ layout.logBytecode - 1)) memoryFinal
        bytecodeFinal).length ≤ 3 := by simp [fingerprintsD]
  have s2 := accumulateSideDC_cost P (by includes) forms1 1 layout.pull
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull) _ (eqKernel alphas) beta point
    (treeValues.getD 1 0) _ (by norm_num) (by omega) (by omega) o1 hbq (by omega)
    (busLayout_ok _ _ (by simp) hfr hpl (fun b h ↦ (hbq b h).1)) hfp2
  have s2' := sidePrice_mono (M' := 81 * 114) (n' := 57)
    (show 0 + 81 * layout.push.length ≤ 81 * 114 by omega) hpl
  have o2 := accumulateSideD_ok forms1 1 layout.pull
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull) (fingerprintsD (eqKernel alphas)
      memory (point.take layout.logMemory) (point.take layout.logBytecode)
      (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas))
      (gpow (2 ^ layout.logBytecode - 1)) memoryFinal bytecodeFinal)
    (eqKernel alphas) beta point (treeValues.getD 1 0) _ o1 hbq
  rcases h9 : accumulateSideD forms1 1 layout.pull
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull) (fingerprintsD (eqKernel alphas)
      memory (point.take layout.logMemory) (point.take layout.logBytecode)
      (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas))
      (gpow (2 ^ layout.logBytecode - 1)) memoryFinal bytecodeFinal)
    (eqKernel alphas) beta point (treeValues.getD 1 0) with ⟨forms2, total1⟩
  rw [h9] at o2
  simp only at o2 ⊢
  have s3 := accumulateSideDC_cost P (by includes) forms2 2 layout.count (busLayout [] layout.count)
    [] [1] 0 point (treeValues.getD 2 0) _ (by norm_num) (by simp) (by omega) o2 hbc (by omega)
    (busLayout_ok _ _ (by simp) hnil hco (fun b h ↦ (hbc b h).1)) (by simp)
  have s3' := sidePrice_mono (M' := 81 * 114) (n' := 57)
    (show 0 + 81 * layout.push.length + 81 * layout.pull.length ≤ 81 * 114 by omega) hco
  rcases accumulateSideD forms2 2 layout.count (busLayout [] layout.count) [] [1] 0 point
    (treeValues.getD 2 0) with ⟨forms3, total2⟩
  have : (7 + 13) * layout.bytecode.length ≤ 20 * BL := Nat.mul_le_mul_left _ hbl
  simp only [List.length_cons, List.length_nil] at z1 a1
  have hp64 : 2 ^ layout.logBytecode < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [Nat.one_shiftLeft, limbs_of_lt hp64, limbs_of_lt (by omega : layout.logBytecode < 2 ^ 64),
    max_self]
  split_ifs <;> omega

end

end Recursion.NodeExtractor

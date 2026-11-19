/-
  Recursion.Seg.BusSecurity

  The bus phase's per-candidate bounds on a column reader: the fingerprint challenges, the roots
  and the boundary values.
-/

module

public import Recursion.Seg.BusAlgebra
public import LeanVM.Protocol.EndToEnd.Front.BusPhase

/-!
# The bus phase's per-candidate bounds on a column reader

leanVM's `Bus.challengeSecurity`, `Bus.rootsSecurity` and `Bus.valuesSecurity`
(`LeanVM.Protocol.BusSecurity`) on a column reader: an instance `I`, the columns of a candidate
read by `rd`, the Keccak predicate `ax`. The relations are leanVM's with the stack's columns read by
`rd` (`Read.linesRider`, `Read.leaves`, `Read.riders`, `Read.M3Holds`, `Read.commitSeam`,
`Read.afterChallenge`, `Read.busSeam`); item 8's relations at segment functions `σ`
(`RecursionStatement/Seg/Relations`) are them at `colAt σ` and `aux σ` (`leaves_eq`, `riders_eq`,
`afterChallenge_eq`, `busSeam_eq`, `m3Holds_eq`). The proofs are leanVM's on the reader
(`Recursion.Seg.BusAlgebra`):

* `ab_card_le`: from a candidate outside the relation of the stack's root, the fingerprint
  challenges leading into `Read.afterChallenge` are at most a fraction `4 · 2^μ_bus / |E|`
  (`card_afterChallenge_le`);
* `roots_keep`: a nonzero count root carries doom after the challenges to doom on the grand
  product's input relation (`roots_reflect`, through `ridersZero_iff`);
* `values_keep`: the boundary values carry doom on its output relation to doom on the bus seam
  (`values_reflect`, through `sum_forms_eq_total_iff` and `riders_vanish_iff`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Bus
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open CompPoly CPoly CMlPolynomialEval
open scoped NNReal ENNReal

@[expose] public section

variable {I : M3Instance} (rd : Column I.μ → (c : I.ColumnId) → Column (I.κ c))
  (ax : Column I.μ → Prop) [DecidablePred ax]

namespace Read

/-- `Bus.linesRider` on the reader: the public lines and the Keccak predicate `ax`. -/
def linesRider (input : I.Stmt) (q : Column I.μ) : Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ :=
  ⟨⟨0, Nat.succ_pos _⟩, #v[if PublicLinesHold I (rd q) input ∧ ax q then 0 else 1]⟩

/-- `Bus.leaves` on the reader. -/
def leaves (x : Data I) (o : ∀ i, TheOracle I i) : Fin 3 → CMlPolynomialEval E I.μBus :=
  fun k ↦ sideLeaves I (rd (theStack o)) k x.2.1 x.2.2

/-- `Bus.riders` on the reader. -/
def riders (x : Data I) (o : ∀ i, TheOracle I i) :
    List (Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ) :=
  constraintRiders I (rd (theStack o)) ++ [linesRider rd ax x.1 (theStack o)]

/-- `M3Holds` on the reader. -/
def M3Holds (input : I.Stmt) (q : Column I.μ) : Prop :=
  ConstraintsVanish I (rd q) ∧ Balanced I (rd q) ∧ CountsNonzero I (rd q) ∧
    PublicLinesHold I (rd q) input ∧ ax q

/-- `Seam.commit` on the reader. -/
def commitSeam : Set ((I.Stmt × ∀ i, TheOracle I i) × Unit) :=
  {p | M3Holds rd ax p.1.1 (theStack p.1.2)}

/-- `Bus.afterChallenge` on the reader. -/
def afterChallenge : Set ((Data I × ∀ i, TheOracle I i) × Unit) :=
  {p | (∏ x : Fin (2 ^ I.μBus), (leaves rd p.1.1 p.1.2 0)[x]) =
      ∏ x : Fin (2 ^ I.μBus), (leaves rd p.1.1 p.1.2 1)[x] ∧
    (∏ x : Fin (2 ^ I.μBus), (leaves rd p.1.1 p.1.2 2)[x]) ≠ 0 ∧
    ConstraintsVanish I (rd (theStack p.1.2)) ∧
    PublicLinesHold I (rd (theStack p.1.2)) p.1.1.1 ∧ ax (theStack p.1.2)}

/-- `Seam.bus` on the reader. -/
def busSeam : Set (((I.Stmt × BusOut I) × ∀ i, TheOracle I i) × Unit) :=
  {p | (∀ j : I.SumcheckTables, ∀ C ∈ I.constraints j.1,
      evalMle (virtualTable I (rd (theStack p.1.2)) j.1 C) (I.lowPoint p.1.1.2.point j) = 0) ∧
    (∀ side, ∑ j : I.SumcheckTables,
      formEval I (rd (theStack p.1.2)) (p.1.1.2.forms side j) (I.lowPoint p.1.1.2.point j) =
        p.1.1.2.totals side) ∧
    (∀ c ∈ p.1.1.2.columns.toList, Seg.Holds I (rd (theStack p.1.2)) c) ∧
    PublicLinesHold I (rd (theStack p.1.2)) p.1.1.1 ∧ ax (theStack p.1.2)}

end Read

/-! ## Riders -/

theorem linesRider_zero_iff (input : I.Stmt) (q : Column I.μ) :
    (∀ i : Fin (2 ^ ((Read.linesRider rd ax input q).1 : ℕ)),
        (Read.linesRider rd ax input q).2[i] = 0) ↔
      PublicLinesHold I (rd q) input ∧ ax q := by
  by_cases hl : PublicLinesHold I (rd q) input ∧ ax q
  · refine iff_of_true (fun i ↦ ?_) hl
    obtain ⟨i, hi⟩ := i
    have hi0 : i = 0 := by simpa [Read.linesRider] using hi
    subst hi0
    simp only [Read.linesRider, hl]
    rfl
  · refine iff_of_false (fun h0 ↦ ?_) hl
    have := h0 ⟨0, Nat.two_pow_pos _⟩
    simp only [Read.linesRider, hl, ite_false] at this
    exact one_ne_zero this

theorem evalMle_linesRider (input : I.Stmt) (q : Column I.μ) (ζ : Vector E I.μBus) :
    evalMle (Read.linesRider rd ax input q).2 (Gkr.lowPoint ζ (Read.linesRider rd ax input q).1) =
      if PublicLinesHold I (rd q) input ∧ ax q then 0 else 1 :=
  rfl

/-- Every rider is zero exactly when the constraints vanish, the public lines hold and the
Keccak predicate holds (`ridersZero_iff`). -/
theorem ridersZero_iff (h : Conditions I) (x : Data I) (o : ∀ i, TheOracle I i) :
    Gkr.RidersZero I.μBus (Read.riders rd ax) x o ↔
      ConstraintsVanish I (rd (theStack o)) ∧ PublicLinesHold I (rd (theStack o)) x.1 ∧
        ax (theStack o) := by
  simp only [Gkr.RidersZero, Read.riders, List.mem_append, List.mem_singleton, or_imp,
    forall_and, forall_eq]
  rw [linesRider_zero_iff]
  refine and_congr ⟨fun hz j C hC ↦ ?_, fun hc r hr ↦ ?_⟩ Iff.rfl
  · have hj : I.τ j ≤ I.μBus := h.constrained j (List.ne_nil_of_mem hC)
    refine (virtualTable_zero_iff (rd (theStack o)) j C).mp fun y ↦
      hz ⟨⟨I.τ j, Nat.lt_succ_of_le hj⟩, virtualTable I (rd (theStack o)) j C⟩ ?_ y
    simp only [constraintRiders, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨j, by rw [dite_eq_left hj]; exact List.mem_map_of_mem hC⟩
  · simp only [constraintRiders, List.mem_flatMap, List.mem_finRange, true_and] at hr
    obtain ⟨j, hr⟩ := hr
    split at hr
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      exact (virtualTable_zero_iff (rd (theStack o)) j C).mpr (hc j C hC)
    · cases hr

/-- Every rider vanishes at the low coordinates of a point exactly when the constraints of the
tables that fit do, and the public lines and the Keccak predicate hold (`riders_vanish_iff`). -/
theorem riders_vanish_iff (x : Data I) (o : ∀ i, TheOracle I i) (ζ : Vector E I.μBus) :
    (∀ r ∈ Read.riders rd ax x o, evalMle r.2 (Gkr.lowPoint ζ r.1) = 0) ↔
      (∀ j (hj : I.τ j ≤ I.μBus), ∀ C ∈ I.constraints j,
        evalMle (virtualTable I (rd (theStack o)) j C)
          (Gkr.lowPoint ζ ⟨I.τ j, Nat.lt_succ_of_le hj⟩) = 0) ∧
        PublicLinesHold I (rd (theStack o)) x.1 ∧ ax (theStack o) := by
  simp only [Read.riders, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  rw [evalMle_linesRider]
  refine and_congr ⟨fun h j hj C hC ↦
    h ⟨⟨I.τ j, Nat.lt_succ_of_le hj⟩, virtualTable I (rd (theStack o)) j C⟩ ?_,
    fun h r hr ↦ ?_⟩ ?_
  · simp only [constraintRiders, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨j, by rw [dite_eq_left hj]; exact List.mem_map_of_mem hC⟩
  · simp only [constraintRiders, List.mem_flatMap, List.mem_finRange, true_and] at hr
    obtain ⟨j, hr⟩ := hr
    split at hr
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      exact h j ‹_› C hC
    · cases hr
  · by_cases hl : PublicLinesHold I (rd (theStack o)) x.1 ∧ ax (theStack o)
    · simp [hl]
    · simp [hl]

/-! ## The challenges -/

private theorem natCard_E : Nat.card E = 2 ^ 192 := by
  rw [Nat.card_eq_fintype_card, card_E]

/-- From a candidate outside the relation of the stack's root, at most `4 · 2^μ_bus · |E|⁴`
challenges `(α, β)` lead into `afterChallenge` (`card_afterChallenge_le`). -/
theorem card_afterChallenge_le (h : Conditions I) (x : I.Stmt) (o : ∀ i, TheOracle I i)
    (hs : ¬ Read.M3Holds rd ax x (theStack o)) :
    Nat.card {ab : (Fin 4 → E) × E // (((x, ab), o), ()) ∈ Read.afterChallenge rd ax} ≤
      4 * 2 ^ I.μBus * (2 ^ 192) ^ 4 := by
  rw [← natCard_E]
  by_cases hrest : CountsNonzero I (rd (theStack o)) ∧ ConstraintsVanish I (rd (theStack o)) ∧
      PublicLinesHold I (rd (theStack o)) x ∧ ax (theStack o)
  · have hb : ¬ Balanced I (rd (theStack o)) := fun hb ↦
      hs ⟨hrest.2.1, hb, hrest.1, hrest.2.2.1, hrest.2.2.2⟩
    have hne : (tuples I (rd (theStack o)) .push : Multiset (Vector K 16)) ≠
        (tuples I (rd (theStack o)) .pull : Multiset (Vector K 16)) :=
      fun he ↦ hb (Multiset.coe_eq_coe.mp he)
    have hP : (sidePadTuples I (rd (theStack o)) .push : Multiset (Vector K 16)).card +
        (tuples I (rd (theStack o)) .push : Multiset (Vector K 16)).card ≤ 2 ^ I.μBus := by
      rw [Multiset.coe_card, Multiset.coe_card, length_side (rd (theStack o)) (k := 0) rfl,
        ← blocks_total]
      exact push_fits I
    have hQ : (sidePadTuples I (rd (theStack o)) .pull : Multiset (Vector K 16)).card +
        (tuples I (rd (theStack o)) .pull : Multiset (Vector K 16)).card ≤ 2 ^ I.μBus := by
      rw [Multiset.coe_card, Multiset.coe_card, length_side (rd (theStack o)) (k := 1) rfl]
      exact h.pull_fits
    refine (Finite.card_le_of_embedding (Subtype.impEmbedding _ _ fun ab hab ↦ ?_)).trans
      (card_paddedSideProduct_collision_le hne (fun u hu ↦ padTuple_ne_zero _ h hu)
        (fun u hu ↦ padTuple_ne_zero _ h hu) hP hQ)
    have hprod := hab.1
    change ∏ y : Fin (2 ^ I.μBus), (sideLeaves I (rd (theStack o)) 0 ab.1 ab.2)[y] =
      ∏ y : Fin (2 ^ I.μBus), (sideLeaves I (rd (theStack o)) 1 ab.1 ab.2)[y] at hprod
    rw [prod_pushLeaves, prod_pullLeaves _ h] at hprod
    exact hprod
  · have : IsEmpty {ab : (Fin 4 → E) × E // (((x, ab), o), ()) ∈ Read.afterChallenge rd ax} :=
      ⟨fun ab ↦ hrest ⟨countsNonzero_of_prod _ h _ _ ab.2.2.1, ab.2.2.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private theorem challenge_error_eq (μ : ℕ) :
    ((4 * 2 ^ μ * (2 ^ 192) ^ 4 : ℕ) : ℝ≥0) / (Nat.card ((Fin 4 → E) × E) : ℝ≥0) =
      overE (4 * 2 ^ μ) := by
  rw [← natCard_E]
  have hE : (Nat.card E : ℝ≥0) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  rw [overE, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  push_cast
  rw [mul_comm ((Nat.card E : ℝ≥0) ^ 4) (Nat.card E : ℝ≥0),
    mul_div_mul_right _ _ (pow_ne_zero 4 hE)]

/-- The challenges' typed security half on the reader (`Bus.challengeSecurity`). -/
def challengeSecurity (h : Conditions I) :
    Typed.Security (challengeStep I) (Read.commitSeam rd ax) (Read.afterChallenge rd ax)
      (Typed.drawErrors _ (overE (4 * 2 ^ I.μBus))) :=
  (Typed.sampleChallengeSecurity (4 * 2 ^ I.μBus * (2 ^ 192) ^ 4) fun x o _ ↦
    Typed.card_badChallenge_le_of_unit _ x o fun hs ↦
      by exact card_afterChallenge_le rd ax h x o hs).mono
      (by exact ⟨le_of_eq (challenge_error_eq _), fun _ ↦ trivial⟩)

open Classical in
/-- **From a candidate outside the relation of the stack's root, the fingerprint challenges that
satisfy `afterChallenge` are at most a fraction `4 · 2^μ_bus / |E|`** (`ab_card_le`). -/
theorem ab_card_le (hI : Conditions I) (input : I.Stmt) (o : ∀ i, TheOracle I i)
    (ho : ((input, o), ()) ∉ Read.commitSeam rd ax) :
    (Fintype.card ((Fin 4 → E) × E) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ab ↦
      (((input, ab), o), ()) ∈ Read.afterChallenge rd ax).card : ℝ≥0∞) ≤
        (overE (4 * 2 ^ I.μBus) : ℝ≥0∞) := by
  have h := Typed.sample_escape (challengeSecurity rd ax hI) input o
    (fun w hw ↦ by cases w; exact ho hw) rfl
  have h : Pr{let c ← $ᵗ ((Fin 4 → E) × E)}[(((input, c), o), ()) ∈ Read.afterChallenge rd ax] ≤
      (overE (4 * 2 ^ I.μBus) : ℝ≥0∞) :=
    le_trans (prEvent_mono _ _ _ fun c hc ↦ ⟨(), hc⟩) h
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv, mul_comm] at h
  exact h

/-! ## The roots -/

/-- A root that passes the check and is the product of its leaves makes the count product
nonzero, and one root for push and pull makes their products agree (`roots_reflect`). -/
theorem roots_reflect (h : Conditions I) (x : Data I) (o : ∀ i, TheOracle I i) (r : E × E)
    (hc : r.2 ≠ 0)
    (hout : (((x, ![r.1, r.1, r.2]), o), ()) ∈
      Gkr.relIn 3 I.μBus (Read.leaves rd) (Read.riders rd ax)) :
    ((x, o), ()) ∈ Read.afterChallenge rd ax := by
  obtain ⟨hz, hroots⟩ := hout
  obtain ⟨hcons, hl, ha⟩ := (ridersZero_iff rd ax h x o).mp hz
  have h0 : r.1 = ∏ i : Fin (2 ^ I.μBus), (Read.leaves rd x o 0)[i] := hroots 0
  have h1 : r.1 = ∏ i : Fin (2 ^ I.μBus), (Read.leaves rd x o 1)[i] := hroots 1
  have h2 : r.2 = ∏ i : Fin (2 ^ I.μBus), (Read.leaves rd x o 2)[i] := hroots 2
  rw [h2] at hc
  exact ⟨h0.symm.trans h1, hc, hcons, hl, ha⟩

/-- **The roots' message keeps doom** (`roots_keep`). -/
theorem roots_keep (hI : Conditions I) {C : Set (∀ i, TheOracle I i)} {data : Data I}
    (hpre : RelDoom C (Read.afterChallenge rd ax) data) (shared count : E) (hc : count ≠ 0) :
    RelDoom C (Gkr.relIn 3 I.μBus (Read.leaves rd) (Read.riders rd ax))
      (data, ![shared, shared, count]) :=
  fun o ho hout ↦ hpre o ho (roots_reflect rd ax hI data o (shared, count) hc hout)

/-! ## The boundary values -/

/-- The boundary claims force the values sent, the forms summing to the totals then force the
leaf claims, and the zerocheck clause the riders' vanishing (`values_reflect`). -/
theorem values_reflect (h : Conditions I) (ℓ : Gkr.LayerStmt (Data I) E 3 I.μBus)
    (o : ∀ i, TheOracle I i) (vals : Vector E I.busClaims)
    (hout : (((ℓ.1.1, busOut h ℓ vals), o), ()) ∈ Read.busSeam rd ax) :
    ((ℓ, o), ()) ∈ Gkr.relOut 3 I.μBus (Read.leaves rd) (Read.riders rd ax) := by
  obtain ⟨hzero, hforms, hclaims, hl, ha⟩ := hout
  have hvals : ∀ i : Fin I.busClaims, vals[i] = eval₂Mle
      (rd (theStack o) I.boundaryColumns[i]).values (algebraMap K E)
      (columnPoint h ℓ.2.1 i) := fun i ↦
    (hclaims ⟨I.boundaryColumns[i], columnPoint h ℓ.2.1 i, vals[i]⟩
      (by simp only [busOut, Vector.toList_ofFn, List.mem_ofFn]; exact ⟨i, rfl⟩)).symm
  refine ⟨fun k ↦ (sum_forms_eq_total_iff _ h k _ _ _ _ _ hvals).mp (hforms k),
    (riders_vanish_iff rd ax ℓ.1 o ℓ.2.1).mpr ⟨fun j hj C hC ↦ ?_, hl, ha⟩⟩
  have := hzero ⟨j, Or.inl (List.ne_nil_of_mem hC)⟩ C hC
  rwa [show (busOut h ℓ vals).point = point h ℓ.2.1 from rfl, lowPoint_point] at this

/-- **The boundary values keep doom** (`values_keep`). -/
theorem values_keep (hI : Conditions I) {C : Set (∀ i, TheOracle I i)}
    {ℓ : Gkr.LayerStmt (Data I) E 3 I.μBus}
    (hpre : RelDoom C (Gkr.relOut 3 I.μBus (Read.leaves rd) (Read.riders rd ax)) ℓ)
    (vals : Vector E I.busClaims) :
    RelDoom C (Read.busSeam rd ax) (ℓ.1.1, busOut hI ℓ vals) :=
  fun o ho hout ↦ hpre o ho (values_reflect rd ax hI ℓ o vals hout)

/-! ## At two segment functions -/

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes)

theorem leaves_eq : Seg.leaves σ prog s = Read.leaves (colAt σ prog s) := rfl

theorem riders_eq : Seg.riders σ prog s = Read.riders (colAt σ prog s) (aux σ (inst prog s)) :=
  rfl

theorem afterChallenge_eq :
    Seg.afterChallenge σ prog s = Read.afterChallenge (colAt σ prog s) (aux σ (inst prog s)) :=
  rfl

theorem busSeam_eq :
    Seg.busSeam σ prog s = Read.busSeam (colAt σ prog s) (aux σ (inst prog s)) := rfl

theorem m3Holds_eq (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    Seg.M3Holds σ prog s input q ↔ Read.M3Holds (colAt σ prog s) (aux σ (inst prog s)) input q :=
  Iff.rfl

end
end Recursion.Seg

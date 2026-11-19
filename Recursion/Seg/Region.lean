/-
  Recursion.Seg.Region

  The Keccak predicate at two segment functions along the table sumcheck: leanVM's laws of
  `M3Instance.auxStage`.
-/

module

public import Recursion.Seg.TableSpec

/-!
# The Keccak predicate at two segment functions along a point

leanVM's laws of the Keccak predicate along the table sumcheck (`Spine/KeccakZero.lean`) at
segment functions `σ`: with nothing bound it is the predicate (`holdsOn_nil`, `auxStage_nil`),
with everything bound it is the predicate at the point (`auxStage_full`), and a failing stage
passes after a fresh challenge at one value at most (`card_auxStage_push_le`). The proofs are
leanVM's: they read the region's difference `delta σ` only as a table of field elements, zero
exactly where the committed middle state is segment `0` of the input state. `stageLaws σ I`
bundles them for the table sumcheck on a reader (`Recursion.Seg.TableSpec`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakZero

@[expose] public section

variable (σ : Segments)

/-- With nothing bound, the Keccak predicate along a point at `σ` is the Keccak predicate at `σ`
(`KeccakRegion.holdsOn_nil`). -/
theorem holdsOn_nil {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) :
    HoldsOn σ r c [] ↔ regionHolds σ r c := by
  unfold HoldsOn regionHolds
  simp only [zeroOnHi_nil, delta]
  constructor
  · intro h x
    have hl : ∀ l : Fin 25, r.word c (25 + l) x = stateLanes (σ 0 (r.state c 0 x)) l :=
      fun l ↦ by
        have := h l x.val x.isLt
        rw [dite_eq_left x.isLt, sub_eq_zero] at this
        exact (ofK_injective this).symm
    rw [← laneState_stateLanes (σ 0 (r.state c 0 x))]
    unfold KeccakRegion.state
    refine congrArg laneState ?_
    funext l
    exact hl l
  · intro h l x hx
    rw [dite_eq_left hx, sub_eq_zero]
    refine congrArg ofK ?_
    rw [← h ⟨x, hx⟩]
    simp only [KeccakRegion.state, stateLanes_laneState]

variable (I : M3Instance)

/-- Before the first challenge, the Keccak predicate at `σ` (`M3Instance.auxStage_nil`). -/
theorem auxStage_nil (q : Column I.μ) : auxStage σ I [] q ↔ aux σ I q := by
  simp only [auxStage, aux, List.drop_nil, List.reverse_nil, holdsOn_nil]

/-- After the last challenge, the Keccak predicate at `σ` at the point, the challenges reversed
(`M3Instance.auxStage_full`). -/
theorem auxStage_full (q : Column I.μ) {ch : List E} (hch : ch.length = I.τmax) :
    auxStage σ I ch q ↔ auxAt σ I ch.reverse q := by
  unfold auxStage auxAt
  refine forall₂_congr fun r _ ↦ ?_
  rw [List.reverse_drop, hch, show I.τmax - (I.τmax - r.logSteps) = min r.logSteps I.τmax by
    omega]

/-- **A failing Keccak predicate at `σ` passes after a fresh challenge at one value at most**
(`M3Instance.card_auxStage_push_le`). -/
theorem card_auxStage_push_le (q : Column I.μ) {ch : List E} (hch : ch.length < I.τmax)
    (hne : ¬ auxStage σ I ch q) : Nat.card {x : E // auxStage σ I (ch ++ [x]) q} ≤ 1 := by
  unfold auxStage at hne ⊢
  rcases hk : I.keccak with _ | r
  · exact absurd (fun r hr ↦ by simp [hk] at hr) hne
  · simp only [hk, Option.mem_def, Option.some.injEq, forall_eq'] at hne ⊢
    by_cases hlt : ch.length < I.τmax - r.logSteps
    · have hd : ∀ x : E, (ch ++ [x]).drop (I.τmax - r.logSteps) = [] := fun x ↦
        List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_singleton]; omega)
      have hd' : ch.drop (I.τmax - r.logSteps) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd'] at hne
      simp only [hd]
      have : IsEmpty {x : E // HoldsOn σ r (I.keccakColumn r q) [].reverse} :=
        ⟨fun x ↦ hne x.2⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have hd : ∀ x : E, ((ch ++ [x]).drop (I.τmax - r.logSteps)).reverse =
          x :: (ch.drop (I.τmax - r.logSteps)).reverse := fun x ↦ by
        rw [List.drop_append_of_le_length (by omega), List.reverse_append]
        rfl
      simp only [hd]
      exact card_forall_zeroOnHi_cons_le _
        (by simp only [List.length_reverse, List.length_drop]; omega) hne

/-- **The laws of the Keccak predicate at `σ` along the table sumcheck.** -/
theorem stageLaws : StageLaws (aux σ I) (auxStage σ I) (auxAt σ I) where
  nil q := auxStage_nil σ I q
  full q _ hch := auxStage_full σ I q hch
  card_push_le q _ hch hne := card_auxStage_push_le σ I q hch hne

end
end Recursion.Seg

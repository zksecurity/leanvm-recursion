/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.BadEvents
public import LeanVmSecurity.Compose.MaskedMle
public import LeanVmSecurity.Keccak.Gkr.StateImages

/-! Executable affine restriction events for the segment and lane draws. -/

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compose
open Interaction.Oracle.Security.StandardBcs OracleComp
open scoped ENNReal

/-- A multilinear discrepancy table and the fixed coordinates preceding one initial draw. -/
structure InitialInput (p : ℕ) where
  /-- Fixed candidate's Boolean discrepancy values. -/
  values : Fin (2 ^ (p + 10)) → E
  /-- Already assigned coordinates. -/
  fixed : Fin (p + 10) → Option E
  /-- The coordinate being sampled. -/
  coordinate : Fin (p + 10)

/-- The affine event simultaneously repairs every remaining Boolean residual of the candidate. -/
def InitialInput.Bad {p : ℕ} (data : InitialInput p) (r : E) : Prop :=
  ¬ ZeroOn (mle data.values) data.fixed ∧
    ZeroOn (mle data.values) (Function.update data.fixed data.coordinate (some r))

/-- Initial restriction badness is decided on finite mixed Boolean grids. -/
instance {p : ℕ} (data : InitialInput p) (r : E) : Decidable (data.Bad r) := by
  unfold InitialInput.Bad
  letI (mask : Fin (p + 10) → Option E) : Decidable (ZeroOn (mle data.values) mask) :=
    decidable_of_iff (MleGrid data.values mask) (zeroOn_mle_iff_grid _ _).symm
  infer_instance

/-- Initial draws retain their one-root bound with the finite restriction checker. -/
def initialSchema [SampleableType E] (p : ℕ) : BadSchema E where
  Input := InitialInput p
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad := InitialInput.Bad
  check data r := decide (data.Bad r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE 1)
  bad_bound data _ := by
    have bound := zeroOn_coordinate_le (mle data.values)
      (by
        simpa only [mle_eq_eval] using coordinateDegree_eval
          (MvPolynomial.MLE' data.values) (tablePolynomial_degree data.values))
      data.fixed data.coordinate
    rw [uniformField_prEvent] at bound
    rw [SampleableType.prEvent_uniformSample_inst_irrel _
      (inferInstance : SampleableType E)] at bound
    convert bound using 1
    · congr 1
    · simp only [Erased.out_mk, overE, Nat.cast_one]

/-- Only earlier initial coordinates enter the current partial assignment. -/
def initialInput {p : ℕ} (q : Witness p) (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (t : Transcript E p)
    (i : Fin (p + 10)) : InitialInput p :=
  ⟨initialTable x output q,
    fun j => if j.val < i.val then some (initialPoint t j) else none, i⟩

/-- Initial restriction checks share one materialized candidate discrepancy cube. -/
def initialInputCached {p : ℕ} (q : Witness p) (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (t : Transcript E p)
    (i : Fin (p + 10)) : InitialInput p :=
  let image := initialImage x output q
  ⟨(fun w => image[w.val]),
    fun j => if j.val < i.val then some (initialPoint t j) else none, i⟩

/-- Shared initial images preserve the exact finite restriction input. -/
@[csimp] theorem initialInput_code : @initialInput = @initialInputCached := by
  funext p q x output t i
  exact congrArg (fun values => (⟨values,
    (fun j => if j.val < i.val then some (initialPoint t j) else none), i⟩ : InitialInput p))
    (funext fun w => (initialImage_get x output q w).symm)

/-- A fixed authored initial escape lies in the computable affine restriction event. -/
theorem initial_escape_subset {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (i : Fin (p + 10)) (history : List (List E)) (length : history.length = i.val)
    (source : (cuts p)[history.length]? = some (.start i.val))
    (target : (cuts p)[history.length + 1]? = some (.start (i.val + 1)))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q) :
    (initialInput q x output canonical i).Bad r := by
  have nextCut : (cuts p)[(history ++ [[r]]).length]? = some (.start (i.val + 1)) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using target
  obtain ⟨t, ht, accepted, good⟩ := (prefixClaim_at x output _ q _ nextCut).mp escape.2
  have ht' : history <+: transcriptMessages t := (List.prefix_append history _).trans ht
  have same (j : Fin (p + 10)) (earlier : j.val < i.val) :
      initialPoint t j = initialPoint canonical j :=
    prefix_initial_fixed t canonical history ht' authored j (by omega)
  constructor
  · intro zero
    apply escape.1
    apply (prefixClaim_at x output history q _ source).mpr
    refine ⟨t, ht', accepted, fun point agrees => ?_⟩
    apply (initialIdentity_iff_zero x output q point).mpr
    apply zero
    intro j scalar known
    change (if j.val < i.val then some (initialPoint canonical j) else none) = some scalar at known
    split at known
    · rename_i earlier
      exact (agrees j earlier).trans ((same j earlier).trans (Option.some.inj known))
    · contradiction
  · intro point agrees
    apply (initialIdentity_iff_zero x output q point).mp
    apply good
    intro j bounded
    by_cases current : j = i
    · subst j
      have assigned := agrees i r (Function.update_self _ _ _)
      have wire := authored_next_scalar history r t ht
      rw [length, transcriptMessages_get_initial] at wire
      exact assigned.trans (List.singleton_inj.mp (Option.some.inj wire)).symm
    · have earlier : j.val < i.val := by have := j.isLt; have := i.isLt; omega
      have assigned := agrees j (initialPoint canonical j) (by
        simp only [initialInput, Function.update_of_ne current, earlier, ite_true])
      exact assigned.trans (same j earlier).symm

end LeanVmSecurity.Keccak.Gkr

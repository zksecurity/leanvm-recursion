/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.ClassicalDecoder

/-! The production WHIR ladder: six initial variables, four subsequent variables,
at most five plaintext variables, and inverse-rate exponents `r`, `r + 3`, `r + 6`, ... . -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field

noncomputable section

/-- The reduced-rate Johnson slack expressed relative to the dimension rate used by WHIR. -/
def johnsonSlack (vars rate m : ℕ) : ℝ :=
  Real.sqrt (((2 ^ vars - 1 : ℕ) : ℝ) / 2 ^ (vars + rate)) *
    (1 + 1 / (m : ℝ)) - Real.sqrt ((2 ^ vars : ℝ) / 2 ^ (vars + rate))

/-- One level's integer Johnson search result.
The inequalities are exactly the slack conditions of `Whir.LevelSecurity.Valid`. -/
structure JohnsonChoice (vars rate : ℕ) where
  /-- Integer selected by the reduced-rate Johnson search. -/
  m : ℕ
  /-- The radius lies strictly inside the dimension-rate Johnson radius. -/
  positive : 0 < johnsonSlack vars rate m
  /-- The analysis radius is positive. -/
  gap : johnsonSlack vars rate m <
    1 - Real.sqrt ((2 ^ vars : ℝ) / 2 ^ (vars + rate))

/-- Search results are needed only at positive-rate levels with at least two variables. -/
abbrev JohnsonChoices := ∀ vars rate : ℕ, 2 ≤ vars → 0 < rate → JohnsonChoice vars rate

/-- Three is an admissible reduced-rate Johnson integer at every level of the ladder. -/
theorem johnsonSlack_three (vars rate : ℕ) (hv : 2 ≤ vars) (hr : 0 < rate) :
    0 < johnsonSlack vars rate 3 ∧ johnsonSlack vars rate 3 <
      1 - Real.sqrt ((2 ^ vars : ℝ) / 2 ^ (vars + rate)) := by
  have hpow : (4 : ℕ) ≤ 2 ^ vars := by
    simpa only [show (2 ^ 2 : ℕ) = 4 by decide] using
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv
  have hpowR : (4 : ℝ) ≤ 2 ^ vars := by exact_mod_cast hpow
  have hN : (0 : ℝ) < 2 ^ (vars + rate) := by positivity
  have hNrate : (2 : ℝ) * 2 ^ vars ≤ 2 ^ (vars + rate) := by
    rw [pow_add]
    have : (2 : ℝ) ≤ 2 ^ rate := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    nlinarith [show (0 : ℝ) < 2 ^ vars by positivity]
  let D : ℝ := (2 ^ vars : ℝ) / 2 ^ (vars + rate)
  let R : ℝ := ((2 ^ vars - 1 : ℕ) : ℝ) / 2 ^ (vars + rate)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDhalf : D ≤ 1 / 2 := by
    dsimp [D]
    apply (div_le_iff₀ hN).mpr
    linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRD : R ≤ D := by
    dsimp [R, D]
    apply div_le_div_of_nonneg_right _ hN.le
    exact_mod_cast Nat.sub_le (2 ^ vars) 1
  have hRlower : 3 * D ≤ 4 * R := by
    dsimp [D, R]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ vars), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    apply (le_of_mul_le_mul_right _ hN)
    field_simp
    nlinarith
  have hsD := Real.sqrt_nonneg D
  have hsR := Real.sqrt_nonneg R
  have hsDsq := Real.sq_sqrt hD.le
  have hsRsq := Real.sq_sqrt hR
  have hpos : 0 < (4 / 3 : ℝ) * Real.sqrt R - Real.sqrt D := by
    by_contra h
    have hle : (4 / 3 : ℝ) * Real.sqrt R ≤ Real.sqrt D := by linarith
    have := mul_self_le_mul_self (by positivity : 0 ≤ (4 / 3 : ℝ) * Real.sqrt R) hle
    nlinarith
  have hgap : (4 / 3 : ℝ) * Real.sqrt R < 1 := by nlinarith
  change 0 < Real.sqrt R * (1 + 1 / (3 : ℝ)) - Real.sqrt D ∧
    Real.sqrt R * (1 + 1 / (3 : ℝ)) - Real.sqrt D < 1 - Real.sqrt D
  constructor <;> nlinarith

/-- A universally admissible Johnson choice for the production ladder. -/
def standardChoices : JohnsonChoices := fun vars rate hv hr =>
  { m := 3
    positive := (johnsonSlack_three vars rate hv hr).1
    gap := (johnsonSlack_three vars rate hv hr).2 }

/-- The level's dimension-rate security parameter, at the production reduced-rate radius. -/
def JohnsonChoice.security {vars rate : ℕ} (choice : JohnsonChoice vars rate) :
    Whir.LevelSecurity := ⟨johnsonSlack vars rate choice.m⟩

/-- An admissible search result discharges the level security contract. -/
theorem JohnsonChoice.valid {vars rate : ℕ} (choice : JohnsonChoice vars rate)
    (hv : 0 < vars) (hr : 0 < rate) (hd : vars + rate ≤ 64) :
    choice.security.Valid (Pcs.encoding vars rate hd) :=
  ⟨hv, hr, hd, choice.positive, choice.gap⟩

/-- The converted security parameter has exactly the production reduced-rate radius. -/
theorem JohnsonChoice.radius {vars rate : ℕ} (choice : JohnsonChoice vars rate)
    (hd : vars + rate ≤ 64) :
    Whir.radius (Pcs.encoding vars rate hd) choice.security =
      1 - Real.sqrt (((2 ^ vars - 1 : ℕ) : ℝ) / 2 ^ (vars + rate)) -
        Real.sqrt (((2 ^ vars - 1 : ℕ) : ℝ) / 2 ^ (vars + rate)) / (choice.m : ℝ) := by
  dsimp [Whir.radius, Whir.dimensionRate, JohnsonChoice.security, johnsonSlack, Pcs.encoding]
  ring

/-- Inverse-rate exponent of the first encoded level. -/
def scheduleRate : {vars : ℕ} → Whir.Schedule K vars → ℕ
  | _, .last _ _ encoding _ => encoding.rate
  | _, .more _ encoding _ _ => encoding.rate

/-- The query counts consumed by each level, in transcript order. -/
def scheduleQueries : {vars : ℕ} → Whir.Schedule K vars → List ℕ
  | _, .last _ _ _ queries => [queries]
  | _, .more _ _ queries next => queries :: scheduleQueries next

/-- Transporting a schedule's dimension preserves its query ladder. -/
@[simp] theorem scheduleQueries_cast {a b : ℕ} (h : a = b) (schedule : Whir.Schedule K a) :
    scheduleQueries (h ▸ schedule) = scheduleQueries schedule := by
  subst b
  rfl

/-- An encoded schedule with both encoding contracts and a correct classical initial decoder. -/
structure CertifiedSchedule (vars rate : ℕ) where
  /-- The actual nonempty WHIR schedule. -/
  schedule : Whir.Schedule K vars
  /-- One dimension-rate slack per encoded level. -/
  security : Whir.SecurityParameters schedule
  /-- All encoded levels satisfy WHIR's contracts. -/
  valid : schedule.Valid (algebraMap K E) security
  /-- The initial inverse-rate exponent. -/
  headRate : scheduleRate schedule = rate
  /-- Exhaustive finite proximity decoder at the first encoded level. -/
  decoder : Whir.InitialDecoder schedule
  /-- Exact list coverage and real Johnson list bound. -/
  correct : Whir.InitialDecoder.Correct decoder security

/-- Transporting a certified dimension preserves the consumed query counts. -/
@[simp] theorem certifiedScheduleQueries_cast {a b rate : ℕ} (h : a = b)
    (schedule : CertifiedSchedule a rate) :
    scheduleQueries ((h ▸ schedule).schedule) = scheduleQueries schedule.schedule := by
  subst b
  rfl

/-- Build a production level, increasing the inverse-rate exponent by three when recursing.
Its domain loses one variable at every transition; `63` is the production NTT cap. -/
def ladder (choices : JohnsonChoices) (queries : ℕ → ℕ) (vars fold rate : ℕ)
    (hvars : fold + 2 ≤ vars) (hfold : 0 < fold) (hrate : 0 < rate)
    (hdim : vars - fold + rate ≤ 63) : CertifiedSchedule vars rate := by
  let tail := vars - fold
  have htail : 2 ≤ tail := by dsimp [tail]; omega
  have heq : fold + tail = vars := by dsimp [tail]; omega
  have hd : tail + rate ≤ 64 := by dsimp [tail]; omega
  let enc := Pcs.encoding tail rate hd
  let choice := choices tail rate htail hrate
  have hv := choice.valid (by omega) hrate hd
  have hb := Pcs.baseEncodingContract tail rate hd hrate
  have he := Pcs.extensionEncodingContract tail rate hd hrate
  let decoder := Pcs.classicalDecoder tail rate fold hd (Whir.radius enc choice.security)
  by_cases last : tail ≤ 5
  · have result : CertifiedSchedule (fold + tail) rate :=
      { schedule := .last fold tail enc (queries rate)
        security := choice.security
        valid := ⟨hfold, hv, hb, he⟩
        headRate := rfl
        decoder := decoder
        correct := Pcs.classicalDecoder_last_correct tail rate fold (queries rate) hd
          choice.security hv }
    exact heq ▸ result
  · have nextdim : tail - 4 + (rate + 3) ≤ 63 := by dsimp [tail] at *; omega
    let next := ladder choices queries tail 4 (rate + 3) (by omega) (by decide) (by omega) nextdim
    have result : CertifiedSchedule (fold + tail) rate :=
      { schedule := .more fold enc (queries rate) next.schedule
        security := (choice.security, next.security)
        valid := ⟨hfold, hv, hb, he, next.valid⟩
        headRate := rfl
        decoder := decoder
        correct := Pcs.classicalDecoder_more_correct tail rate fold (queries rate) hd
          next.schedule choice.security next.security hv }
    exact heq ▸ result
termination_by vars
decreasing_by omega

/-- The first encoded domain obeys the ladder's explicit rate and dimension cap. -/
theorem ladder_headRate (choices : JohnsonChoices) (queries : ℕ → ℕ)
    (vars fold rate : ℕ) (hvars : fold + 2 ≤ vars) (hfold : 0 < fold)
    (hrate : 0 < rate) (hdim : vars - fold + rate ≤ 63) :
    scheduleRate (ladder choices queries vars fold rate hvars hfold hrate hdim).schedule = rate :=
  (ladder choices queries vars fold rate hvars hfold hrate hdim).headRate

/-- One ladder level consumes its rate-indexed query count before the recursive tail. -/
theorem ladder_scheduleQueries (choices : JohnsonChoices) (queries : ℕ → ℕ)
    (vars fold rate : ℕ) (hvars : fold + 2 ≤ vars) (hfold : 0 < fold)
    (hrate : 0 < rate) (hdim : vars - fold + rate ≤ 63) :
    scheduleQueries (ladder choices queries vars fold rate hvars hfold hrate hdim).schedule =
      if last : vars - fold ≤ 5 then [queries rate]
      else queries rate :: scheduleQueries (ladder choices queries (vars - fold) 4 (rate + 3)
        (by omega) (by decide) (by omega) (by omega)).schedule := by
  rw [ladder]
  split <;> simp only [certifiedScheduleQueries_cast, scheduleQueries]

/-- Exact query ladders from the pinned production verifier, indexed by `r - 1` and `n - 15`. -/
def productionQueries : Fin 4 → Fin 14 → List ℕ :=
  ![![[222, 55], [223, 56, 30], [223, 56, 31], [223, 56, 32], [223, 56, 32], [223, 56, 32, 22], [223, 56, 32, 22], [224, 56, 32, 23], [224, 56, 32, 23], [224, 56, 32, 23, 17], [224, 56, 32, 23, 17], [224, 56, 32, 23, 18], [225, 56, 32, 23, 18], [225, 56, 32, 23, 18, 14]],
    ![[111, 45], [112, 45, 27], [112, 45, 28], [112, 45, 28], [112, 45, 28], [112, 45, 28, 20], [112, 45, 28, 20], [112, 45, 28, 21], [112, 45, 28, 21], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16], [112, 45, 28, 21, 16, 13]],
    ![[75, 37], [75, 37, 24], [75, 37, 25], [75, 38, 25], [75, 38, 25], [75, 38, 25, 18], [75, 38, 25, 19], [75, 38, 25, 19], [75, 38, 25, 19], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15], [75, 38, 25, 19, 15, 13]],
    ![[56, 32], [56, 32, 22], [56, 32, 22], [56, 32, 23], [56, 32, 23], [56, 32, 23, 17], [56, 32, 23, 17], [56, 32, 23, 18], [56, 32, 23, 18], [56, 32, 23, 18, 14], [56, 32, 23, 18, 14], [56, 32, 23, 18, 14], [56, 32, 23, 18, 15], [56, 32, 23, 18, 15, 12]]]

/-- A reached production level's query count; levels beyond the ladder have no queries. -/
def productionQuery (r : Fin 4) (n : Fin 14) (level : ℕ) : ℕ :=
  (productionQueries r n).getD level 0

/-- The finite table has the same number of levels as the six-then-four folding ladder. -/
theorem productionQueries_length (r : Fin 4) (n : Fin 14) :
    (productionQueries r n).length = (n.val + 9 - 2) / 4 + 1 := by
  fin_cases r <;> fin_cases n <;> decide

/-- An in-range query lookup is exactly the corresponding tabulated entry. -/
theorem productionQuery_eq (r : Fin 4) (n : Fin 14) (level : ℕ)
    (h : level < (productionQueries r n).length) :
    productionQuery r n level = (productionQueries r n)[level] := by
  exact List.getD_eq_getElem _ _ h

/-- The checked production setup gives an initial encoded domain between ten and twenty-six bits. -/
theorem productionDomain_bounds (vars rate : ℕ)
    (hvars : 15 ≤ vars ∧ vars ≤ 28) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    10 ≤ vars - 6 + rate ∧ vars - 6 + rate ≤ 26 := by omega

/-- Production schedule at a checked initial inverse-rate exponent and stacked dimension. -/
def productionSchedule (choices : JohnsonChoices) (vars rate : ℕ)
    (hvars : 15 ≤ vars ∧ vars ≤ 28) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    CertifiedSchedule vars rate :=
  ladder choices (fun currentRate => productionQuery
    ⟨rate - 1, by omega⟩ ⟨vars - 15, by omega⟩ ((currentRate - rate) / 3))
    vars 6 rate (by omega) (by decide) (by omega)
      ((productionDomain_bounds vars rate hvars hrate).2.trans (by decide))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every reached schedule level consumes exactly the pinned production query table. -/
theorem productionSchedule_queries (choices : JohnsonChoices) (vars rate : ℕ)
    (hvars : 15 ≤ vars ∧ vars ≤ 28) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    scheduleQueries (productionSchedule choices vars rate hvars hrate).schedule =
      productionQueries ⟨rate - 1, by omega⟩ ⟨vars - 15, by omega⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n : Fin 14, vars = n.val + 15 := ⟨⟨vars - 15, by omega⟩, by change vars = (vars - 15) + 15; omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : Fin 4, rate = r.val + 1 := ⟨⟨rate - 1, by omega⟩, by change rate = (rate - 1) + 1; omega⟩
  unfold productionSchedule
  fin_cases n <;> fin_cases r <;>
    simp only [ladder_scheduleQueries, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceDIte] <;>
    rfl

/-- The checked production schedule starts at the announced inverse-rate exponent. -/
theorem productionSchedule_headRate (choices : JohnsonChoices) (vars rate : ℕ)
    (hvars : 15 ≤ vars ∧ vars ≤ 28) (hrate : 1 ≤ rate ∧ rate ≤ 4) :
    scheduleRate (productionSchedule choices vars rate hvars hrate).schedule = rate :=
  (productionSchedule choices vars rate hvars hrate).headRate


end
end LeanVmSecurity.Instance

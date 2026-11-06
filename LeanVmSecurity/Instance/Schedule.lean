/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.ClassicalDecoder

/-! The production WHIR ladder: six initial variables, four subsequent variables,
at most five plaintext variables, and inverse-rate exponents 1, 4, 7, ... . -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field

noncomputable section

/-- The reduced-rate Johnson slack expressed relative to the dimension rate used by WHIR. -/
def johnsonSlack (vars rate m : ℕ) : ℝ :=
  Real.sqrt (((2 ^ vars - 1 : ℕ) : ℝ) / 2 ^ (vars + rate)) *
    (1 + 1 / (m : ℝ)) - Real.sqrt ((2 ^ vars : ℝ) / 2 ^ (vars + rate))

/-- One level's integer Johnson search result and number of independent queries.
The inequalities are exactly the slack conditions of `Whir.LevelSecurity.Valid`. -/
structure JohnsonChoice (vars rate : ℕ) where
  /-- Integer selected by the reduced-rate Johnson search. -/
  m : ℕ
  /-- Number of independently sampled columns. -/
  queries : ℕ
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

/-- A universally admissible Johnson choice, with the caller's per-level query counts. -/
def standardChoices (queries : ℕ → ℕ → ℕ) : JohnsonChoices := fun vars rate hv hr =>
  { m := 3
    queries := queries vars rate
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

/-- Build a production level, increasing the inverse-rate exponent by three when recursing.
Its domain loses one variable at every transition; `63` is the production NTT cap. -/
def ladder (choices : JohnsonChoices) (vars fold rate : ℕ)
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
      { schedule := .last fold tail enc choice.queries
        security := choice.security
        valid := ⟨hfold, hv, hb, he⟩
        headRate := rfl
        decoder := decoder
        correct := Pcs.classicalDecoder_last_correct tail rate fold choice.queries hd
          choice.security hv }
    exact heq ▸ result
  · have nextdim : tail - 4 + (rate + 3) ≤ 63 := by dsimp [tail] at *; omega
    let next := ladder choices tail 4 (rate + 3) (by omega) (by decide) (by omega) nextdim
    have result : CertifiedSchedule (fold + tail) rate :=
      { schedule := .more fold enc choice.queries next.schedule
        security := (choice.security, next.security)
        valid := ⟨hfold, hv, hb, he, next.valid⟩
        headRate := rfl
        decoder := decoder
        correct := Pcs.classicalDecoder_more_correct tail rate fold choice.queries hd
          next.schedule choice.security next.security hv }
    exact heq ▸ result
termination_by vars
decreasing_by omega

/-- Rate-one-half production schedule, with at least two encoded levels. -/
def productionSchedule (choices : JohnsonChoices) (vars : ℕ)
    (hmin : 12 ≤ vars) (hmax : vars - 6 + 1 ≤ 63) : CertifiedSchedule vars 1 :=
  ladder choices vars 6 1 (by omega) (by decide) (by decide) hmax

end
end LeanVmSecurity.Instance

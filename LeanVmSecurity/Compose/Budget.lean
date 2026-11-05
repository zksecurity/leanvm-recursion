/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Protocol
public import LeanVmSecurity.Compose.Errors

/-! Uniform adaptive budgets for the authored outer and WHIR challenge schedules. -/

set_option Elab.async false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

@[expose] public section
namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- Increasing a schedule's uniform continuation budget preserves its bound. -/
theorem budget_mono {tree : Oracle.TypeTree} (roles : tree.RoleDecoration)
    (schedule : RoundExtractor.ChallengeSchedule tree roles) {small large : ENNReal}
    (budget : Retained.Budget roles schedule small) (bound : small ≤ large) :
    Retained.Budget roles schedule large := by
  induction tree generalizing small large with
  | done => trivial
  | «public» M next ih =>
      rcases roles with ⟨role, roles⟩
      cases role with
      | sender => exact fun move => ih move (roles move) (schedule.2 move) (budget move) bound
      | receiver =>
          obtain ⟨rest, total, children⟩ := budget
          exact ⟨rest, total.trans bound, children⟩
  | «oracle» M next ih => exact fun message => ih (roles.2 PUnit.unit) (schedule message) (budget message) bound

/-- Appended protocols spend the first budget and then the uniform budget of the actual chosen continuation. -/
theorem budget_append {tree : Oracle.TypeTree} (roles : tree.RoleDecoration)
    (suffix : tree.BranchPath → Oracle.TypeTree) (suffixRoles : (path : tree.BranchPath) → (suffix path).RoleDecoration)
    (schedule : RoundExtractor.ChallengeSchedule tree roles)
    (next : (path : tree.ExecutionPath) → RoundExtractor.ChallengeSchedule (suffix path.toBranchPath) (suffixRoles path.toBranchPath))
    (first second : ENNReal) (budget : Retained.Budget roles schedule first)
    (children : ∀ path, Retained.Budget (suffixRoles path.toBranchPath) (next path) second) :
    Retained.Budget (PFunctor.FreeM.Displayed.Decoration.append roles suffixRoles)
      (RoundExtractor.appendSchedule suffix roles suffixRoles schedule next) (first + second) := by
  induction tree generalizing first with
  | done => exact budget_mono _ _ (children PUnit.unit) (le_add_self)
  | «public» M rest ih =>
      rcases roles with ⟨role, roles⟩
      cases role with
      | sender =>
          intro move
          exact ih move (roles move) _ _ (schedule.2 move) _ first (budget move) (fun path => children ⟨move, path⟩)
      | receiver =>
          obtain ⟨remaining, total, continuations⟩ := budget
          refine ⟨remaining + second, ?_, fun move =>
            ih move (roles move) _ _ (schedule.2 move) _ remaining (continuations move) (fun path => children ⟨move, path⟩)⟩
          change schedule.1.2 + (remaining + second) ≤ first + second
          simpa only [add_assoc] using add_le_add total (le_refl second)
  | «oracle» M rest ih =>
      intro message
      exact ih (roles.2 PUnit.unit) _ _ (schedule message) _ first (budget message) (fun path => children ⟨message, path⟩)

/-- The retained schedules of sequential reductions add their uniform budgets. -/
theorem reduction_then_budget {P Q : Protocol} {W A B : Type} (first : Reduction P W A)
    (second : A → Reduction Q W B)
    (seam : ∀ claim witness, (second claim).input witness ↔ first.relation claim witness)
    (a b : ENNReal) (left : Retained.Budget P.roles first.challenges a)
    (right : ∀ claim, Retained.Budget Q.roles (second claim).challenges b) :
    Retained.Budget (appendProtocol P Q).roles (first.then second seam).challenges (a + b) := by
  exact budget_append P.roles (fun _ => Q.tree) (fun _ => Q.roles)
    first.challenges (fun path => (second (first.output path)).challenges)
    a b left (fun path => right (first.output path))

/-- A fixed real initial-list multiplier scales every outer continuation budget once. -/
theorem budget_scale {tree : Oracle.TypeTree} (roles : tree.RoleDecoration)
    (schedule : RoundExtractor.ChallengeSchedule tree roles) (list : ℝ) (error : ENNReal)
    (budget : Retained.Budget roles schedule error) :
    Retained.Budget roles (ListLift.scale roles list schedule) (ENNReal.ofReal list * error) := by
  induction tree generalizing error with
  | done => trivial
  | «public» M next ih =>
      rcases roles with ⟨role, roles⟩
      cases role with
      | sender => exact fun move => ih move (roles move) (schedule.2 move) error (budget move)
      | receiver =>
          obtain ⟨remaining, total, children⟩ := budget
          refine ⟨ENNReal.ofReal list * remaining, ?_, fun move =>
            ih move (roles move) (schedule.2 move) remaining (children move)⟩
          change ENNReal.ofReal list * schedule.1.2 + ENNReal.ofReal list * remaining ≤ _
          simpa only [mul_add] using mul_le_mul (le_refl (ENNReal.ofReal list)) total zero_le zero_le
  | «oracle» M next ih => exact fun message => ih (roles.2 PUnit.unit) (schedule message) error (budget message)

/-- The field-degree loss of an arbitrary Keccak wire suffix. -/
def wireBudget (steps : List Keccak.Gkr.WireStep) : ENNReal :=
  ((steps.filterMap fun
    | .message _ => none
    | .challenge kind => some (overE kind.numerator))).sum

/-- A wire suffix spends exactly the sum of its authored challenge errors. -/
theorem wire_budget (steps : List Keccak.Gkr.WireStep) :
    Retained.Budget (Keccak.Gkr.wireRoles E steps) (Keccak.Gkr.wireChallenges E steps) (wireBudget steps) := by
  induction steps with
  | nil => trivial
  | cons step rest ih =>
      cases step with
      | message n => exact fun _ => ih
      | challenge kind => exact ⟨wireBudget rest, le_rfl, fun _ => ih⟩

/-- The six Frobenius coefficients spend one field-root error each. -/
theorem ring_budget (count : ℕ) :
    Retained.Budget (RingSwitch.draws count).roles (RingSwitch.challenges count) (overE count) := by
  induction count with
  | zero => trivial
  | succ count ih =>
      refine ⟨overE count, le_of_eq ?_, fun _ => ih⟩
      change (1 : ENNReal) / 2 ^ 192 + overE count = overE (count + 1)
      rw [overE_add, add_comm]
      simp only [overE, BF64.card_ext3, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Rejected table prefixes spend no more than the same cubic-round budget. -/
theorem rejectedTable_budget (count : ℕ) :
    Retained.Budget (TableSumcheck.roundsProtocol count).roles (rejectedTableRounds count) (overE (3 * count)) := by
  induction count with
  | zero => intro values; trivial
  | succ count ih =>
      intro message
      refine ⟨overE (3 * count), le_of_eq ?_, ?_⟩
      · change overE 3 + overE (3 * count) = overE (3 * (count + 1))
        rw [Nat.mul_succ, overE_add, add_comm]
      · intro choice
        cases choice with
        | none => trivial
        | some _ => exact ih

/-- Accepted and rejected bus branches use the table's same maximum-height budget. -/
theorem table_budget {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Option Bus.Output) :
    Retained.Budget (TableSumcheck.protocol layout).roles (tableReduction stack input bus).challenges
      (TableSumcheck.error layout) := by
  cases bus with
  | none =>
      refine ⟨overE (3 * layout.maxHeight), le_of_eq ?_, fun _ => rejectedTable_budget _⟩
      change overE (constraintCount + 2) + overE (3 * layout.maxHeight) = TableSumcheck.error layout
      simp only [TableSumcheck.error, overE_add]
  | some bus => exact TableSumcheck.challenges_budget layout bus

/-- The unscaled outer budget, in the actual component order. -/
def outerBudget (prog : Program) (layout : Layout) (packs : ℕ) : ENNReal :=
  (((Bus.error prog layout + TableSumcheck.error layout) + overE 1) + wireBudget (gkrSteps packs)) + overE 6

/-- Sequential composition charges exactly the bus, table, public-input, restricted GKR and ring-switch budgets. -/
theorem outer_budget {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) :
    Retained.Budget (outerProtocol prog layout p).roles (outerReduction stack input).challenges
      (outerBudget prog layout p) := by
  unfold outerReduction outerBudget
  apply reduction_then_budget
  · apply reduction_then_budget
    · apply reduction_then_budget
      · apply reduction_then_budget
        · exact Bus.challenges_budget prog layout
        · intro path
          exact table_budget stack input _
      · intro path
        exact ⟨0, le_of_eq (add_zero _), fun _ => trivial⟩
    · intro path
      exact wire_budget (gkrSteps p)
  · intro path
    exact ring_budget 6

set_option smartUnfolding true

/-- A uniform scalar block adds one local error for each fold or closing coordinate. -/
theorem scalar_budget (error : ENNReal) {rest : Protocol}
    (suffix : RoundExtractor.ChallengeSchedule rest.tree rest.roles) (remaining : ENNReal)
    (budget : Retained.Budget rest.roles suffix remaining) (count : ℕ) :
    Retained.Budget (Whir.scalarRounds E count rest).roles
      (Whir.scalarChallenges error suffix count) ((count : ENNReal) * error + remaining) := by
  induction count with
  | zero => simpa only [Whir.scalarRounds, Whir.scalarChallenges, Nat.cast_zero, zero_mul, zero_add] using budget
  | succ count ih =>
      intro polynomial
      refine ⟨(count : ENNReal) * error + remaining, le_of_eq ?_, fun _ => ih⟩
      change error + ((count : ENNReal) * error + remaining) = _
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      ac_rfl

/-- WHIR's cumulative budget retains each encoded level's own list bound. -/
def whirBudget : {vars : ℕ} → (schedule : Whir.Schedule K vars) →
    Whir.SecurityParameters schedule → ℕ → ENNReal
  | _, .last lanes tail encoding queries, security, claims =>
      Whir.batchError (E := E) encoding security claims +
        ((lanes : ENNReal) * Whir.foldError (E := E) encoding security +
          (Whir.queryError encoding security queries +
            (overE queries + (tail : ENNReal) * overE 2)))
  | _, .more lanes encoding queries rest, security, claims =>
      Whir.batchError (E := E) encoding security.1 claims +
        ((lanes : ENNReal) * Whir.foldError (E := E) encoding security.1 +
          (Whir.enteringOodError (E := E) rest security.2 +
            (Whir.queryError encoding security.1 queries + whirBudget rest security.2 (queries + 2))))

/-- The actual WHIR challenge schedule satisfies its cumulative adaptive budget. -/
theorem whir_budget {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) (claims : ℕ) :
    Retained.Budget (Whir.opening E schedule).roles (Whir.challenges schedule security claims)
      (whirBudget schedule security claims) := by
  induction schedule generalizing claims with
  | last lanes tail encoding queries =>
      refine ⟨_, le_rfl, fun _ => ?_⟩
      apply scalar_budget
      intro plaintext
      refine ⟨_, le_rfl, fun _ => ⟨_, le_rfl, fun _ => ?_⟩⟩
      simpa only [add_zero, overE, Nat.cast_ofNat] using
        scalar_budget (overE 2) (rest := .done) PUnit.unit 0 trivial tail
  | more lanes encoding queries rest ih =>
      refine ⟨_, le_rfl, fun _ => ?_⟩
      apply scalar_budget
      intro word
      refine ⟨_, le_rfl, fun _ => ?_⟩
      intro opening
      exact ⟨_, le_rfl, fun _ => ih security.2 (queries + 2)⟩

/-- Initial batching is monotone in the number of physical claims without rounding the real list bound. -/
theorem batchError_mono {vars : ℕ} (encoding : Whir.Encoding K vars)
    (security : Whir.LevelSecurity) {small large : ℕ} (bound : small ≤ large) :
    Whir.batchError (E := E) encoding security small ≤ Whir.batchError (E := E) encoding security large := by
  simp only [Whir.batchError, ENNReal.ofReal_div_of_pos
    (show (0 : ℝ) < Fintype.card E by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  apply ENNReal.div_le_div_right _ _
  apply mul_le_mul _ le_rfl zero_le zero_le
  exact_mod_cast Nat.sub_le_sub_right bound 1

/-- Only the head batching term of WHIR depends on the initial claim count. -/
theorem whirBudget_mono {vars : ℕ} (schedule : Whir.Schedule K vars)
    (security : Whir.SecurityParameters schedule) {small large : ℕ} (bound : small ≤ large) :
    whirBudget schedule security small ≤ whirBudget schedule security large := by
  cases schedule with
  | last lanes tail encoding queries => exact add_le_add (batchError_mono encoding security bound) le_rfl
  | more lanes encoding queries rest => exact add_le_add (batchError_mono encoding security.1 bound) le_rfl

end
end LeanVmSecurity.Compose

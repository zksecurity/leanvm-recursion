/-
  Recursion.Bounded.Inversion

  What a successful run of a `let`, a call, a `case` or a primitive is made of.
-/

module

public import LeanVM.Cost.Spec

/-!
# Inverting a run

A run of the cost machine that succeeds on a `let`, a call, a `case` of a primitive or a position
is made of runs of its parts (`Runs.letIn_inv`, `Runs.call_inv`, `RunsBody.inv`, …). These are the
converse of the rules of `LeanVM.Cost.Spec`, used to read what a program returns from any run of
it.
-/

namespace LeanVM.Cost

@[expose] public section

variable {P : MachineProgram}

theorem Runs.var_inv {env : List MachineValue} {i : ℕ} {v : MachineValue} {c : ℕ}
    (h : Runs P env (.position i) v c) : env[i]? = some v := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm] at hn
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hn
  cases he
  exact hw

theorem Runs.val_inv {env : List MachineValue} {u v : MachineValue} {c : ℕ}
    (h : Runs P env (.literal u) v c) : v = u := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm] at hn
  cases hn
  rfl

theorem Runs.letIn_inv {env : List MachineValue} {t b : Term} {w : MachineValue} {d : ℕ}
    (h : Runs P env (.letIn t b) w d) :
    ∃ v c c', Runs P env t v c ∧ Runs P (v :: env) b w c' := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm] at hn
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
  obtain ⟨⟨v, c⟩, h1, ⟨w', c'⟩, h2, he⟩ := hn
  cases he
  exact ⟨v, c, c', ⟨n, h1⟩, ⟨n, h2⟩⟩

theorem RunsList.nil_inv {env : List MachineValue} {vs : List MachineValue} {c : ℕ}
    (h : RunsList P env [] vs c) : vs = [] := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerms] at hn
  cases hn
  rfl

theorem RunsList.cons_inv {env : List MachineValue} {t : Term} {ts : List Term}
    {vs : List MachineValue} {c : ℕ} (h : RunsList P env (t :: ts) vs c) :
    ∃ v vs' c₁ c₂, vs = v :: vs' ∧ Runs P env t v c₁ ∧ RunsList P env ts vs' c₂ := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerms] at hn
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
  obtain ⟨⟨v, c₁⟩, h1, ⟨vs', c₂⟩, h2, he⟩ := hn
  cases he
  exact ⟨v, vs', c₁, c₂, rfl, ⟨n, h1⟩, ⟨n, h2⟩⟩

theorem Runs.call_inv {env : List MachineValue} {f : ℕ} {ts : List Term} {w : MachineValue}
    {d : ℕ} (h : Runs P env (.call f ts) w d) :
    ∃ vs c c', RunsList P env ts vs c ∧ RunsBody P f vs w c' := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm] at hn
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
  obtain ⟨⟨vs, c⟩, h1, ⟨w', c'⟩, h2, he⟩ := hn
  cases he
  exact ⟨vs, c, c', ⟨n, h1⟩, ⟨n, h2⟩⟩

theorem Runs.op_inv {env : List MachineValue} {o : PrimitiveOperation} {ts : List Term}
    {v : MachineValue} {c : ℕ} (h : Runs P env (.primitive o ts) v c) :
    ∃ vs c₁ c₂, RunsList P env ts vs c₁ ∧ o.apply vs = some (v, c₂) := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm] at hn
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
  obtain ⟨⟨vs, c₁⟩, h1, ⟨v', c₂⟩, h2, he⟩ := hn
  cases he
  exact ⟨vs, c₁, c₂, ⟨n, h1⟩, h2⟩

theorem Runs.case_inv {env : List MachineValue} {t : Term} {alts : List Term} {w : MachineValue}
    {d : ℕ} (h : Runs P env (.case t alts) w d) :
    ∃ k fs a c c', Runs P env t (.constructor k fs) c ∧ alts[k]? = some a ∧
      Runs P (fs ++ env) a w c' := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm_case] at hn
  obtain ⟨⟨v, c⟩, h1, hn⟩ := Option.bind_eq_some_iff.mp hn
  rcases v with _ | ⟨k, fs⟩ | _ | _
  · simp at hn
  · obtain ⟨a, ha, hn⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨⟨w', c'⟩, h2, he⟩ := Option.map_eq_some_iff.mp hn
    cases he
    exact ⟨k, fs, a, c, c', ⟨n, h1⟩, ha, ⟨n, h2⟩⟩
  · simp at hn
  · simp at hn

theorem RunsBody.inv {f : ℕ} {vs : List MachineValue} {w : MachineValue} {c : ℕ} {b : Term}
    (hf : P[f]? = some b) (h : RunsBody P f vs w c) : Runs P vs b w c := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => rw [evaluateFunctionBody] at hn; cases hn
  | succ m =>
    rw [evaluateFunctionBody, hf] at hn
    exact ⟨m, hn⟩

theorem Runs.field_constructor_nil_inv {env : List MachineValue} {i k : ℕ} {w : MachineValue}
    {c : ℕ} (h : Runs P env (.field i (.constructor k [])) w c) : False := by
  obtain ⟨n, hn⟩ := h
  rw [evaluateTerm, evaluateTerm, evaluateTerms] at hn
  simp at hn

end

end LeanVM.Cost

/-
  Recursion.Extractor.Programs

  Where a sequence returns along a history, and the verifier's program cut where the extractor
  reads it: up to the batching challenge, and a level's moves after its fold rounds.
-/

module

public import RecursionStatement.Extractor
public import LeanVM.Protocol.Whir.Sound.Spec
public import LeanVM.Protocol.Whir.Sound.LevelFinal

/-!
# Programs cut where the extractor reads them

* `after_bind_eq_ret`, `retSplit_bind_eq_some`, `retSplit_bind_of`: `p.bind f` returns along a
  history exactly when `p` returns along a prefix and `f` of its value along the rest.
* `verifyExecutionClaims_eq_front`: the verifier is `openingFront`, then the WHIR opening at the
  batched claim.
* `midTail_eq`, `finTail_eq`: a level after its fold rounds is `midStep` then the next level, and
  the last level after its fold rounds is `finStep` then the query intro polynomial and the tail.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

variable {α β : Type}

/-! ## Sequences -/

/-- **Where `p.bind f` is at a return, `p` returned before**, and `f` of its value returns along the
rest. -/
theorem after_bind_eq_ret (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (m : List Ev) {b : β}, (p.bind f).after m = some (ret b) →
      ∃ a l₁ n₁, m = l₁ ++ n₁ ∧ p.after l₁ = some (ret a) ∧ (f a).after n₁ = some (ret b)
  | .ret a, m, _, h => ⟨a, [], m, rfl, rfl, h⟩
  | .fail, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .read _, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .sample _, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .grind _ _, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .commit _ _ _, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .query _ _ _, [], _, h => by simp [after, VerifierProgram.bind] at h
  | .fail, _ :: _, _, h => by simp [after, VerifierProgram.bind] at h
  | .read k, e :: es, _, h => by
    cases e <;> simp only [VerifierProgram.bind, after, reduceCtorEq] at h
    rename_i x
    obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f (k x) es h
    exact ⟨a, Ev.read x :: l₁, n₁, rfl, h1, h2⟩
  | .sample k, e :: es, _, h => by
    cases e <;> simp only [VerifierProgram.bind, after, reduceCtorEq] at h
    rename_i c
    obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f (k c) es h
    exact ⟨a, Ev.sample c :: l₁, n₁, rfl, h1, h2⟩
  | .query i ps k, e :: es, _, h => by
    cases e <;> simp only [VerifierProgram.bind, after, reduceCtorEq] at h
    rename_i rows
    obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f (k rows) es h
    exact ⟨a, Ev.query rows :: l₁, n₁, rfl, h1, h2⟩
  | .grind b k, e :: es, _, h => by
    cases e <;> simp only [VerifierProgram.bind, after, reduceCtorEq] at h
    rename_i b'
    split at h
    · subst b'
      obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f k es h
      exact ⟨a, Ev.grind b :: l₁, n₁, rfl, by simpa [after] using h1, h2⟩
    · simp at h
  | .commit ht w k, e :: es, _, h => by
    cases e <;> simp only [VerifierProgram.bind, after, reduceCtorEq] at h
    rename_i ht' w' W
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f k es h
      exact ⟨a, Ev.commit ht w W :: l₁, n₁, rfl, by simpa [after] using h1, h2⟩
    · simp at h

/-- **Where `p.bind f` returns along `l`, `p` returned first**, and `f` of its value returns along
the rest. -/
theorem retSplit_bind_eq_some {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev}
    {b : β} {m₁ m₂ : List Ev} (h : (p.bind f).retSplit l = some (b, m₁, m₂)) :
    ∃ a l₁ n₁, p.retSplit l = some (a, l₁, n₁ ++ m₂) ∧
      (f a).retSplit (n₁ ++ m₂) = some (b, n₁, m₂) ∧ m₁ = l₁ ++ n₁ := by
  obtain ⟨rfl, ha⟩ := retSplit_eq_some_iff.1 h
  obtain ⟨a, l₁, n₁, rfl, h1, h2⟩ := after_bind_eq_ret f p m₁ ha
  exact ⟨a, l₁, n₁, retSplit_eq_some_iff.2 ⟨by simp, h1⟩, retSplit_eq_some_iff.2 ⟨rfl, h2⟩, rfl⟩

/-- **`p.bind f` returns where `f` of `p`'s value returns** after `p`. -/
theorem retSplit_bind_of {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev}
    {a : α} {l₁ l₂ : List Ev} {b : β} {n₁ n₂ : List Ev} (hp : p.retSplit l = some (a, l₁, l₂))
    (hf : (f a).retSplit l₂ = some (b, n₁, n₂)) :
    (p.bind f).retSplit l = some (b, l₁ ++ n₁, n₂) := by
  obtain ⟨rfl, ha⟩ := retSplit_eq_some_iff.1 hp
  obtain ⟨rfl, hb⟩ := retSplit_eq_some_iff.1 hf
  exact retSplit_eq_some_iff.2 ⟨by simp, by rw [after_bind_append f ha, hb]⟩

/-- `p` returns where it returns along any history that extends the return. -/
theorem retSplit_of_retSplit {p : VerifierProgram α} {l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hp : p.retSplit l = some (a, l₁, l₂)) (m : List Ev) :
    p.retSplit (l₁ ++ m) = some (a, l₁, m) :=
  retSplit_eq_some_iff.2 ⟨rfl, (retSplit_eq_some_iff.1 hp).2⟩

/-! ## The verifier up to the batching challenge -/

/-- **The verifier is `openingFront`, then the WHIR opening at the batched claim.** -/
theorem verifyExecutionClaims_eq_front (bytecode : List K) (publicInput : Digest) :
    verifyExecutionClaims computedBytecodeValue bytecode publicInput =
      (openingFront bytecode (publicInputPhase · publicInput)).bind fun x ↦
        verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
          (Doom.batchedW x.2.1 x.2.2) := by
  unfold verifyExecutionClaims openingFront
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind, Whir.Sound.verifyStackedOpening_eq]
  rfl

/-! ## A level after its fold rounds -/

/-- **A level with a next commitment, after its fold rounds, is `midStep`, then the next level** at
the glued state. -/
theorem midTail_eq (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (level next : Whir.Level)
    (rest : List Whir.Level) (r : WhirStateT × List E) :
    midTail μ ℓ₀ w i level next rest r = (midStep μ i level next r).bind fun m ↦
      whirLevelsT μ ℓ₀ w (i + 1) (next :: rest)
        (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq) := by
  unfold midTail midStep midFinish
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **The last level, after its fold rounds, is `finStep`, then its query intro polynomial and
its tail.** -/
theorem finTail_eq (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (level : Whir.Level)
    (r : WhirStateT × List E) :
    finTail μ ℓ₀ w i level r = (finStep μ i level r).bind fun f ↦
      finFinish μ ℓ₀ w i r f.residual f.qs f.lam f.rows := by
  unfold finTail finStep
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

end
end Recursion

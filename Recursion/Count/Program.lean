/-
  Recursion.Count.Program

  Counted programs: their erasure, and the steps of computation between their events.
-/

module

public import RecursionStatement.Count.Program
public import Recursion.Count

/-!
# Counted programs

The erasure commutes with sequencing (`erase_bind`), and the counted primitives erase to leanVM's
(`erase_readScalars`, …).

**Gaps.** `Gap T Q b p`: along every run of `p`, the ticks up to any point are at most `b` and `T`
per event read before it; a return `a` leaves a budget `b'` with `Q a b'`. Sequencing composes the
budgets (`Gap.bind`). A walk of `p` pays its ticks within the budget: at most `b + T·e` after `e`
events.
-/

namespace Recursion

open LeanVM.Parameters LeanVM.Protocol.Compile Recursion.Counted

@[expose] public section

namespace CProgram

variable {α β γ : Type}

@[simp] theorem bind_eq (p : CProgram α) (f : α → CProgram β) : p >>= f = p.bind f := rfl

@[simp] theorem pure_eq (a : α) : (pure a : CProgram α) = .ret a := rfl

@[simp] theorem ret_bind (a : α) (f : α → CProgram β) : (ret a).bind f = f a := rfl

@[simp] theorem tick_bind (n : ℕ) (k : CProgram α) (f : α → CProgram β) :
    (tick n k).bind f = tick n (k.bind f) := rfl

@[simp] theorem fail_bind (f : α → CProgram β) : (fail : CProgram α).bind f = fail := rfl

theorem bind_ret : ∀ (p : CProgram α), p.bind ret = p
  | ret _ => rfl
  | fail => rfl
  | read k => congrArg read (funext fun x ↦ bind_ret (k x))
  | sample k => congrArg sample (funext fun x ↦ bind_ret (k x))
  | grind b k => congrArg (grind b) (bind_ret k)
  | commit h w k => congrArg (commit h w) (bind_ret k)
  | query i ps k => congrArg (query i ps) (funext fun r ↦ bind_ret (k r))
  | tick n k => congrArg (tick n) (bind_ret k)

theorem bind_assoc : ∀ (p : CProgram α) (f : α → CProgram β) (g : β → CProgram γ),
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g
  | ret _, _, _ => rfl
  | fail, _, _ => rfl
  | read k, f, g => congrArg read (funext fun x ↦ bind_assoc (k x) f g)
  | sample k, f, g => congrArg sample (funext fun x ↦ bind_assoc (k x) f g)
  | grind b k, f, g => congrArg (grind b) (bind_assoc k f g)
  | commit h w k, f, g => congrArg (commit h w) (bind_assoc k f g)
  | query i ps k, f, g => congrArg (query i ps) (funext fun r ↦ bind_assoc (k r) f g)
  | tick n k, f, g => congrArg (tick n) (bind_assoc k f g)

/-- **The erasure commutes with sequencing.** -/
@[simp] theorem erase_bind : ∀ (p : CProgram α) (f : α → CProgram β),
    (p.bind f).erase = p.erase.bind fun a ↦ (f a).erase
  | ret _, _ => rfl
  | fail, _ => rfl
  | read k, f => congrArg VerifierProgram.read (funext fun x ↦ erase_bind (k x) f)
  | sample k, f => congrArg VerifierProgram.sample (funext fun x ↦ erase_bind (k x) f)
  | grind b k, f => congrArg (VerifierProgram.grind b) (erase_bind k f)
  | commit h w k, f => congrArg (VerifierProgram.commit h w) (erase_bind k f)
  | query i ps k, f => congrArg (VerifierProgram.query i ps) (funext fun r ↦ erase_bind (k r) f)
  | tick _ k, f => erase_bind k f

@[simp] theorem erase_ret (a : α) : (ret a).erase = .ret a := rfl

@[simp] theorem erase_fail : (fail : CProgram α).erase = .fail := rfl

@[simp] theorem erase_tick (n : ℕ) (k : CProgram α) : (tick n k).erase = k.erase := rfl

@[simp] theorem erase_lift (c : Counted α) : (lift c).erase = .ret c.val := rfl

@[simp] theorem erase_readScalar : readScalar.erase = VerifierProgram.readScalar := rfl

@[simp] theorem erase_sampleChallenge :
    sampleChallenge.erase = VerifierProgram.sampleChallenge := rfl

@[simp] theorem erase_readScalars : ∀ n, (readScalars n).erase = VerifierProgram.readScalars n
  | 0 => rfl
  | n + 1 => by
    simp only [readScalars, VerifierProgram.readScalars, bind_eq, pure_eq, erase_bind,
      erase_readScalars n]
    rfl

@[simp] theorem erase_sampleChallenges :
    ∀ n, (sampleChallenges n).erase = VerifierProgram.sampleChallenges n
  | 0 => rfl
  | n + 1 => by
    simp only [sampleChallenges, VerifierProgram.sampleChallenges, bind_eq, pure_eq, erase_bind,
      erase_sampleChallenges n]
    rfl

@[simp] theorem erase_grindProofOfWork (bits : ℕ) :
    (grindProofOfWork bits).erase = VerifierProgram.grindProofOfWork bits := by
  unfold grindProofOfWork VerifierProgram.grindProofOfWork
  split <;> rfl

@[simp] theorem erase_readCommitment (ht w : ℕ) :
    (readCommitment ht w).erase = VerifierProgram.readCommitment ht w := rfl

@[simp] theorem erase_queryOpenings (i : ℕ) (ps : List ℕ) :
    (queryOpenings i ps).erase = VerifierProgram.queryOpenings i ps := rfl

theorem erase_require (c : Counted Bool) (P : Prop) [Decidable P] (h : c.val = decide P) :
    (require c).erase = VerifierProgram.require P := by
  simp only [require, bind_eq, erase_bind, erase_lift, VerifierProgram.require, h]
  by_cases hP : P <;> simp [hP, VerifierProgram.bind]

@[simp] theorem erase_require_priced (n : ℕ) (P : Prop) [Decidable P] :
    (require (priced n (decide P))).erase = VerifierProgram.require P :=
  erase_require _ P rfl

@[simp] theorem erase_liftOption (o : Option α) :
    (liftOption o).erase = LeanVM.Protocol.Verifier.liftOption o := by
  cases o <;> rfl

end CProgram

end
end Recursion

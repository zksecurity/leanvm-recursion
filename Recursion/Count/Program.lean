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

**Pacing.** `Paced p c Q`: along every run of `p` from a credit of `c` steps, each event adds
`gapMax` steps of credit and each tick spends its steps, never more than the credit left; a return
`a` with credit `d` left satisfies `Q a d`. So the ticks up to any point of a run of a program paced
from `c` are at most `c + gapMax·e`, `e` the events before it: the verifier computes at most
`gapMax` steps per event. Pacing also bounds the shapes the program reads: its commitments have
rows of at most `256` words, its openings at most `256` positions, and it is paced on every opening
of at most `256` rows of at most `256` words (`RowsShaped`). `Pays L D p Q`: from `L` steps of
credit more than any `c`, `p` returns with at least `c + D`; the combinators compose paying
programs (`Pays.bind`), and `cexec` and `parith` execute a program's pacing symbolically.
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

@[simp] theorem read_bind (k : E → CProgram α) (f : α → CProgram β) :
    (read k).bind f = read fun x ↦ (k x).bind f := rfl

@[simp] theorem sample_bind (k : E → CProgram α) (f : α → CProgram β) :
    (sample k).bind f = sample fun x ↦ (k x).bind f := rfl

@[simp] theorem grind_bind (b : ℕ) (k : CProgram α) (f : α → CProgram β) :
    (grind b k).bind f = grind b (k.bind f) := rfl

@[simp] theorem commit_bind (h w : ℕ) (k : CProgram α) (f : α → CProgram β) :
    (commit h w k).bind f = commit h w (k.bind f) := rfl

@[simp] theorem query_bind (i : ℕ) (ps : List ℕ) (k : List (List K) → CProgram α)
    (f : α → CProgram β) : (query i ps k).bind f = query i ps fun r ↦ (k r).bind f := rfl

theorem lift_bind (x : Counted α) (f : α → CProgram β) :
    (lift x).bind f = tick x.steps (f x.val) := rfl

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

@[simp] theorem vp_ret_bind (a : α) (f : α → VerifierProgram β) :
    (VerifierProgram.ret a).bind f = f a := rfl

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

@[simp] theorem erase_ite (c : Prop) [Decidable c] (p q : CProgram α) :
    (if c then p else q).erase = if c then p.erase else q.erase := apply_ite erase c p q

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

namespace CProgram

/-- **A leanVM program as a counted program with no computation between its events.** -/
def ofVP {α : Type} : VerifierProgram α → CProgram α
  | .ret a => ret a
  | .fail => fail
  | .read k => read fun x ↦ ofVP (k x)
  | .sample k => sample fun x ↦ ofVP (k x)
  | .grind b k => grind b (ofVP k)
  | .commit h w k => commit h w (ofVP k)
  | .query i ps k => query i ps fun r ↦ ofVP (k r)

@[simp] theorem erase_ofVP {α : Type} : ∀ p : VerifierProgram α, (ofVP p).erase = p
  | .ret _ => rfl
  | .fail => rfl
  | .read k => congrArg VerifierProgram.read (funext fun x ↦ erase_ofVP (k x))
  | .sample k => congrArg VerifierProgram.sample (funext fun x ↦ erase_ofVP (k x))
  | .grind b k => congrArg (VerifierProgram.grind b) (erase_ofVP k)
  | .commit h w k => congrArg (VerifierProgram.commit h w) (erase_ofVP k)
  | .query i ps k => congrArg (VerifierProgram.query i ps) (funext fun r ↦ erase_ofVP (k r))

end CProgram

/-- **`p` erases to `q`**: the counted program's leanVM program, found by instance search. -/
class Erases {α : Type} (p : CProgram α) (q : outParam (VerifierProgram α)) : Prop where
  eq : p.erase = q

namespace CProgram

variable {α : Type}

instance (a : α) : Erases (ret a) (.ret a) := ⟨rfl⟩
instance : Erases readScalar VerifierProgram.readScalar := ⟨rfl⟩
instance (n : ℕ) : Erases (readScalars n) (VerifierProgram.readScalars n) := ⟨erase_readScalars n⟩
instance : Erases sampleChallenge VerifierProgram.sampleChallenge := ⟨rfl⟩
instance (n : ℕ) : Erases (sampleChallenges n) (VerifierProgram.sampleChallenges n) :=
  ⟨erase_sampleChallenges n⟩
instance (b : ℕ) : Erases (grindProofOfWork b) (VerifierProgram.grindProofOfWork b) :=
  ⟨erase_grindProofOfWork b⟩
instance (ht w : ℕ) : Erases (readCommitment ht w) (VerifierProgram.readCommitment ht w) := ⟨rfl⟩
instance (i : ℕ) (ps : List ℕ) : Erases (queryOpenings i ps) (VerifierProgram.queryOpenings i ps) :=
  ⟨rfl⟩
instance (n : ℕ) (P : Prop) [Decidable P] :
    Erases (require (priced n (decide P))) (VerifierProgram.require P) := ⟨erase_require_priced n P⟩
instance (o : Option α) : Erases (liftOption o) (LeanVM.Protocol.Verifier.liftOption o) :=
  ⟨erase_liftOption o⟩
instance (n : ℕ) (p : CProgram α) (q : VerifierProgram α) [h : Erases p q] : Erases (tick n p) q :=
  ⟨h.eq⟩

end CProgram

/-! ## Pacing -/

/-- Rows of an opening of at most `256` rows of at most `256` words. -/
def RowsShaped (rows : List (List K)) : Prop := rows.length ≤ 256 ∧ ∀ r ∈ rows, r.length ≤ 256

/-- **A paced program**, from a credit of `c` steps: each event adds `gapMax`, each tick spends its
steps; a return leaves `Q a d`. -/
def Paced {α : Type} : CProgram α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, c, Q => Q a c
  | .fail, _, _ => True
  | .read k, c, Q => ∀ x, Paced (k x) (c + gapMax) Q
  | .sample k, c, Q => ∀ x, Paced (k x) (c + gapMax) Q
  | .grind _ k, c, Q => Paced k (c + gapMax) Q
  | .commit _ w k, c, Q => w ≤ 256 ∧ Paced k (c + gapMax) Q
  | .query _ ps k, c, Q => ps.length ≤ 256 ∧ ∀ rows, RowsShaped rows → Paced (k rows) (c + gapMax) Q
  | .tick n k, c, Q => n ≤ c ∧ Paced k (c - n) Q

/-- **A program that pays for itself**: from `L` steps of credit more than `c`, it returns with at
least `c + D` left, its value satisfying `Q`. -/
def Pays {α : Type} (L D : ℕ) (p : CProgram α) (Q : α → Prop) : Prop :=
  ∀ c, Paced p (c + L) fun a d ↦ Q a ∧ c + D ≤ d

theorem gapMax_eq : gapMax = 1099511627776 := by norm_num [gapMax]

section Pacing

variable {α β : Type}

open CProgram

@[simp] theorem paced_ret (a : α) (c : ℕ) (Q : α → ℕ → Prop) : Paced (.ret a) c Q = Q a c := rfl

@[simp] theorem paced_fail (c : ℕ) (Q : α → ℕ → Prop) : Paced (.fail : CProgram α) c Q := by
  rw [Paced]; trivial

@[simp] theorem paced_tick (n : ℕ) (k : CProgram α) (c : ℕ) (Q : α → ℕ → Prop) :
    Paced (.tick n k) c Q = (n ≤ c ∧ Paced k (c - n) Q) := by
  rw [Paced]

@[simp] theorem paced_read (k : E → CProgram α) (c : ℕ) (Q : α → ℕ → Prop) :
    Paced (.read k) c Q = ∀ x, Paced (k x) (c + gapMax) Q := by
  rw [Paced]

@[simp] theorem paced_grind (b : ℕ) (k : CProgram α) (c : ℕ) (Q : α → ℕ → Prop) :
    Paced (.grind b k) c Q = Paced k (c + gapMax) Q := by
  rw [Paced]

@[simp] theorem paced_commit (h w : ℕ) (k : CProgram α) (c : ℕ) (Q : α → ℕ → Prop) :
    Paced (.commit h w k) c Q = (w ≤ 256 ∧ Paced k (c + gapMax) Q) := by
  rw [Paced]

@[simp] theorem paced_query (i : ℕ) (ps : List ℕ) (k : List (List K) → CProgram α) (c : ℕ)
    (Q : α → ℕ → Prop) : Paced (.query i ps k) c Q =
      (ps.length ≤ 256 ∧ ∀ rows, RowsShaped rows → Paced (k rows) (c + gapMax) Q) := by
  rw [Paced]

@[simp] theorem paced_sample (k : E → CProgram α) (c : ℕ) (Q : α → ℕ → Prop) :
    Paced (.sample k) c Q = ∀ x, Paced (k x) (c + gapMax) Q := by
  rw [Paced]

/- Pacing is read through the equations above: unfolding it on a concrete program would run the
program. -/
attribute [irreducible] Paced

/-- **Monotonicity**: more credit, a weaker postcondition closed upwards. -/
theorem Paced.mono {p : CProgram α} : ∀ {c c' : ℕ} {Q Q' : α → ℕ → Prop}, Paced p c Q →
    c ≤ c' → (∀ a d d', Q a d → d ≤ d' → Q' a d') → Paced p c' Q' := by
  induction p with
  | ret _ => intro _ _ _ _ h hc hQ; rw [paced_ret] at h ⊢; exact hQ _ _ _ h hc
  | fail => intros; exact paced_fail _ _
  | read _ ih =>
    intro _ _ _ _ h hc hQ; rw [paced_read] at h ⊢; exact fun x ↦ ih x (h x) (by omega) hQ
  | sample _ ih =>
    intro _ _ _ _ h hc hQ; rw [paced_sample] at h ⊢; exact fun x ↦ ih x (h x) (by omega) hQ
  | grind _ _ ih => intro _ _ _ _ h hc hQ; rw [paced_grind] at h ⊢; exact ih h (by omega) hQ
  | commit _ _ _ ih =>
    intro _ _ _ _ h hc hQ; rw [paced_commit] at h ⊢; exact ⟨h.1, ih h.2 (by omega) hQ⟩
  | query _ _ _ ih =>
    intro _ _ _ _ h hc hQ; rw [paced_query] at h ⊢
    exact ⟨h.1, fun r hr ↦ ih r (h.2 r hr) (by omega) hQ⟩
  | tick _ _ ih =>
    intro _ _ _ _ h hc hQ; rw [paced_tick] at h ⊢
    exact ⟨by have := h.1; omega, ih h.2 (by omega) hQ⟩

/-- **Sequencing**: the continuation from the credit the first part leaves. -/
theorem Paced.bind {p : CProgram α} {f : α → CProgram β} {R : β → ℕ → Prop} :
    ∀ {c : ℕ} {Q : α → ℕ → Prop}, Paced p c Q → (∀ a d, Q a d → Paced (f a) d R) →
      Paced (p.bind f) c R := by
  induction p with
  | ret _ => intro _ _ h hf; rw [paced_ret] at h; exact hf _ _ h
  | fail => intros; exact paced_fail _ _
  | read _ ih =>
    intro _ _ h hf; rw [paced_read] at h; rw [read_bind, paced_read]
    exact fun x ↦ ih x (h x) hf
  | sample _ ih =>
    intro _ _ h hf; rw [paced_sample] at h; rw [sample_bind, paced_sample]
    exact fun x ↦ ih x (h x) hf
  | grind _ _ ih =>
    intro _ _ h hf; rw [paced_grind] at h; rw [grind_bind, paced_grind]; exact ih h hf
  | commit _ _ _ ih =>
    intro _ _ h hf; rw [paced_commit] at h; rw [commit_bind, paced_commit]; exact ⟨h.1, ih h.2 hf⟩
  | query _ _ _ ih =>
    intro _ _ h hf; rw [paced_query] at h; rw [query_bind, paced_query]
    exact ⟨h.1, fun r hr ↦ ih r (h.2 r hr) hf⟩
  | tick _ _ ih =>
    intro _ _ h hf; rw [paced_tick] at h; rw [tick_bind, paced_tick]; exact ⟨h.1, ih h.2 hf⟩

theorem paced_require_bind (n : ℕ) (P : Prop) [Decidable P] (f : Unit → CProgram β) (c : ℕ)
    (Q : β → ℕ → Prop) : Paced ((require (priced n (decide P))).bind f) c Q ↔
      (n ≤ c ∧ (P → Paced (f ()) (c - n) Q)) := by
  by_cases hP : P <;> simp [require, bind_eq, lift_bind, hP]

theorem paced_require (n : ℕ) (P : Prop) [Decidable P] (c : ℕ) (Q : Unit → ℕ → Prop) :
    Paced (require (priced n (decide P))) c Q ↔ (n ≤ c ∧ (P → Q () (c - n))) := by
  by_cases hP : P <;> simp [require, bind_eq, lift_bind, hP]

theorem paced_liftOption_bind (o : Option α) (f : α → CProgram β) (c : ℕ) (Q : β → ℕ → Prop) :
    Paced ((CProgram.liftOption o).bind f) c Q ↔
      (1 ≤ c ∧ ∀ a, o = some a → Paced (f a) (c - 1) Q) := by
  cases o <;> simp [CProgram.liftOption]

namespace Pays

theorem paced {L D : ℕ} {p : CProgram α} {Q : α → Prop} (h : Pays L D p Q) {c : ℕ} (hc : L ≤ c) :
    Paced p c fun a _ ↦ Q a :=
  (h 0).mono (by omega) fun _ _ _ hq _ ↦ hq.1

theorem weaken {L D L' D' : ℕ} {p : CProgram α} {Q Q' : α → Prop} (h : Pays L D p Q)
    (hL : L ≤ L') (hD : D' ≤ D) (hQ : ∀ a, Q a → Q' a) : Pays L' D' p Q' := fun c ↦
  (h c).mono (by omega) fun _ _ _ hq hd ↦ ⟨hQ _ hq.1, by omega⟩

theorem ret {a : α} {Q : α → Prop} (h : Q a) : Pays 0 0 (.ret a) Q := fun c ↦ by
  rw [paced_ret]; exact ⟨h, by omega⟩

theorem fail {L D : ℕ} {Q : α → Prop} : Pays L D (.fail : CProgram α) Q := fun _ ↦ paced_fail _ _

/-- **Sequencing**: the continuation's lead paid from the first part's gain. -/
theorem bind {L₁ D₁ L₂ D₂ : ℕ} {p : CProgram α} {f : α → CProgram β} {Q : α → Prop}
    {R : β → Prop} (h₁ : Pays L₁ D₁ p Q) (h₂ : ∀ a, Q a → Pays L₂ D₂ (f a) R) (h : L₂ ≤ D₁) :
    Pays L₁ (D₁ - L₂ + D₂) (p >>= f) R := fun c ↦
  (h₁ c).bind fun a d hq ↦ (h₂ a hq.1 (c + D₁ - L₂)).mono (by omega)
    fun _ _ _ hr hd ↦ ⟨hr.1, by omega⟩

/-- **A paying program at a credit of at least its lead.** -/
theorem at_ {L D : ℕ} {p : CProgram α} {Q : α → Prop} (h : Pays L D p Q) {c : ℕ} (hc : L ≤ c) :
    Paced p c fun a d ↦ Q a ∧ c - L + D ≤ d :=
  (h (c - L)).mono (by omega) fun _ _ _ hq hd ↦ ⟨hq.1, by omega⟩

theorem frame {L D : ℕ} {p : CProgram α} {Q : α → Prop} (h : Pays L D p Q) (e : ℕ) :
    Pays (L + e) (D + e) p Q := fun c ↦
  (h (c + e)).mono (by omega) fun _ _ _ hq hd ↦ ⟨hq.1, by omega⟩

/-- **Sequencing** into a continuation that needs no lead. -/
theorem bind0 {L D₁ D₂ : ℕ} {p : CProgram α} {f : α → CProgram β} {Q : α → Prop} {R : β → Prop}
    (h₁ : Pays L D₁ p Q) (h₂ : ∀ a, Q a → Pays 0 D₂ (f a) R) : Pays L (D₁ + D₂) (p >>= f) R :=
  (bind h₁ h₂ (Nat.zero_le _)).weaken le_rfl (by omega) fun _ h ↦ h

theorem tick {n L D L' : ℕ} {k : CProgram α} {Q : α → Prop} (h : Pays L D k Q)
    (hL : n + L ≤ L') : Pays L' D (.tick n k) Q := fun c ↦ by
  rw [paced_tick]
  exact ⟨by omega, (h c).mono (by omega) fun _ _ _ hq hd ↦ ⟨hq.1, by omega⟩⟩

theorem event {L D : ℕ} {Q : α → Prop} {p : CProgram α} (h : Pays L D p Q) (hL : L ≤ gapMax)
    (c : ℕ) : Paced p (c + gapMax) fun a d ↦ Q a ∧ c + (gapMax - L + D) ≤ d :=
  (h (c + gapMax - L)).mono (by omega) fun _ _ _ hq hd ↦ ⟨hq.1, by omega⟩

theorem read {L D : ℕ} {k : E → CProgram α} {Q : α → Prop} (h : ∀ x, Pays L D (k x) Q)
    (hL : L ≤ gapMax) : Pays 0 (gapMax - L + D) (.read k) Q := fun c ↦ by
  rw [paced_read]
  exact fun x ↦ ((h x).event hL c).mono (by omega) fun _ _ _ hq hd ↦ hq.imp_right fun h ↦ by omega

theorem sample {L D : ℕ} {k : E → CProgram α} {Q : α → Prop} (h : ∀ x, Pays L D (k x) Q)
    (hL : L ≤ gapMax) : Pays 0 (gapMax - L + D) (.sample k) Q := fun c ↦ by
  rw [paced_sample]
  exact fun x ↦ ((h x).event hL c).mono (by omega) fun _ _ _ hq hd ↦ hq.imp_right fun h ↦ by omega

theorem grind {L D b : ℕ} {k : CProgram α} {Q : α → Prop} (h : Pays L D k Q)
    (hL : L ≤ gapMax) : Pays 0 (gapMax - L + D) (.grind b k) Q := fun c ↦ by
  rw [paced_grind]
  exact (h.event hL c).mono (by omega) fun _ _ _ hq hd ↦ hq.imp_right fun h ↦ by omega

theorem commit {L D ht w : ℕ} {k : CProgram α} {Q : α → Prop} (h : Pays L D k Q)
    (hL : L ≤ gapMax) (hw : w ≤ 256) : Pays 0 (gapMax - L + D) (.commit ht w k) Q := fun c ↦ by
  rw [paced_commit]
  exact ⟨hw, (h.event hL c).mono (by omega) fun _ _ _ hq hd ↦ hq.imp_right fun h ↦ by omega⟩

theorem query {L D i : ℕ} {ps : List ℕ} {k : List (List K) → CProgram α} {Q : α → Prop}
    (h : ∀ rows, RowsShaped rows → Pays L D (k rows) Q) (hL : L ≤ gapMax) (hps : ps.length ≤ 256) :
    Pays 0 (gapMax - L + D) (.query i ps k) Q := fun c ↦ by
  rw [paced_query]
  exact ⟨hps, fun r hr ↦ ((h r hr).event hL c).mono (by omega) fun _ _ _ hq hd ↦
    hq.imp_right fun h ↦ by omega⟩

theorem lift (x : Counted α) : Pays x.steps 0 (CProgram.lift x) (· = x.val) :=
  tick (ret rfl) (by omega)

theorem lift_le {x : Counted α} {L : ℕ} (h : x.steps ≤ L) :
    Pays L 0 (CProgram.lift x) (· = x.val) := tick (ret rfl) (by omega)

theorem require_le {x : Counted Bool} {L : ℕ} (h : x.steps ≤ L) :
    Pays L 0 (CProgram.require x) fun _ ↦ True := by
  refine (bind (D₂ := 0) (lift_le h) (fun b _ ↦ ?_) (Nat.le_refl 0)).weaken le_rfl (by omega)
    fun _ h ↦ h
  by_cases hb : b = true
  · simp only [hb, ite_true]; exact ret trivial
  · simp only [hb]; exact fail

theorem require (x : Counted Bool) : Pays x.steps 0 (CProgram.require x) fun _ ↦ True := by
  refine (bind (D₂ := 0) (lift x) (fun b _ ↦ ?_) (Nat.le_refl 0)).weaken (by omega) (by omega)
    fun _ h ↦ h
  by_cases hb : b = true
  · simp only [hb, ite_true]; exact ret trivial
  · simp only [hb]; exact fail

theorem liftOption (o : Option α) : Pays 1 0 (CProgram.liftOption o) fun a ↦ o = some a := by
  cases o with
  | none => exact tick (L := 0) fail (by omega)
  | some a => exact tick (ret rfl) (by omega)

theorem readScalar : Pays 0 gapMax CProgram.readScalar fun _ ↦ True :=
  (read (fun _ ↦ ret trivial) (Nat.zero_le _)).weaken le_rfl (by omega) fun _ h ↦ h

theorem sampleChallenge : Pays 0 gapMax CProgram.sampleChallenge fun _ ↦ True :=
  (sample (fun _ ↦ ret trivial) (Nat.zero_le _)).weaken le_rfl (by omega) fun _ h ↦ h

theorem readScalars : ∀ n, Pays 0 (n * gapMax) (CProgram.readScalars n) fun l ↦ l.length = n
  | 0 => ret rfl
  | n + 1 => by
    refine (bind readScalar (fun x _ ↦ bind (readScalars n) (fun xs hx ↦ ret (by
      simp only [List.length_cons, hx])) (Nat.zero_le _)) (Nat.zero_le _)).weaken le_rfl ?_
      fun _ h ↦ h
    rw [Nat.succ_mul]; omega

theorem readScalars_pos {n : ℕ} (hn : 1 ≤ n) :
    Pays 0 gapMax (CProgram.readScalars n) fun l ↦ l.length = n :=
  (readScalars n).weaken le_rfl (Nat.le_mul_of_pos_left _ hn) fun _ h ↦ h

theorem sampleChallenges : ∀ n, Pays 0 (n * gapMax) (CProgram.sampleChallenges n)
    fun l ↦ l.length = n
  | 0 => ret rfl
  | n + 1 => by
    refine (bind sampleChallenge (fun x _ ↦ bind (sampleChallenges n) (fun xs hx ↦ ret (by
      simp only [List.length_cons, hx])) (Nat.zero_le _)) (Nat.zero_le _)).weaken le_rfl ?_
      fun _ h ↦ h
    rw [Nat.succ_mul]; omega

theorem sampleChallenges_pos {n : ℕ} (hn : 1 ≤ n) :
    Pays 0 gapMax (CProgram.sampleChallenges n) fun l ↦ l.length = n :=
  (sampleChallenges n).weaken le_rfl (Nat.le_mul_of_pos_left _ hn) fun _ h ↦ h

theorem grindProofOfWork (b : ℕ) : Pays 1 0 (CProgram.grindProofOfWork b) fun _ ↦ True := by
  unfold CProgram.grindProofOfWork
  refine tick (L := 0) ?_ (by omega)
  split
  · exact ret trivial
  · exact (grind (ret trivial) (Nat.zero_le _)).weaken le_rfl (Nat.zero_le _) fun _ h ↦ h

theorem readCommitment (ht w : ℕ) (hw : w ≤ 256) :
    Pays 0 gapMax (CProgram.readCommitment ht w) fun _ ↦ True :=
  (commit (ret trivial) (Nat.zero_le _) hw).weaken le_rfl (by omega) fun _ h ↦ h

theorem queryOpenings (i : ℕ) (ps : List ℕ) (hps : ps.length ≤ 256) :
    Pays 0 gapMax (CProgram.queryOpenings i ps) RowsShaped :=
  (query (fun r hr ↦ ret hr) (Nat.zero_le _) hps).weaken le_rfl (by omega) fun _ h ↦ h

end Pays

end Pacing

/-- **Symbolic execution of a counted program's pacing.** -/
macro "cexec" : tactic => `(tactic| try simp only [CProgram.bind_eq, CProgram.pure_eq,
  CProgram.ret_bind, CProgram.tick_bind, CProgram.fail_bind, CProgram.read_bind,
  CProgram.sample_bind, CProgram.grind_bind, CProgram.commit_bind, CProgram.query_bind,
  CProgram.lift_bind, CProgram.lift, CProgram.readScalar, CProgram.sampleChallenge,
  CProgram.queryOpenings,
  CProgram.readCommitment, paced_ret, paced_fail, paced_tick, paced_read, paced_sample,
  paced_grind, paced_commit, paced_query, Counted.priced_steps, Counted.priced_val,
  paced_require_bind, paced_require, paced_liftOption_bind])

/-- The arithmetic of a pacing, `gapMax` a numeral. -/
macro "parith" : tactic => `(tactic| ((try simp only [gapMax_eq, Counted.priced_steps,
  List.length_map, List.length_cons, List.length_nil, List.length_append] at *) <;> omega))

end
end Recursion

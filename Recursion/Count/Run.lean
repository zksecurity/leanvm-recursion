/-
  Recursion.Count.Run

  The counted runs of a verifier program within leanVM's cost calculus: their steps, the history's
  length and the roots' heights.
-/

module

public import Recursion.Count.Check
public import LeanVM.Protocol.Verifier.Cost

/-!
# The counted runs, bounded

leanVM's cost calculus (`VerifierProgram.Costs height p n Q`) bounds every run of `p` by `n`
quarters, every commitment of height at most `height`: a read, a sample, a proof of work and a
commitment cost at least one quarter each, and an opening of `k` positions `4·k·(1 + height)`. A
run reads one phase of openings per opening. So a run from a state with the openings `os` has at
most `n + |os|` events, each of price at most `runEventPrice`, and its openings cost
`openingsPrice` (`xrunW_steps_le`, `run_steps_le`). Its history has at most `n + |os|` events
more (`xrunW_length_le`), and its roots at most `n` more, each of height at most `height`
(`run_roots`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom VerifierProgram
open Recursion.Counted

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

theorem openCost_ge (ht k : ℕ) : k ≤ openCost ht k := by
  unfold openCost
  have : k ≤ k * (1 + ht) := Nat.le_mul_of_pos_right k (by omega)
  omega

theorem le_bound {x R k z : ℕ} (h : x ≤ R + z) : x ≤ (k + 1) * R + z := by
  have : R ≤ (k + 1) * R := Nat.le_mul_of_pos_left R (Nat.succ_pos k)
  omega

section Run

variable (H : Bytes → Option Digest) (hp : ℕ → ℕ)

theorem phase_le_openingsPrice (phase : List Opening) (rest : List (List Opening)) :
    openingsPrice hp (phase :: rest) = phasePrice hp phase + openingsPrice hp rest := by
  simp [openingsPrice]

/-- **The counted run with history, bounded.** -/
theorem xrunW_steps_le (W : Digest → ℕ → ℕ → Counted Word) (ht Wp : ℕ)
    (hW : ∀ r h w, h ≤ ht → (W r h w).steps ≤ Wp) {α : Type} (p : VerifierProgram α) :
    ∀ (n : ℕ) (Q : α → Prop) (s : VerifierProgramState) (h : List Ev), p.Costs ht n Q →
      (Steps.xrunW H hp W (CProgram.ofVP p) s h).steps ≤
        (n + s.openings.length + 1) *
          runEventPrice h.length s.roots.length n s.openings.length Wp +
        openingsPrice hp s.openings := by
  induction p with
  | ret a => intro n Q s h _; simp only [Steps.xrunW, CProgram.ofVP, step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | fail => intro n Q s h _; simp only [Steps.xrunW, CProgram.ofVP, step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | read k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, append_steps, append_val, tick]
        have := ih x (n - 1) Q { s with sponge := sp, stream := xs } (h ++ [Ev.read x]) (hk x)
        simp only [List.length_append, List.length_singleton] at this
        have hX : runEventPrice (h.length + 1) s.roots.length (n - 1) s.openings.length Wp ≤
            runEventPrice h.length s.roots.length n s.openings.length Wp := by
          unfold runEventPrice; omega
        have hE := Nat.mul_le_mul (le_refl (n - 1 + s.openings.length + 1)) hX
        have hE' : (n - 1 + s.openings.length + 1) *
            runEventPrice h.length s.roots.length n s.openings.length Wp + runEventPrice h.length
              s.roots.length n s.openings.length Wp ≤ (n + s.openings.length + 1) *
            runEventPrice h.length s.roots.length n s.openings.length Wp := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
        have : spongePrice + (h.length + 1 + 1) ≤
            runEventPrice h.length s.roots.length n s.openings.length Wp := by
          unfold runEventPrice; omega
        omega
  | sample k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    simp only [Steps.xrunW, CProgram.ofVP, bind_steps, squeezeS, priced_steps, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [bind_steps, append_steps, append_val, tick]
      have := ih r.1 (n - 4) Q { s with sponge := r.2 } (h ++ [Ev.sample r.1]) (hk r.1)
      simp only [List.length_append, List.length_singleton] at this
      have hX : runEventPrice (h.length + 1) s.roots.length (n - 4) s.openings.length Wp ≤
          runEventPrice h.length s.roots.length n s.openings.length Wp := by
        unfold runEventPrice; omega
      have hE := Nat.mul_le_mul (le_refl (n - 4 + s.openings.length + 1)) hX
      have hE' : (n - 4 + s.openings.length + 1) *
          runEventPrice h.length s.roots.length n s.openings.length Wp + runEventPrice h.length
            s.roots.length n s.openings.length Wp ≤ (n + s.openings.length + 1) *
          runEventPrice h.length s.roots.length n s.openings.length Wp := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
      have : spongePrice + (h.length + 1 + 1) ≤
          runEventPrice h.length s.roots.length n s.openings.length Wp := by
        unfold runEventPrice; omega
      omega
  | grind b k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_steps, absorbS, squeezeS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, priced_steps, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
        · simp only [bind_steps, tick_steps]
          split
          · simp only [bind_steps, append_steps, append_val, tick]
            have := ih (n - 5) Q { s with sponge := r.2, stream := xs } (h ++ [Ev.grind b]) hk
            simp only [List.length_append, List.length_singleton] at this
            have hX : runEventPrice (h.length + 1) s.roots.length (n - 5) s.openings.length Wp ≤
                runEventPrice h.length s.roots.length n s.openings.length Wp := by
              unfold runEventPrice; omega
            have hE := Nat.mul_le_mul (le_refl (n - 5 + s.openings.length + 1)) hX
            have hE' : (n - 5 + s.openings.length + 1) *
                runEventPrice h.length s.roots.length n s.openings.length Wp + runEventPrice
                  h.length s.roots.length n s.openings.length Wp ≤ (n + s.openings.length + 1) *
                runEventPrice h.length s.roots.length n s.openings.length Wp := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
            have : 2 * spongePrice + 1 + (h.length + 1 + 1) ≤
                runEventPrice h.length s.roots.length n s.openings.length Wp := by
              unfold runEventPrice; omega
            omega
          · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | commit ht' w k ih =>
    intro n Q s h hc
    obtain ⟨hh, h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, priced_steps, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
        · simp only [bind_steps, tick_steps]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
          · simp only [bind_steps, append_steps, append_val, tick]
            have hw := hW root ht' w hh
            have := ih (n - 2) Q
              { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] }
              (h ++ [Ev.commit ht' w (W root ht' w).val]) hk
            simp only [List.length_append, List.length_singleton] at this
            have hX : runEventPrice (h.length + 1) (s.roots.length + 1) (n - 2) s.openings.length
                Wp ≤ runEventPrice h.length s.roots.length n s.openings.length Wp := by
              unfold runEventPrice; omega
            have hE := Nat.mul_le_mul (le_refl (n - 2 + s.openings.length + 1)) hX
            have hE' : (n - 2 + s.openings.length + 1) *
                runEventPrice h.length s.roots.length n s.openings.length Wp + runEventPrice
                  h.length s.roots.length n s.openings.length Wp ≤ (n + s.openings.length + 1) *
                runEventPrice h.length s.roots.length n s.openings.length Wp := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
            have : 2 * spongePrice + 1 + (s.roots.length + 1) + Wp + (h.length + 1) + 1 ≤
                runEventPrice h.length s.roots.length n s.openings.length Wp := by
              unfold runEventPrice; omega
            omega
  | query i ps k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    have hps := openCost_ge ht ps.length
    simp only [Steps.xrunW, CProgram.ofVP, bind_steps, tick]
    rcases hr : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [bind_steps, openS, priced_steps, priced_val]
      have hmin : min i s.roots.length ≤ s.roots.length := min_le_right _ _
      rcases openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp only [step_steps, phase_le_openingsPrice, openPrice]
        rw [ho] at *; simp only [List.length_cons]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [step_steps, phase_le_openingsPrice, openPrice]
        simp only [List.length_cons]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, append_steps, append_val]
        have := ih rows (n - openCost ht ps.length) Q { s with openings := rest }
          (h ++ [Ev.query rows]) (hk rows)
        simp only [List.length_append, List.length_singleton] at this
        simp only [phase_le_openingsPrice, openPrice, List.length_cons]
        have hX : runEventPrice (h.length + 1) s.roots.length (n - openCost ht ps.length)
            rest.length Wp ≤ runEventPrice h.length s.roots.length n (rest.length + 1) Wp := by
          unfold runEventPrice; omega
        have hE := Nat.mul_le_mul (le_refl (n - openCost ht ps.length + rest.length + 1)) hX
        have hE' : (n - openCost ht ps.length + rest.length + 1) *
            runEventPrice h.length s.roots.length n (rest.length + 1) Wp + runEventPrice
              h.length s.roots.length n (rest.length + 1) Wp ≤ (n + (rest.length + 1) + 1) *
            runEventPrice h.length s.roots.length n (rest.length + 1) Wp := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
        have : s.roots.length + 1 + ps.length + (h.length + 1) + 1 ≤
            runEventPrice h.length s.roots.length n (rest.length + 1) Wp := by
          unfold runEventPrice; omega
        omega

/-- **The counted run, bounded.** -/
theorem run_steps_le (ht : ℕ) {α : Type} (p : VerifierProgram α) :
    ∀ (n : ℕ) (Q : α → Prop) (s : VerifierProgramState), p.Costs ht n Q →
      (run H hp (CProgram.ofVP p) s).steps ≤
        (n + s.openings.length + 1) * runEventPrice 0 s.roots.length n s.openings.length 0 +
        openingsPrice hp s.openings := by
  induction p with
  | ret a => intro n Q s _; simp only [run, CProgram.ofVP, step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | fail => intro n Q s _; simp only [run, CProgram.ofVP, step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | read k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [run, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [run, CProgram.ofVP, hs, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, tick]
        have := ih x (n - 1) Q { s with sponge := sp, stream := xs } (hk x)
        dsimp only at this
        have hX : runEventPrice 0 s.roots.length (n - 1) s.openings.length 0 ≤
            runEventPrice 0 s.roots.length n s.openings.length 0 := by
          unfold runEventPrice; omega
        have hE := Nat.mul_le_mul (le_refl (n - 1 + s.openings.length + 1)) hX
        have hE' : (n - 1 + s.openings.length + 1) *
            runEventPrice 0 s.roots.length n s.openings.length 0 + runEventPrice 0
              s.roots.length n s.openings.length 0 ≤ (n + s.openings.length + 1) *
            runEventPrice 0 s.roots.length n s.openings.length 0 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
        have : spongePrice + 1 ≤ runEventPrice 0 s.roots.length n s.openings.length 0 := by
          unfold runEventPrice; omega
        omega
  | sample k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    simp only [run, CProgram.ofVP, bind_steps, squeezeS, priced_steps, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [bind_steps, tick]
      have := ih r.1 (n - 4) Q { s with sponge := r.2 } (hk r.1)
      dsimp only at this
      have hX : runEventPrice 0 s.roots.length (n - 4) s.openings.length 0 ≤
          runEventPrice 0 s.roots.length n s.openings.length 0 := by
        unfold runEventPrice; omega
      have hE := Nat.mul_le_mul (le_refl (n - 4 + s.openings.length + 1)) hX
      have hE' : (n - 4 + s.openings.length + 1) *
          runEventPrice 0 s.roots.length n s.openings.length 0 + runEventPrice 0
            s.roots.length n s.openings.length 0 ≤ (n + s.openings.length + 1) *
          runEventPrice 0 s.roots.length n s.openings.length 0 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
      have : spongePrice + 1 ≤ runEventPrice 0 s.roots.length n s.openings.length 0 := by
        unfold runEventPrice; omega
      omega
  | grind b k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [run, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [run, CProgram.ofVP, hs, bind_steps, absorbS, squeezeS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, priced_steps, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
        · simp only [bind_steps, tick_steps]
          split
          · simp only [bind_steps, tick]
            have := ih (n - 5) Q { s with sponge := r.2, stream := xs } hk
            dsimp only at this
            have hX : runEventPrice 0 s.roots.length (n - 5) s.openings.length 0 ≤
                runEventPrice 0 s.roots.length n s.openings.length 0 := by
              unfold runEventPrice; omega
            have hE := Nat.mul_le_mul (le_refl (n - 5 + s.openings.length + 1)) hX
            have hE' : (n - 5 + s.openings.length + 1) *
                runEventPrice 0 s.roots.length n s.openings.length 0 + runEventPrice 0
                  s.roots.length n s.openings.length 0 ≤ (n + s.openings.length + 1) *
                runEventPrice 0 s.roots.length n s.openings.length 0 := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
            have : 2 * spongePrice + 2 ≤ runEventPrice 0 s.roots.length n s.openings.length 0 := by
              unfold runEventPrice; omega
            omega
          · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
  | commit ht' w k ih =>
    intro n Q s hc
    obtain ⟨hh, h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [run, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [run, CProgram.ofVP, hs, step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [run, CProgram.ofVP, hs, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps, priced_steps, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
        · simp only [bind_steps, tick_steps]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
          · simp only [bind_steps, append_steps, append_val, tick]
            have := ih (n - 2) Q
              { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] } hk
            simp only [List.length_append, List.length_singleton] at this
            have hX : runEventPrice 0 (s.roots.length + 1) (n - 2) s.openings.length 0 ≤
                runEventPrice 0 s.roots.length n s.openings.length 0 := by
              unfold runEventPrice; omega
            have hE := Nat.mul_le_mul (le_refl (n - 2 + s.openings.length + 1)) hX
            have hE' : (n - 2 + s.openings.length + 1) *
                runEventPrice 0 s.roots.length n s.openings.length 0 + runEventPrice 0
                  s.roots.length n s.openings.length 0 ≤ (n + s.openings.length + 1) *
                runEventPrice 0 s.roots.length n s.openings.length 0 := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
            have : 2 * spongePrice + 1 + (s.roots.length + 1) + 1 ≤
                runEventPrice 0 s.roots.length n s.openings.length 0 := by
              unfold runEventPrice; omega
            omega
  | query i ps k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    have hps := openCost_ge ht ps.length
    simp only [run, CProgram.ofVP, bind_steps, tick]
    rcases hr : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [step_steps]; exact le_bound (by unfold runEventPrice; omega)
    · simp only [bind_steps, openS, priced_steps, priced_val]
      have hmin : min i s.roots.length ≤ s.roots.length := min_le_right _ _
      rcases openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp only [step_steps, phase_le_openingsPrice, openPrice]
        simp only [List.length_cons]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [step_steps, phase_le_openingsPrice, openPrice]
        simp only [List.length_cons]; exact le_bound (by unfold runEventPrice; omega)
      · simp only [bind_steps]
        have := ih rows (n - openCost ht ps.length) Q { s with openings := rest } (hk rows)
        dsimp only at this
        simp only [phase_le_openingsPrice, openPrice, List.length_cons]
        have hX : runEventPrice 0 s.roots.length (n - openCost ht ps.length) rest.length 0 ≤
            runEventPrice 0 s.roots.length n (rest.length + 1) 0 := by
          unfold runEventPrice; omega
        have hE := Nat.mul_le_mul (le_refl (n - openCost ht ps.length + rest.length + 1)) hX
        have hE' : (n - openCost ht ps.length + rest.length + 1) *
            runEventPrice 0 s.roots.length n (rest.length + 1) 0 + runEventPrice 0
              s.roots.length n (rest.length + 1) 0 ≤ (n + (rest.length + 1) + 1) *
            runEventPrice 0 s.roots.length n (rest.length + 1) 0 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul (by omega) le_rfl
        have : s.roots.length + 1 + ps.length + 1 ≤
            runEventPrice 0 s.roots.length n (rest.length + 1) 0 := by
          unfold runEventPrice; omega
        omega

/-- **The history of a counted run has at most `n + |os|` events more.** -/
theorem xrunW_length_le (W : Digest → ℕ → ℕ → Counted Word) (ht : ℕ) {α : Type}
    (p : VerifierProgram α) :
    ∀ (n : ℕ) (Q : α → Prop) (s : VerifierProgramState) (h : List Ev), p.Costs ht n Q →
      ∀ {a : α} {s' : VerifierProgramState} {hist : List Ev},
      (Steps.xrunW H hp W (CProgram.ofVP p) s h).val = some (a, s', hist) →
        hist.length ≤ h.length + n + s.openings.length := by
  induction p with
  | ret a =>
    intro n Q s h _ a' s' hist hr
    simp only [Steps.xrunW, CProgram.ofVP, step_val, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    omega
  | fail => intro n Q s h _ a' s' hist hr; simp [Steps.xrunW, CProgram.ofVP] at hr
  | read k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, CProgram.ofVP, hs]
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp
      · intro a' s' hist hr
        simp only [bind_val, append_val] at hr
        have := ih x (n - 1) Q _ _ (hk x) hr
        simp only [List.length_append, List.length_singleton] at this
        omega
  | sample k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    simp only [Steps.xrunW, CProgram.ofVP, bind_val, squeezeS, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp
    · intro a' s' hist hr
      simp only [bind_val, append_val] at hr
      have := ih r.1 (n - 4) Q _ _ (hk r.1) hr
      simp only [List.length_append, List.length_singleton] at this
      omega
  | grind b k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, CProgram.ofVP, hs]
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_val, absorbS, squeezeS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp
      · simp only [bind_val, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp
        · simp only [bind_val]
          split
          · intro a' s' hist hr
            simp only [bind_val, append_val] at hr
            have := ih (n - 5) Q _ _ hk hr
            simp only [List.length_append, List.length_singleton] at this
            omega
          · simp
  | commit ht' w k ih =>
    intro n Q s h hc
    obtain ⟨hh, h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [Steps.xrunW, CProgram.ofVP, hs]
    · simp [Steps.xrunW, CProgram.ofVP, hs]
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp
      · simp only [bind_val, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp
        · simp only [bind_val]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp
          · intro a' s' hist hr
            simp only [bind_val, append_val] at hr
            have := ih (n - 2) Q _ _ hk hr
            simp only [List.length_append, List.length_singleton] at this
            omega
  | query i ps k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    simp only [Steps.xrunW, CProgram.ofVP, bind_val]
    rcases hro : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp
    · simp
    · simp
    · simp only [bind_val, openS, priced_val]
      rcases openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp
      · simp
      · intro a' s' hist hr
        simp only [bind_val, append_val] at hr
        have := ih rows _ Q _ _ (hk rows) hr
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega

/-- **The roots of a counted run**: at most `n` more, each of height at most `ht`. -/
theorem run_roots (ht : ℕ) {α : Type} (p : VerifierProgram α) :
    ∀ (n : ℕ) (Q : α → Prop) (s : VerifierProgramState), p.Costs ht n Q →
      ∀ {a : α} {s' : VerifierProgramState}, (Steps.run H hp (CProgram.ofVP p) s).val = some (some (a, s')) →
        s'.roots.length ≤ s.roots.length + n ∧
          ((∀ r ∈ s.roots, r.2.1 ≤ ht) → ∀ r ∈ s'.roots, r.2.1 ≤ ht) := by
  induction p with
  | ret a =>
    intro n Q s _ a' s' hr
    simp only [Steps.run, CProgram.ofVP, step_val, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨by omega, fun h ↦ h⟩
  | fail => intro n Q s _ a' s' hr; simp [Steps.run, CProgram.ofVP] at hr
  | read k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.run, CProgram.ofVP, hs]
    · simp only [Steps.run, CProgram.ofVP, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp
      · intro a' s' hr
        simp only [bind_val] at hr
        have := ih x (n - 1) Q _ (hk x) hr
        dsimp only at this
        exact ⟨by omega, this.2⟩
  | sample k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    simp only [Steps.run, CProgram.ofVP, bind_val, squeezeS, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp
    · intro a' s' hr
      simp only [bind_val] at hr
      have := ih r.1 (n - 4) Q _ (hk r.1) hr
      dsimp only at this
      exact ⟨by omega, this.2⟩
  | grind b k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.run, CProgram.ofVP, hs]
    · simp only [Steps.run, CProgram.ofVP, hs, bind_val, absorbS, squeezeS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp
      · simp only [bind_val, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp
        · simp only [bind_val]
          split
          · intro a' s' hr
            simp only [bind_val] at hr
            have := ih (n - 5) Q _ hk hr
            dsimp only at this
            exact ⟨by omega, this.2⟩
          · simp
  | commit ht' w k ih =>
    intro n Q s hc
    obtain ⟨hh, h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [Steps.run, CProgram.ofVP, hs]
    · simp [Steps.run, CProgram.ofVP, hs]
    · simp only [Steps.run, CProgram.ofVP, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp
      · simp only [bind_val, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp
        · simp only [bind_val]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp
          · intro a' s' hr
            simp only [bind_val, append_val] at hr
            have := ih (n - 2) Q _ hk hr
            simp only [List.length_append, List.length_singleton] at this
            refine ⟨by omega, fun hR r' hr' ↦ this.2 (fun r hr ↦ ?_) r' hr'⟩
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | rfl
            · exact hR r hr
            · exact hh
  | query i ps k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    simp only [Steps.run, CProgram.ofVP, bind_val]
    rcases hro : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp
    · simp
    · simp
    · simp only [bind_val, openS, priced_val]
      rcases openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp
      · simp
      · intro a' s' hr
        simp only [bind_val] at hr
        have := ih rows _ Q _ (hk rows) hr
        dsimp only at this
        exact ⟨by omega, this.2⟩

end Run

/-- **The openings of a history are shaped**: at most `256` rows of at most `256` words. -/
def HistShaped (l : List Ev) : Prop := ∀ rows, Ev.query rows ∈ l → RowsShaped rows

theorem HistShaped.tail {e : Ev} {l : List Ev} (h : HistShaped (e :: l)) : HistShaped l :=
  fun rows hr ↦ h rows (List.mem_cons_of_mem _ hr)

theorem HistShaped.prefix {l₁ l₂ : List Ev} (h : HistShaped (l₁ ++ l₂)) : HistShaped l₁ :=
  fun rows hr ↦ h rows (List.mem_append_left _ hr)

theorem HistShaped.suffix {l₁ l₂ : List Ev} (h : HistShaped (l₁ ++ l₂)) : HistShaped l₂ :=
  fun rows hr ↦ h rows (List.mem_append_right _ hr)

/-- **The counted walk** `after p l` of a program paced from `c`: at most two steps per event, its
computation, and one. -/
theorem after_steps_le {α : Type} : ∀ (p : CProgram α) (l : List Ev) {c : ℕ} {Q : α → ℕ → Prop},
    Paced p c Q → HistShaped l → (after p l).steps ≤ 2 * l.length + 1 + c + gapMax * l.length
  | .tick n k, l, c, Q, hp, hl => by
    rw [paced_tick] at hp
    have := after_steps_le k l hp.2 hl
    simp only [after, bind_steps, tick_steps]
    omega
  | .ret _, [], _, _, _, _ => by simp [after]
  | .fail, [], _, _, _, _ => by simp [after]
  | .read _, [], _, _, _, _ => by simp [after]
  | .sample _, [], _, _, _, _ => by simp [after]
  | .grind _ _, [], _, _, _, _ => by simp [after]
  | .commit _ _ _, [], _, _, _, _ => by simp [after]
  | .query _ _ _, [], _, _, _, _ => by simp [after]
  | .ret _, e :: _, _, _, _, _ => by cases e <;> simp [after] <;> omega
  | .fail, e :: _, _, _, _, _ => by cases e <;> simp [after] <;> omega
  | .read k, e :: es, c, Q, hp, hl => by
    rw [paced_read] at hp
    cases e with
    | read x =>
      have := after_steps_le (k x) es (hp x) hl.tail
      simp only [after, bind_steps, tick_steps, List.length_cons, Nat.mul_succ]; omega
    | _ => simp [after]; omega
  | .sample k, e :: es, c, Q, hp, hl => by
    rw [paced_sample] at hp
    cases e with
    | sample x =>
      have := after_steps_le (k x) es (hp x) hl.tail
      simp only [after, bind_steps, tick_steps, List.length_cons, Nat.mul_succ]; omega
    | _ => simp [after]; omega
  | .grind b k, e :: es, c, Q, hp, hl => by
    rw [paced_grind] at hp
    cases e with
    | grind b' =>
      have := after_steps_le k es hp hl.tail
      simp only [after, bind_steps, tick_steps, List.length_cons, Nat.mul_succ]
      split
      · omega
      · simp only [step_steps]; omega
    | _ => simp [after]; omega
  | .commit h w k, e :: es, c, Q, hp, hl => by
    rw [paced_commit] at hp
    cases e with
    | commit h' w' word =>
      have := after_steps_le k es hp.2 hl.tail
      simp only [after, bind_steps, tick_steps, List.length_cons, Nat.mul_succ]
      split
      · omega
      · simp only [step_steps]; omega
    | _ => simp [after]; omega
  | .query i ps k, e :: es, c, Q, hp, hl => by
    rw [paced_query] at hp
    cases e with
    | query rows =>
      have := after_steps_le (k rows) es (hp.2 rows (hl rows List.mem_cons_self)) hl.tail
      simp only [after, bind_steps, tick_steps, List.length_cons, Nat.mul_succ]; omega
    | _ => simp [after]; omega

end
end Recursion.Steps

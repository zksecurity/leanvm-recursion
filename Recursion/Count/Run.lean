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
  | ret a =>
    intro n Q s h _
    simp only [Steps.xrunW, CProgram.ofVP, step_steps]
    exact le_bound (by unfold runEventPrice; omega)
  | fail =>
    intro n Q s h _
    simp only [Steps.xrunW, CProgram.ofVP, step_steps]
    exact le_bound (by unfold runEventPrice; omega)
  | read k ih =>
    intro n Q s h hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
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
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, bind_steps, absorbS, squeezeS, priced_steps,
        priced_val]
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
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
    · simp only [Steps.xrunW, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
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
  | ret a =>
    intro n Q s _
    simp only [run, CProgram.ofVP, step_steps]
    exact le_bound (by unfold runEventPrice; omega)
  | fail =>
    intro n Q s _
    simp only [run, CProgram.ofVP, step_steps]
    exact le_bound (by unfold runEventPrice; omega)
  | read k ih =>
    intro n Q s hc
    obtain ⟨h1, hk⟩ := hc
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [run, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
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
    · simp only [run, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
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
    · simp only [run, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
    · simp only [run, CProgram.ofVP, hs, step_steps]
      exact le_bound (by unfold runEventPrice; omega)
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
      ∀ {a : α} {s' : VerifierProgramState},
        (Steps.run H hp (CProgram.ofVP p) s).val = some (some (a, s')) →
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

section Ticks

variable (H : Bytes → Option Digest) (hp : ℕ → ℕ)

theorem openAll_rows (root : Digest) (ht w : ℕ) : ∀ (qs : List ℕ) (os : List Opening)
    {rows : List (List K)} {rest : List Opening},
    openAllWithHash (m := Option) H root ht w qs os = some (some (rows, rest)) →
      rows.length = qs.length ∧ ∀ r ∈ rows, ∃ o ∈ os, r = o.leaf
  | [], os, rows, rest, h => by
    simp only [openAllWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | _ :: _, [], _, _, h => by simp [openAllWithHash] at h
  | q :: qs, o :: os, rows, rest, h => by
    simp only [openAllWithHash] at h
    rcases ho : openOneWithHash (m := Option) H root ht w q o with _ | _ | _
    · simp [ho] at h
    · simp [ho] at h
    · rcases hr : openAllWithHash (m := Option) H root ht w qs os with _ | _ | ⟨rows', rest'⟩
      · simp [ho, hr] at h
      · simp [ho, hr] at h
      · simp [ho, hr] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨h1, h2⟩ := openAll_rows root ht w qs os hr
        refine ⟨by simp [h1], fun r hr' ↦ ?_⟩
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨o, List.mem_cons_self, rfl⟩
        · obtain ⟨o', ho', e⟩ := h2 r hr'
          exact ⟨o', List.mem_cons_of_mem _ ho', e⟩

/-- **An opened phase's rows**: one per position, each of the commitment's width. -/
theorem openPhase_rows {root : Digest} {ht w : ℕ} {ps : List ℕ} {phase : List Opening}
    {rows : List (List K)}
    (h : openPhaseWithHash (m := Option) H root ht w ps phase = some (some rows)) :
    rows.length = ps.length ∧ ∀ r ∈ rows, r.length = w := by
  unfold openPhaseWithHash at h
  split at h
  · rename_i hg
    rcases hr : openAllWithHash (m := Option) H root ht w ps phase with _ | _ | ⟨rows', rest⟩
    · simp [hr] at h
    · simp [hr] at h
    · simp [hr] at h
      subst h
      obtain ⟨h1, h2⟩ := openAll_rows H root ht w ps phase hr
      refine ⟨h1, fun r hr' ↦ ?_⟩
      obtain ⟨o, ho, rfl⟩ := h2 r hr'
      exact (hg.1 o ho).1
  · simp [pure] at h

/-- The roots of a state, of at most `256` words wide. -/
def RootsNarrow (s : VerifierProgramState) : Prop := ∀ r ∈ s.roots, r.2.2 ≤ 256

theorem rows_shaped {s : VerifierProgramState} (hs : RootsNarrow s) {i : ℕ} {root : Digest}
    {ht w : ℕ} (hi : s.roots[i]? = some (root, ht, w)) {ps : List ℕ} (hps : ps.length ≤ 256)
    {phase : List Opening} {rows : List (List K)}
    (h : openPhaseWithHash (m := Option) H root ht w ps phase = some (some rows)) :
    RowsShaped rows := by
  obtain ⟨h1, h2⟩ := openPhase_rows H h
  have hw := hs _ (List.mem_of_getElem? hi)
  exact ⟨h1 ▸ hps, fun r hr ↦ (h2 r hr).trans_le hw⟩

/-- **The counted run with history of a paced program**: the run of its events, the steps it
spends between them, at most its credit and `gapMax` per event. -/
theorem xrunW_ticks (W : Digest → ℕ → ℕ → Counted Word) (ht : ℕ) {α : Type} :
    ∀ (p : CProgram α) (n : ℕ) (Q' : α → Prop) (s : VerifierProgramState) (h : List Ev)
      {c : ℕ} {Q : α → ℕ → Prop}, p.erase.Costs ht n Q' → Paced p c Q → RootsNarrow s →
      (Steps.xrunW H hp W p s h).steps ≤
        (Steps.xrunW H hp W (CProgram.ofVP p.erase) s h).steps + c +
          gapMax * (n + s.openings.length)
  | .tick m k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_tick] at hpc
    have := xrunW_ticks W ht k n Q' s h hc hpc.2 hs
    simp only [Steps.xrunW, CProgram.erase_tick, bind_steps, tick_steps] at this ⊢
    omega
  | .ret _, n, Q', s, h, c, Q, hc, hpc, hs => by
    simp only [Steps.xrunW, CProgram.erase, CProgram.ofVP]; omega
  | .fail, n, Q', s, h, c, Q, hc, hpc, hs => by
    simp only [Steps.xrunW, CProgram.erase, CProgram.ofVP]; omega
  | .read k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_read] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, hst]; omega
    · simp only [Steps.xrunW, hst, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_steps]; omega
      · simp only [bind_steps, append_steps, append_val, tick_steps]
        have := xrunW_ticks W ht (k x) (n - 1) Q' { s with sponge := sp, stream := xs }
          (h ++ [Ev.read x]) (hk x) (hpc x) hs
        simp only [gapMax_eq] at this ⊢
        omega
  | .sample k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_sample] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    simp only [Steps.xrunW, bind_steps, squeezeS, priced_steps, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_steps]; omega
    · simp only [bind_steps, append_steps, append_val, tick_steps]
      have := xrunW_ticks W ht (k r.1) (n - 4) Q' { s with sponge := r.2 }
        (h ++ [Ev.sample r.1]) (hk r.1) (hpc r.1) hs
      simp only [gapMax_eq] at this ⊢
      omega
  | .grind b k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_grind] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, hst]; omega
    · simp only [Steps.xrunW, hst, bind_steps, absorbS, squeezeS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_steps]; omega
      · simp only [bind_steps, priced_steps, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_steps]; omega
        · simp only [bind_steps, tick_steps]
          by_cases hpow : powOk b r.1 = true
          · simp only [hpow, ite_true, bind_steps, append_steps, append_val, tick_steps]
            have := xrunW_ticks W ht k (n - 5) Q' { s with sponge := r.2, stream := xs }
              (h ++ [Ev.grind b]) hk hpc hs
            simp only [gapMax_eq] at this ⊢
            omega
          · simp only [hpow, Bool.false_eq_true, ite_false]; omega
  | .commit ht' w k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_commit] at hpc
    obtain ⟨-, h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [Steps.xrunW, hst]; omega
    · simp only [Steps.xrunW, hst]; omega
    · simp only [Steps.xrunW, hst, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_steps]; omega
      · simp only [bind_steps, priced_steps, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_steps]; omega
        · simp only [bind_steps, tick_steps]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_steps]; omega
          · simp only [bind_steps, append_steps, append_val, tick_steps]
            have hs' : RootsNarrow
                { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] } := by
              intro r hr
              rcases List.mem_append.1 hr with hr | hr
              · exact hs r hr
              · rw [List.mem_singleton.1 hr]; exact hpc.1
            have := xrunW_ticks W ht k (n - 2) Q'
              { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] }
              (h ++ [Ev.commit ht' w (W root ht' w).val]) hk hpc.2 hs'
            simp only [gapMax_eq] at this ⊢
            omega
  | .query i ps k, n, Q', s, h, c, Q, hc, hpc, hs => by
    rw [paced_query] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    simp only [Steps.xrunW, bind_steps, tick_steps]
    rcases hr : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_steps]; omega
    · simp only [step_steps]; omega
    · simp only [step_steps]; omega
    · simp only [bind_steps, openS, priced_steps, priced_val]
      rcases hop : openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp only [step_steps]; omega
      · simp only [step_steps]; omega
      · simp only [bind_steps, append_steps, append_val, tick_steps]
        have := xrunW_ticks W ht (k rows) (n - openCost ht ps.length) Q' { s with openings := rest }
          (h ++ [Ev.query rows]) (hk rows) (hpc.2 rows (rows_shaped H hs hr hpc.1 hop)) hs
        simp only [List.length_cons, gapMax_eq] at this ⊢
        omega

/-- **The counted run of a paced program**: the run of its events, the steps it spends between
them, at most its credit and `gapMax` per event. -/
theorem run_ticks (ht : ℕ) {α : Type} :
    ∀ (p : CProgram α) (n : ℕ) (Q' : α → Prop) (s : VerifierProgramState)
      {c : ℕ} {Q : α → ℕ → Prop}, p.erase.Costs ht n Q' → Paced p c Q → RootsNarrow s →
      (Steps.run H hp p s).steps ≤
        (Steps.run H hp (CProgram.ofVP p.erase) s).steps + c + gapMax * (n + s.openings.length)
  | .tick m k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_tick] at hpc
    have := run_ticks ht k n Q' s hc hpc.2 hs
    simp only [Steps.run, CProgram.erase_tick, bind_steps, tick_steps] at this ⊢
    omega
  | .ret _, n, Q', s, c, Q, hc, hpc, hs => by
    simp only [Steps.run, CProgram.erase, CProgram.ofVP]; omega
  | .fail, n, Q', s, c, Q, hc, hpc, hs => by
    simp only [Steps.run, CProgram.erase, CProgram.ofVP]; omega
  | .read k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_read] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.run, hst, step_steps]; omega
    · simp only [Steps.run, hst, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_steps]; omega
      · simp only [bind_steps, tick_steps]
        have := run_ticks ht (k x) (n - 1) Q' { s with sponge := sp, stream := xs } (hk x)
          (hpc x) hs
        simp only [gapMax_eq] at this ⊢
        omega
  | .sample k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_sample] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    simp only [Steps.run, bind_steps, squeezeS, priced_steps, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_steps]; omega
    · simp only [bind_steps, tick_steps]
      have := run_ticks ht (k r.1) (n - 4) Q' { s with sponge := r.2 } (hk r.1) (hpc r.1) hs
      simp only [gapMax_eq] at this ⊢
      omega
  | .grind b k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_grind] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.run, hst, step_steps]; omega
    · simp only [Steps.run, hst, bind_steps, absorbS, squeezeS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_steps]; omega
      · simp only [bind_steps, priced_steps, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_steps]; omega
        · simp only [bind_steps, tick_steps]
          by_cases hpow : powOk b r.1 = true
          · simp only [hpow, ite_true, bind_steps, tick_steps]
            have := run_ticks ht k (n - 5) Q' { s with sponge := r.2, stream := xs } hk hpc hs
            simp only [gapMax_eq] at this ⊢
            omega
          · simp only [hpow, Bool.false_eq_true, ite_false]; omega
  | .commit ht' w k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_commit] at hpc
    obtain ⟨-, h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    rcases hst : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [Steps.run, hst, step_steps]; omega
    · simp only [Steps.run, hst, step_steps]; omega
    · simp only [Steps.run, hst, bind_steps, absorbS, priced_steps, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_steps]; omega
      · simp only [bind_steps, priced_steps, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_steps]; omega
        · simp only [bind_steps, tick_steps]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_steps]; omega
          · simp only [bind_steps, append_steps, append_val, tick_steps]
            have hs' : RootsNarrow
                { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] } := by
              intro r hr
              rcases List.mem_append.1 hr with hr | hr
              · exact hs r hr
              · rw [List.mem_singleton.1 hr]; exact hpc.1
            have := run_ticks ht k (n - 2) Q'
              { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht', w)] } hk
              hpc.2 hs'
            simp only [gapMax_eq] at this ⊢
            omega
  | .query i ps k, n, Q', s, c, Q, hc, hpc, hs => by
    rw [paced_query] at hpc
    obtain ⟨h1, hk⟩ := hc
    simp only [CProgram.erase, CProgram.ofVP]
    simp only [Steps.run, bind_steps, tick_steps]
    rcases hr : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_steps]; omega
    · simp only [step_steps]; omega
    · simp only [step_steps]; omega
    · simp only [bind_steps, openS, priced_steps, priced_val]
      rcases hop : openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp only [step_steps]; omega
      · simp only [step_steps]; omega
      · simp only [bind_steps, tick_steps]
        have := run_ticks ht (k rows) (n - openCost ht ps.length) Q' { s with openings := rest }
          (hk rows) (hpc.2 rows (rows_shaped H hs hr hpc.1 hop)) hs
        simp only [List.length_cons, gapMax_eq] at this ⊢
        omega

theorem xrunW_val_ofVP (W : Digest → ℕ → ℕ → Counted Word) {α : Type} (p : CProgram α)
    (s : VerifierProgramState) (h : List Ev) :
    (Steps.xrunW H hp W p s h).val = (Steps.xrunW H hp W (CProgram.ofVP p.erase) s h).val := by
  rw [xrunW_val, xrunW_val, CProgram.erase_ofVP]

theorem run_val_ofVP {α : Type} (p : CProgram α) (s : VerifierProgramState) :
    (Steps.run H hp p s).val = (Steps.run H hp (CProgram.ofVP p.erase) s).val := by
  rw [run_val, run_val, CProgram.erase_ofVP]

end Ticks

/-- **The openings of a history are shaped**: at most `256` rows of at most `256` words. -/
def HistShaped (l : List Ev) : Prop := ∀ rows, Ev.query rows ∈ l → RowsShaped rows

theorem HistShaped.tail {e : Ev} {l : List Ev} (h : HistShaped (e :: l)) : HistShaped l :=
  fun rows hr ↦ h rows (List.mem_cons_of_mem _ hr)

theorem HistShaped.prefix {l₁ l₂ : List Ev} (h : HistShaped (l₁ ++ l₂)) : HistShaped l₁ :=
  fun rows hr ↦ h rows (List.mem_append_left _ hr)

theorem HistShaped.suffix {l₁ l₂ : List Ev} (h : HistShaped (l₁ ++ l₂)) : HistShaped l₂ :=
  fun rows hr ↦ h rows (List.mem_append_right _ hr)

theorem HistShaped.snoc {l : List Ev} {e : Ev} (hl : HistShaped l)
    (he : ∀ rows, e = Ev.query rows → RowsShaped rows) : HistShaped (l ++ [e]) := by
  intro rows hr
  rcases List.mem_append.1 hr with hr | hr
  · exact hl rows hr
  · exact he rows (List.mem_singleton.1 hr).symm

/-- **The history of a paced program's run is shaped.** -/
theorem xrunW_shaped (H : Bytes → Option Digest) (hp : ℕ → ℕ) (W : Digest → ℕ → ℕ → Counted Word)
    {α : Type} (p : CProgram α) : ∀ (s : VerifierProgramState) (h : List Ev) {c : ℕ}
      {Q : α → ℕ → Prop} {a : α} {s' : VerifierProgramState} {hist : List Ev}, Paced p c Q →
      RootsNarrow s → HistShaped h → (Steps.xrunW H hp W p s h).val = some (a, s', hist) →
        HistShaped hist := by
  induction p with
  | tick n k ih =>
    intro s h c Q a s' hist hpc hs hh hr
    rw [paced_tick] at hpc
    simp only [Steps.xrunW, bind_val, tick] at hr
    exact ih s h hpc.2 hs hh hr
  | ret a =>
    intro s h c Q a' s' hist _ _ hh hr
    simp only [Steps.xrunW, step_val, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    exact hh
  | fail => intro s h c Q a' s' hist _ _ _ hr; simp [Steps.xrunW] at hr
  | read k ih =>
    intro s h c Q a' s' hist hpc hs hh
    rw [paced_read] at hpc
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, hst]
    · simp only [Steps.xrunW, hst, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp
      · intro hr
        simp only [bind_val, append_val, tick] at hr
        exact ih x _ (hpc x) (s := { s with sponge := sp, stream := xs }) hs
          (hh.snoc (e := Ev.read x) fun _ e ↦ by cases e) hr
  | sample k ih =>
    intro s h c Q a' s' hist hpc hs hh
    rw [paced_sample] at hpc
    simp only [Steps.xrunW, bind_val, squeezeS, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp
    · intro hr
      simp only [bind_val, append_val, tick] at hr
      exact ih r.1 _ (hpc r.1) (s := { s with sponge := r.2 }) hs
        (hh.snoc (e := Ev.sample r.1) fun _ e ↦ by cases e) hr
  | grind b k ih =>
    intro s h c Q a' s' hist hpc hs hh
    rw [paced_grind] at hpc
    rcases hst : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, hst]
    · simp only [Steps.xrunW, hst, bind_val, absorbS, squeezeS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp
      · simp only [bind_val, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp
        · simp only [bind_val, tick]
          split
          · intro hr
            simp only [bind_val, append_val] at hr
            exact ih _ hpc (s := { s with sponge := r.2, stream := xs }) hs
              (hh.snoc (e := Ev.grind b) fun _ e ↦ by cases e) hr
          · simp
  | commit ht w k ih =>
    intro s h c Q a' s' hist hpc hs hh
    rw [paced_commit] at hpc
    rcases hst : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [Steps.xrunW, hst]
    · simp [Steps.xrunW, hst]
    · simp only [Steps.xrunW, hst, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp
      · simp only [bind_val, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp
        · simp only [bind_val, tick]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp
          · intro hr
            simp only [bind_val, append_val] at hr
            refine ih _ _ hpc.2 ?_
              (hh.snoc (e := Ev.commit ht w (W root ht w).val) fun _ e ↦ by cases e) hr
            intro r hr'
            rcases List.mem_append.1 hr' with hr' | hr'
            · exact hs r hr'
            · rw [List.mem_singleton.1 hr']; exact hpc.1
  | query i ps k ih =>
    intro s h c Q a' s' hist hpc hs hh
    rw [paced_query] at hpc
    simp only [Steps.xrunW, bind_val, tick]
    rcases hro : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp
    · simp
    · simp
    · simp only [bind_val, openS, priced_val]
      rcases hop : openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp
      · simp
      · intro hr
        simp only [bind_val, append_val] at hr
        have hrows := rows_shaped H hs hro hpc.1 hop
        exact ih rows _ (hpc.2 rows hrows) (s := { s with openings := rest }) hs
          (hh.snoc (e := Ev.query rows) fun _ e ↦ by cases e; exact hrows) hr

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

/-
  Recursion.Count.Check

  The counted escape checker computes the escape checker.
-/

module

public import RecursionStatement.Count.Check
public import Recursion.Count
public import Recursion.Count.Verifier.Whir

/-!
# The counted escape checker's value

Each counted function of `RecursionStatement/Count/Check.lean` has the value of the function it
counts: the runs by induction on the program (`xrunW_val`, `run_val`, `after_val`), the seeding
(`seedRun_val`), the verifier (`verify_val`), the checks, and **`escapeCheck_val`**: the counted
escape checker, for a counted doom `d`, is the escape checker at the doom `fun h ↦ (d h).val`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open Recursion.Counted

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

section Run

variable (H : Bytes → Option Digest) (hp : ℕ → ℕ)

theorem xrunW_val (W : Digest → ℕ → ℕ → Counted Word) {α : Type} (p : CProgram α) :
    ∀ (s : VerifierProgramState) (h : List Ev), (Steps.xrunW H hp W p s h).val =
      Recursion.xrunW H keccakPermAnswers (fun r ht w ↦ (W r ht w).val) p.erase s h := by
  induction p with
  | tick n k ih => intro s h; simp only [Steps.xrunW, bind_val, tick, CProgram.erase_tick, ih]
  | ret a => intro s h; rfl
  | fail => intro s h; rfl
  | read k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, step_val]
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, append_val, Option.bind_some, ih, tick]
  | sample k ih =>
    intro s h
    simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, bind_val, squeezeS, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_val, Option.bind_none]
    · simp only [bind_val, append_val, Option.bind_some, ih, tick]
  | grind b k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, step_val]
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, bind_val, absorbS, squeezeS,
        priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, priced_val, Option.bind_some]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_val, Option.bind_none]
        · simp only [bind_val, Option.bind_some, tick]
          split
          · simp only [bind_val, append_val, ih]
          · simp only [step_val]
  | commit ht w k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, step_val]
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, step_val]
    · simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, priced_val, Option.bind_some]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_val, Option.bind_none]
        · simp only [bind_val, Option.bind_some, tick]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_val]
          · simp only [bind_val, append_val, ih]
  | query i ps k ih =>
    intro s h
    simp only [Steps.xrunW, Recursion.xrunW, CProgram.erase, bind_val, tick]
    rcases hr : s.roots[i]? with _ | ⟨root, ht, w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_val]
    · simp only [step_val]
    · simp only [step_val]
    · simp only [bind_val, openS, priced_val]
      rcases openPhaseWithHash (m := Option) H root ht w ps phase with _ | _ | rows
      · simp only [step_val]
      · simp only [step_val]
      · simp only [bind_val, append_val, ih]

theorem run_val {α : Type} (p : CProgram α) :
    ∀ s : VerifierProgramState, (Steps.run H hp p s).val =
      runWithHash (m := Option) H keccakPermAnswers p.erase s := by
  induction p with
  | tick n k ih => intro s; simp only [Steps.run, bind_val, tick, CProgram.erase_tick, ih]
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih =>
    intro s
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, step_val, Option.pure_def]
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, bind_val, absorbS, priced_val,
        Option.bind_eq_bind]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, tick, Option.bind_some, ih]
  | sample k ih =>
    intro s
    simp only [Steps.run, runWithHash, CProgram.erase, bind_val, squeezeS, priced_val,
        Option.bind_eq_bind]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp only [step_val, Option.bind_none]
    · simp only [bind_val, tick, Option.bind_some, ih]
  | grind b k ih =>
    intro s
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, step_val, Option.pure_def]
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, bind_val, absorbS, squeezeS,
        priced_val,
        Option.bind_eq_bind]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, priced_val, Option.bind_some]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp only [step_val, Option.bind_none]
        · simp only [bind_val, tick, Option.bind_some]
          split
          · simp only [bind_val, ih]
          · simp only [step_val, Option.pure_def]
  | commit ht w k ih =>
    intro s
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, step_val, Option.pure_def]
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, step_val, Option.pure_def]
    · simp only [Steps.run, runWithHash, CProgram.erase, hs, bind_val, absorbS, priced_val,
        Option.bind_eq_bind]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp only [step_val, Option.bind_none]
      · simp only [bind_val, priced_val, Option.bind_some]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp only [step_val, Option.bind_none]
        · simp only [bind_val, tick, Option.bind_some]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp only [step_val, Option.pure_def]
          · simp only [bind_val, append_val, ih]
  | query i ps k ih =>
    intro s
    simp only [Steps.run, runWithHash, CProgram.erase, bind_val, tick]
    rcases hr : s.roots[i]? with _ | ⟨root, ht, w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only [step_val, Option.pure_def]
    · simp only [step_val, Option.pure_def]
    · simp only [step_val, Option.pure_def]
    · simp only [bind_val, openS, priced_val, Option.bind_eq_bind]
      rcases openPhaseWithHash (m := Option) H root ht w ps phase with _ | _ | rows
      · simp only [step_val, Option.bind_none]
      · simp only [step_val, Option.bind_some, Option.pure_def]
      · simp only [bind_val, Option.bind_some, ih]

theorem hsRun_val : ∀ (fs : List (List Digest → Bytes)) (ds : List Digest),
    (Steps.hsRun H hp fs ds).val = Seed.hsRun (m := Option) H fs ds
  | [], ds => rfl
  | f :: fs, ds => by
    simp only [Steps.hsRun, Seed.hsRun, bind_val, priced_val, tick, Option.bind_eq_bind]
    rcases H (f ds) with _ | d
    · simp only [step_val, Option.bind_none]
    · simp only [bind_val, append_val, hsRun_val fs, Option.bind_some]

theorem seedRun_val (σ : Seed) : (Steps.seedRun H hp σ).val = σ.run H keccakPermAnswers := by
  simp only [Steps.seedRun, Seed.run, bind_val, hsRun_val, Option.bind_eq_bind]
  rcases Seed.hsRun (m := Option) H σ.hs [] with _ | ds
  · simp only [step_val, Option.bind_none]
  · simp only [priced_val, Option.bind_some]

theorem verify_val (σ : Seed) (P : CProgram Bool) (π : Proof) :
    (Steps.verify H hp σ P π).val = Rom.verify H keccakPermAnswers σ P.erase π := by
  simp only [Steps.verify, Rom.verify, bind_val, seedRun_val, Option.bind_eq_bind]
  rcases σ.run H keccakPermAnswers with _ | seed
  · simp only [step_val, Option.bind_none]
  · simp only [bind_val, run_val, runProofWithHash, Option.bind_some, Option.bind_eq_bind]
    rcases runWithHash (m := Option) H keccakPermAnswers P.erase
      ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ with _ | _ | ⟨_ | _, s⟩
    · simp only [step_val, Option.bind_none]
    · simp only [step_val, Option.bind_some, Option.pure_def]
    · simp only [step_val, Option.bind_some, Option.pure_def]
    · simp only [step_val, Option.bind_some, Option.pure_def]

end Run

theorem after_val {α : Type} : ∀ (p : CProgram α) (l : List Ev),
    (after p l).val = p.erase.after l
  | .tick n k, l => by simp only [after, bind_val, CProgram.erase_tick]; exact after_val k l
  | .ret _, [] => rfl
  | .fail, [] => rfl
  | .read _, [] => rfl
  | .sample _, [] => rfl
  | .grind _ _, [] => rfl
  | .commit _ _ _, [] => rfl
  | .query _ _ _, [] => rfl
  | .ret _, e :: _ => by cases e <;> simp only [after, CProgram.erase, VerifierProgram.after,
      step_val]
  | .fail, e :: _ => by cases e <;> simp only [after, CProgram.erase, VerifierProgram.after,
      step_val]
  | .read k, e :: es => by
    cases e <;> simp only [after, CProgram.erase, VerifierProgram.after, bind_val, step_val,
      after_val]
  | .sample k, e :: es => by
    cases e <;> simp only [after, CProgram.erase, VerifierProgram.after, bind_val, step_val,
      after_val]
  | .grind b k, e :: es => by
    cases e <;> simp only [after, CProgram.erase, VerifierProgram.after, bind_val, step_val]
    split <;> simp only [after_val, step_val]
  | .commit h w k, e :: es => by
    cases e <;> simp only [after, CProgram.erase, VerifierProgram.after, bind_val, step_val]
    split <;> simp only [after_val, step_val]
  | .query i ps k, e :: es => by
    cases e <;> simp only [after, CProgram.erase, VerifierProgram.after, bind_val, step_val,
      after_val]

variable (prog : LeanIsaProgram) (input : PublicInput)

theorem historyC_val (L : List Bytes) (π : Proof) :
    (Steps.historyC prog input L π).val =
      Recursion.historyC prog input keccakAnswers keccakPermAnswers L π := by
  simp only [Steps.historyC, Recursion.historyC, bind_val, seedRun_val, tick]
  rcases (seedOf prog input).run (listedTable prog keccakAnswers L) keccakPermAnswers with _ | seed
  · simp only [step_val]
  · have hw : (fun r ht w ↦ (word prog L r ht w).val) =
        listedWordC (listedTable prog keccakAnswers L) (ivInput prog :: L) := rfl
    simp only [bind_val]
    rw [xrunW_val, hw, CV.erase_leanVmVerifierProgramC]
    split <;> (rename_i heq; simp only [step_val, heq])

theorem listedRoots_val (L : List Bytes) (π : Proof) :
    (Steps.listedRoots prog input L π).val =
      Recursion.listedRoots prog input keccakAnswers keccakPermAnswers L π := by
  simp only [Steps.listedRoots, Recursion.listedRoots, bind_val, seedRun_val, tick]
  rcases (seedOf prog input).run (listedTable prog keccakAnswers L) keccakPermAnswers with _ | seed
  · simp only [step_val]
  · simp only [bind_val, run_val, CV.erase_leanVmVerifierProgramC]
    rcases runWithHash (m := Option) (listedTable prog keccakAnswers L) keccakPermAnswers
      (programOf prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ with _ | _ | ⟨_, s⟩ <;>
      simp only [step_val]

theorem accepts_val (π : Proof) : (accepts prog input π).val =
    decide (Rom.verify keccakAnswers keccakPermAnswers (seedOf prog input) (programOf prog input) π =
      some true) := by
  simp only [accepts, bind_val, step_val, verify_val, CV.erase_leanVmVerifierProgramC]

theorem boundaryB_val (h : List Ev) : (Steps.boundaryB h).val = Recursion.boundaryB h := by
  unfold Steps.boundaryB Recursion.boundaryB
  split
  · rfl
  · simp only [bind_val, getLast?_val, step_val]
    rcases h.getLast? with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem noBoundaryAt_val (h h_e : List Ev) (n : ℕ) :
    (noBoundaryAt h h_e n).val = (!(decide (h.length < n)) || !Recursion.boundaryB (h_e.take n)) := by
  unfold noBoundaryAt
  by_cases hn : h.length < n <;> simp [hn, boundaryB_val]

theorem groupEndB_val (P : CProgram Bool) (h h_e : List Ev) :
    (Steps.groupEndB P h h_e).val = Recursion.groupEndB P.erase h h_e := by
  unfold Steps.groupEndB Recursion.groupEndB
  simp only [bind_val, range_val, all_val, noBoundaryAt_val]
  cases (List.range (h_e.length + 1)).all
      (fun n ↦ !(decide (h.length < n)) || !Recursion.boundaryB (h_e.take n))
  · rfl
  · simp only [↓reduceIte, bind_val, step_val, after_val, Bool.true_and]
    rcases P.erase.after h_e with _ | p <;> rfl

theorem completeB_val (keys : List Bytes) (pairs : List (Bytes × Digest))
    (r : Digest × ℕ × ℕ) : (Steps.completeB keys pairs r).val = Recursion.completeB pairs r := by
  simp only [Steps.completeB, Recursion.completeB, bind_val, range_val, all_val, descendS,
    priced_val]

theorem opensB_val (h h_e : List Ev) : (Steps.opensB h h_e).val = Recursion.opensB h h_e := by
  simp only [Steps.opensB, Recursion.opensB, bind_val, drop_val, any_val, isQueryS, step_val]
  congr 1

theorem collisionB_val (L : List Bytes) :
    (Steps.collisionB prog L).val = Recursion.collisionB prog keccakAnswers L := by
  simp only [Steps.collisionB, Recursion.collisionB, bind_val, any_val, collidesWithS]
  congr 1; funext x; congr 1; funext y
  simp only [sameDigestS, bind_val, priced_val]
  by_cases hxy : x ≠ y <;> simp [hxy]

theorem groupEndAt_val (P : CProgram Bool) (hist : List Ev) (n : ℕ) :
    (Steps.groupEndAt P hist n).val = Recursion.groupEndAt P.erase hist n := by
  simp only [Steps.groupEndAt, Recursion.groupEndAt, bind_val, range_val, filter_val, step_val,
    find?_val, groupEndTest, take_val, groupEndB_val]

theorem pairs_val (L : List Bytes) : (pairs prog L).val =
    Extraction.answerPairs (listedTable prog keccakAnswers L) (ivInput prog :: L) := rfl

/-- **The counted escape checker is the escape checker** at the counted doom's values. -/
theorem escapeCheck_val (d : List Ev → Counted Bool) (L : List Bytes) (π : Proof) :
    (Steps.escapeCheck prog input d L π).val =
      Recursion.escapeCheck prog input (fun h ↦ (d h).val) keccakAnswers keccakPermAnswers L π := by
  unfold Steps.escapeCheck Recursion.escapeCheck
  simp only [bind_val, historyC_val, collisionB_val, accepts_val, ite_val, step_val, tick,
    range_val, any_val]
  simp only [escapeAt]
  generalize Recursion.historyC prog input keccakAnswers keccakPermAnswers L π = hist
  cases Recursion.collisionB prog keccakAnswers L <;>
    cases decide (Rom.verify keccakAnswers keccakPermAnswers (seedOf prog input)
      (programOf prog input) π = some true) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and]
  congr 1
  funext n
  simp only [bind_val, ite_val, step_val, take_val, boundaryB_val, groupEndAt_val,
    CV.erase_leanVmVerifierProgramC]
  cases Recursion.boundaryB (hist.take n) <;> cases (d (hist.take n)).val <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and]
  cases Recursion.groupEndAt (programOf prog input) hist n with
  | none => rfl
  | some e =>
    simp only [bind_val, take_val, ite_val, step_val, opensB_val]
    cases (d (hist.take e)).val <;> cases Recursion.opensB (hist.take n) (hist.take e) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        Bool.false_and, Bool.true_or, Bool.false_or, listedRoots_val, commitCount,
        priced_val, all_val, completeB_val, pairs_val]

end
end Recursion.Steps

/-
  Recursion.NodeExtractor.Run

  The verifier program's run without its history, and what the run with its history records.
-/

module

public import RecursionStatement.Extractor
public import LeanVM.Protocol.Whir.Sound.Generic

/-!
# The run without its history

`vrun H F p s` is the extractor's run `xrunWith H F word p s h` (`RecursionStatement/Extractor.lean`)
without the history: the value and the state, `none` on rejection or a missing answer.

* **`xrunWith_map`**: the run with any words and any history, its history dropped, is `vrun`;
* **`vrun_bind`**: a sequence runs as its first program, then the continuation on its value;
* **`xrunWith_records`**: the history of a run extends the history it starts from by events `l`
  along which the program returns its value (`after l = some (ret a)`), and whose commitments are
  the roots the run adds, each with its word;
* **`xrunWith_bind`**: the run of a sequence with its history.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open VerifierProgram

@[expose] public section

/-- A bind whose continuation returns is a map. -/
@[simp] theorem bind_some_eq_map' {α β : Type} (x : Option α) (f : α → β) :
    (x.bind fun a ↦ some (f a)) = x.map f := by
  cases x <;> rfl

section Run

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-- **The run without its history**, under the answers `H` and `F`: the value and the state, `none`
on rejection or on a missing answer. -/
def vrun {α : Type} : VerifierProgram α → VerifierProgramState →
    Option (α × VerifierProgramState)
  | .ret a, s => some (a, s)
  | .fail, _ => none
  | .read k, s => match s.stream with
    | [] => none
    | x :: xs => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      vrun (k x) { s with sponge := sp, stream := xs }
  | .sample k, s => (squeeze (m := Option) F s.sponge).bind fun r ↦
      vrun (k r.1) { s with sponge := r.2 }
  | .grind bits k, s => match s.stream with
    | [] => none
    | n :: xs => (absorb (m := Option) F s.sponge n dsPowNonce).bind fun sp ↦
      (squeeze (m := Option) F sp).bind fun r ↦
      if powOk bits r.1 then vrun k { s with sponge := r.2, stream := xs } else none
  | .commit height width k, s => match s.stream with
    | x0 :: x1 :: xs => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
      (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
      match digestFromHalves (x0, x1) with
      | some root =>
        vrun k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, height, width)] }
      | none => none
    | _ => none
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest =>
      match openPhaseWithHash H root height width ps phase with
      | some (some rows) => vrun (k rows) { s with openings := rest }
      | _ => none
    | _, _ => none

variable (word : Digest → ℕ → ℕ → Word)

/-- **The run with its history, the history dropped, is `vrun`.** -/
theorem xrunWith_map {α : Type} : ∀ (p : VerifierProgram α) (s : VerifierProgramState)
    (h : List Ev), (xrunWith H F word p s h).map (fun r ↦ (r.1, r.2.1)) = vrun H F p s
  | .ret _, _, _ => rfl
  | .fail, _, _ => rfl
  | .read k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [xrunWith, vrun]
      cases absorb (m := Option) F sponge x dsObserve with
      | none => rfl
      | some sp => exact xrunWith_map _ _ _
  | .sample k, s, h => by
    simp only [xrunWith, vrun]
    cases squeeze (m := Option) F s.sponge with
    | none => rfl
    | some r => exact xrunWith_map _ _ _
  | .grind bits k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [xrunWith, vrun]
      cases absorb (m := Option) F sponge x dsPowNonce with
      | none => rfl
      | some sp =>
        simp only [Option.bind_some]
        cases squeeze (m := Option) F sp with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          split
          · exact xrunWith_map _ _ _
          · rfl
  | .commit height width k, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · simp only [xrunWith, vrun]
      cases absorb (m := Option) F sponge x0 dsObserve with
      | none => rfl
      | some sp0 =>
        simp only [Option.bind_some]
        cases absorb (m := Option) F sp0 x1 dsObserve with
        | none => rfl
        | some sp1 =>
          simp only [Option.bind_some]
          rcases digestFromHalves (x0, x1) with _ | root
          · rfl
          · exact xrunWith_map _ _ _
  | .query i ps k, ⟨sponge, stream, openings, roots⟩, h => by
    simp only [xrunWith, vrun]
    rcases h1 : roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases openings with _ | ⟨phase, rest⟩
    all_goals try rfl
    dsimp only
    rcases h2 : openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows
    all_goals try rfl
    dsimp only
    exact xrunWith_map _ _ _

/-- **A sequence runs as its first program, then the continuation.** -/
theorem vrun_bind {α β : Type} : ∀ (p : VerifierProgram α) (f : α → VerifierProgram β)
    (s : VerifierProgramState), vrun H F (p.bind f) s = (vrun H F p s).bind fun r ↦ vrun H F (f r.1) r.2
  | .ret _, _, _ => rfl
  | .fail, _, _ => rfl
  | .read k, f, ⟨sponge, stream, openings, roots⟩ => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [VerifierProgram.bind, vrun]
      cases absorb (m := Option) F sponge x dsObserve with
      | none => rfl
      | some sp => exact vrun_bind _ _ _
  | .sample k, f, s => by
    simp only [VerifierProgram.bind, vrun]
    cases squeeze (m := Option) F s.sponge with
    | none => rfl
    | some r => exact vrun_bind _ _ _
  | .grind bits k, f, ⟨sponge, stream, openings, roots⟩ => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [VerifierProgram.bind, vrun]
      cases absorb (m := Option) F sponge x dsPowNonce with
      | none => rfl
      | some sp =>
        simp only [Option.bind_some]
        cases squeeze (m := Option) F sp with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          split
          · exact vrun_bind _ _ _
          · rfl
  | .commit height width k, f, ⟨sponge, stream, openings, roots⟩ => by
    rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · simp only [VerifierProgram.bind, vrun]
      cases absorb (m := Option) F sponge x0 dsObserve with
      | none => rfl
      | some sp0 =>
        simp only [Option.bind_some]
        cases absorb (m := Option) F sp0 x1 dsObserve with
        | none => rfl
        | some sp1 =>
          simp only [Option.bind_some]
          rcases digestFromHalves (x0, x1) with _ | root
          · rfl
          · exact vrun_bind _ _ _
  | .query i ps k, f, ⟨sponge, stream, openings, roots⟩ => by
    simp only [VerifierProgram.bind, vrun]
    rcases h1 : roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases openings with _ | ⟨phase, rest⟩
    all_goals try rfl
    dsimp only
    rcases h2 : openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows
    all_goals try rfl
    dsimp only
    exact vrun_bind _ _ _

/-- `vrun` of `do`-notation's bind. -/
theorem vrun_bind' {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (s : VerifierProgramState) :
    vrun H F (p >>= f) s = (vrun H F p s).bind fun r ↦ vrun H F (f r.1) r.2 :=
  vrun_bind H F p f s

/-- **The run of a sequence with its history**: the first program's, then the continuation's from
its state and history. -/
theorem xrunWith_bind {α β : Type} : ∀ (p : VerifierProgram α) (f : α → VerifierProgram β)
    (s : VerifierProgramState) (h : List Ev),
    xrunWith H F word (p.bind f) s h =
      (xrunWith H F word p s h).bind fun r ↦ xrunWith H F word (f r.1) r.2.1 r.2.2
  | .ret _, _, _, _ => rfl
  | .fail, _, _, _ => rfl
  | .read k, f, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [VerifierProgram.bind, xrunWith]
      cases absorb (m := Option) F sponge x dsObserve with
      | none => rfl
      | some sp => exact xrunWith_bind _ _ _ _
  | .sample k, f, s, h => by
    simp only [VerifierProgram.bind, xrunWith]
    cases squeeze (m := Option) F s.sponge with
    | none => rfl
    | some r => exact xrunWith_bind _ _ _ _
  | .grind bits k, f, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x, xs⟩
    · rfl
    · simp only [VerifierProgram.bind, xrunWith]
      cases absorb (m := Option) F sponge x dsPowNonce with
      | none => rfl
      | some sp =>
        simp only [Option.bind_some]
        cases squeeze (m := Option) F sp with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          split
          · exact xrunWith_bind _ _ _ _
          · rfl
  | .commit height width k, f, ⟨sponge, stream, openings, roots⟩, h => by
    rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rfl
    · rfl
    · simp only [VerifierProgram.bind, xrunWith]
      cases absorb (m := Option) F sponge x0 dsObserve with
      | none => rfl
      | some sp0 =>
        simp only [Option.bind_some]
        cases absorb (m := Option) F sp0 x1 dsObserve with
        | none => rfl
        | some sp1 =>
          simp only [Option.bind_some]
          rcases digestFromHalves (x0, x1) with _ | root
          · rfl
          · exact xrunWith_bind _ _ _ _
  | .query i ps k, f, ⟨sponge, stream, openings, roots⟩, h => by
    simp only [VerifierProgram.bind, xrunWith]
    rcases h1 : roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases openings with _ | ⟨phase, rest⟩
    all_goals try rfl
    dsimp only
    rcases h2 : openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows
    all_goals try rfl
    dsimp only
    exact xrunWith_bind _ _ _ _

/-- **What a run records**: the run's history extends the history it starts from by events `l`
along which the program returns the run's value, whose commitments are the roots the run adds, each
with its word. -/
theorem xrunWith_records {α : Type} : ∀ (p : VerifierProgram α) (s : VerifierProgramState)
    (h : List Ev) {a : α} {s' : VerifierProgramState} {h' : List Ev},
    xrunWith H F word p s h = some (a, s', h') →
    ∃ l rs, h' = h ++ l ∧ p.after l = some (.ret a) ∧ s'.roots = s.roots ++ rs ∧
      commits l = rs.map fun r ↦ (r.2.1, r.2.2, word r.1 r.2.1 r.2.2)
  | .ret _, s, h, a, s', h', hr => by
    simp only [xrunWith, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨[], [], by simp, rfl, by simp, rfl⟩
  | .fail, _, _, _, _, _, hr => by simp [xrunWith] at hr
  | .read k, ⟨sponge, stream, openings, roots⟩, h, a, s', h', hr => by
    rcases stream with _ | ⟨x, xs⟩
    · simp [xrunWith] at hr
    · simp only [xrunWith] at hr
      obtain ⟨sp, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨l, rs, rfl, hl, hroots, hc⟩ := xrunWith_records _ _ _ hr
      exact ⟨Ev.read x :: l, rs, by simp, hl, hroots, by simpa [commits] using hc⟩
  | .sample k, s, h, a, s', h', hr => by
    simp only [xrunWith] at hr
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨l, rs, rfl, hl, hroots, hc⟩ := xrunWith_records _ _ _ hr
    exact ⟨Ev.sample r.1 :: l, rs, by simp, hl, hroots, by simpa [commits] using hc⟩
  | .grind bits k, ⟨sponge, stream, openings, roots⟩, h, a, s', h', hr => by
    rcases stream with _ | ⟨x, xs⟩
    · simp [xrunWith] at hr
    · simp only [xrunWith] at hr
      obtain ⟨sp, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      split at hr
      · obtain ⟨l, rs, rfl, hl, hroots, hc⟩ := xrunWith_records _ _ _ hr
        exact ⟨Ev.grind bits :: l, rs, by simp, by simpa [after] using hl, hroots,
          by simpa [commits] using hc⟩
      · simp at hr
  | .commit height width k, ⟨sponge, stream, openings, roots⟩, h, a, s', h', hr => by
    rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [xrunWith] at hr
    · simp [xrunWith] at hr
    · simp only [xrunWith] at hr
      obtain ⟨sp0, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨sp1, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      rcases hd : digestFromHalves (x0, x1) with _ | root
      · simp [hd] at hr
      · simp only [hd] at hr
        obtain ⟨l, rs, rfl, hl, hroots, hc⟩ := xrunWith_records _ _ _ hr
        refine ⟨Ev.commit height width (word root height width) :: l, (root, height, width) :: rs,
          by simp, by simpa [after] using hl, by simpa using hroots, ?_⟩
        simp only [commits, hc, List.map_cons]
  | .query i ps k, ⟨sponge, stream, openings, roots⟩, h, a, s', h', hr => by
    simp only [xrunWith] at hr
    rcases h1 : roots[i]? with _ | ⟨root, height, width⟩ <;>
      rcases openings with _ | ⟨phase, rest⟩ <;> simp only [h1, reduceCtorEq] at hr
    rcases h2 : openPhaseWithHash (m := Option) H root height width ps phase with _ | _ | rows <;>
      simp only [h2, reduceCtorEq] at hr
    obtain ⟨l, rs, rfl, hl, hroots, hc⟩ := xrunWith_records _ _ _ hr
    exact ⟨Ev.query rows :: l, rs, by simp, hl, hroots, by simpa [commits] using hc⟩

/-- **A run's events split where the program returns**: whatever follows them, the program returns
the run's value after them. -/
theorem retSplit_of_xrunWith {α : Type} {p : VerifierProgram α} {s : VerifierProgramState}
    {h : List Ev} {a : α} {s' : VerifierProgramState} {l : List Ev}
    (hr : xrunWith H F word p s h = some (a, s', h ++ l)) (rest : List Ev) :
    p.retSplit (l ++ rest) = some (a, l, rest) := by
  obtain ⟨l', rs, he, hl, -, -⟩ := xrunWith_records H F word p s h hr
  rw [List.append_cancel_left he]
  exact retSplit_of_after p l' rest hl

end Run

end
end Recursion.NodeExtractor

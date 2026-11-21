/-
  Recursion.NodeExtractor.Replay

  The replay of the verifier with a second public digest at a node, state-passing, and what the
  extractor reads of it.
-/

module

public import Recursion.NodeExtractor.WhirOpening
public import Recursion.NodeExtractor.Front
public import Recursion.SecondDigest.Facts

/-!
# The replay, state-passing

At a node under the seed `seed`, for the statement digest `d`, the extractor replays the verifier
with a second public digest at the public input `(d, seed)` (`replayHistory`,
`RecursionStatement/Extractor.lean`). Under answers that give the seed at the program's IV input,
the transcript starts at Keccak-f of `seedInput₂ seed d seed` (`seedState`); `replayS` runs the
front (`frontS`) and the WHIR opening (`whirS`) from there and checks that the proof is consumed.

* `whir_of_xrunWith`: along a run of the WHIR opening, the ladder, the first round polynomial and the
  levels are found where `openingRun` looks for them, with the fold challenges and the residual
  `whirS` returns.
* `replay_view`: the extractor's view of the replay (the layout, the levels, the fold challenges,
  the residual, the committed words) is the state-passing replay's.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-! ## The opening's values from a run of the opening -/

section Opening

variable (H : Bytes → Option Digest) (word : Digest → ℕ → ℕ → Word)

/-- **Along a run of the WHIR opening**, the ladder is the announced shape's, the first round
polynomial and the levels follow, and the levels' fold challenges and residual are what `whirS`
returns. -/
theorem whir_of_xrunWith (μ R : ℕ) (cs : List StackD) (ρ : E) {s : VerifierProgramState}
    {h : List Ev} {s' : VerifierProgramState} {l : List Ev}
    (hr : xrunWith H keccakPermAnswers word
      (verifyWhirT μ R (Doom.batchedT (cs.map StackD.toT) ρ) (Doom.batchedW (cs.map StackD.toT) ρ))
        s h = some ((), s', h ++ l)) :
    ∃ levels out, Whir.ladder μ R = some levels ∧ whirS H μ R cs ρ s = some (out, s') ∧
      ∃ quad lq l', (sumcheckRoundPoly 3 (Doom.batchedT (cs.map StackD.toT) ρ) none).retSplit l =
          some (quad, lq, l') ∧
        ∃ mids last, walkOpening μ 0 levels ⟨Doom.batchedT (cs.map StackD.toT) ρ, quad, [], []⟩ l' =
            some (mids, last) ∧
          mids.map (·.1.2) ++ [last.1.2] = out.folds ∧ last.2.residual = out.residual := by
  unfold verifyWhirT at hr
  simp only [bind_eq] at hr
  obtain ⟨config, s₀, h₀, e0, hr⟩ := xrunWith_bind_some H _ word hr
  rcases hl : Whir.ladder μ R with _ | levels
  · rw [hl] at e0; simp [Verifier.liftOption, xrunWith] at e0
  rw [hl] at e0
  simp only [Verifier.liftOption, xrunWith, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl, rfl⟩ := e0
  obtain ⟨quad, s₁, h₁, e1, hr⟩ := xrunWith_bind_some H _ word hr
  obtain ⟨lq, rfl⟩ := xrunWith_extends H _ word e1
  obtain ⟨lw, hlw⟩ := xrunWith_extends H _ word hr
  have hl' : l = lq ++ lw := by
    rw [List.append_assoc] at hlw
    exact List.append_cancel_left hlw
  subst hl'
  rw [← List.append_assoc] at hr
  have hd : (⟨Doom.batchedT (cs.map StackD.toT) ρ, quad, [], []⟩ : WhirStateT) =
      (⟨batchedTD cs ρ, quad, [], []⟩ : WhirD).toT := by
    rw [← batchedTD_eq]; rfl
  rw [hd] at hr
  obtain ⟨out, e2, hw⟩ := walkOpening_of_xrunWith H word μ _ cs ρ 0 levels
    ⟨batchedTD cs ρ, quad, [], []⟩ s₁ (h ++ lq) hr
  have e1' := vrun_of_xrunWith H _ word e1
  rw [vrun_sumcheckRoundPoly, ← batchedTD_eq] at e1'
  refine ⟨levels, out, rfl, ?_, quad, lq, lw, ?_, ?_⟩
  · unfold whirS
    rw [hl]
    simp only [roundPolyS] at e1'
    rw [e1']
    exact e2
  · simpa using retSplit_of_xrunWith H _ word e1 lw
  · obtain ⟨mids, last, hwk, hf, hres⟩ := hw []
    rw [List.append_nil] at hwk
    rw [hd]
    exact ⟨mids, last, hwk, hf, hres⟩

end Opening


/-! ## The replay -/

/-- **The transcript's start at a node**: the sponge at Keccak-f of the seed, the statement digest
and the seed (`seedInput₂ seed d seed`), the proof's stream and openings, no roots. -/
def seedState (seed d : Digest) (π : Proof) : VerifierProgramState :=
  ⟨⟨keccakF1600 (SecondDigest.seedInput₂ seed d seed), []⟩, π.stream, π.openings, []⟩

/-- **What the replay returns**: the layout and the rate, the claims on the stack and the batching
challenge, the levels of the announced shape, the opening's fold challenges and residual, and the
roots with their heights and widths. -/
structure ReplayD where
  /-- The announced layout. -/
  layout : Layout
  /-- The announced rate exponent. -/
  rate : ℕ
  /-- The claims on the stack. -/
  claims : List StackD
  /-- The batching challenge. -/
  batching : E
  /-- The levels of the announced shape. -/
  levels : List Whir.Level
  /-- The opening's fold challenges and residual. -/
  out : WhirOut
  /-- The roots, each with its height and width. -/
  roots : List (Digest × ℕ × ℕ)

/-- **The replay at a node, state-passing**: from `seedState`, the front with the statement digest
`d` and the seed as the second digest, the WHIR opening at the announced shape, and the proof
consumed. -/
def replayS (H : Bytes → Option Digest) (bytecode : List K) (seed d : Digest) (π : Proof) :
    Option ReplayD :=
  match frontS bytecode d seed (seedState seed d π) with
  | none => none
  | some (((layout, R), cs, ρ), s1) =>
    match whirS H layout.stackLog R cs ρ s1 with
    | none => none
    | some (out, s2) =>
      if s2.stream.isEmpty && s2.openings.isEmpty then
        some ⟨layout, R, cs, ρ, (Whir.ladder layout.stackLog R).getD [], out, s2.roots⟩
      else none

/-- **The extractor's view of a history**: the layout, the levels, the fold challenges and the
residual of the WHIR opening along it (`openingRun`), and its committed words. -/
def historyView (V : SeededVerifier) (h : List Ev) :
    Option (Layout × List Whir.Level × List (List E) × List E × List (ℕ × ℕ × Word)) :=
  (openingRun V h).map fun o ↦
    (o.layout, o.levels, o.mids.map (·.1.2) ++ [o.last.1.2], o.last.2.residual, commits h)

/-- **The same view of the state-passing replay**, every root's word inverted through `pre`. -/
def replayView (pre : Digest → ℕ → Option Bytes) (r : ReplayD) :
    Layout × List Whir.Level × List (List E) × List E × List (ℕ × ℕ × Word) :=
  (r.layout, r.levels, r.out.folds, r.out.residual,
    r.roots.map fun x ↦ (x.2.1, x.2.2, markedWord pre x.1 x.2.1 x.2.2))

/-- The public input of a digest has that digest. -/
theorem digest_ofDigest (d : Digest) : publicInputDigest (PublicInput.ofDigest d) = d := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

/-- The seeding at a node: the IV input answered with the seed, then Keccak-f of the seed, the
statement digest and the seed. -/
theorem seed_run (prog : LeanIsaProgram) (seed d : Digest) (hash : Bytes → Option Digest)
    (hiv : hash (ivInput prog) = some seed) (pre : Digest → ℕ → Option Bytes) :
    (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩).seed.run (m := Option)
      (indexAnswers prog hash pre) keccakPermAnswers =
      some (keccakF1600 (SecondDigest.seedInput₂ seed d seed)) := by
  simp only [SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, Rom.Seed.run, Rom.Seed.hsRun,
    indexAnswers, ivInput] at hiv ⊢
  simp [hiv, keccakPermAnswers, digest_ofDigest]


/-- **The extractor's view of the replay is the state-passing replay's**: at a node under `seed`
for the statement digest `d`, with answers giving the seed at the program's IV input and the index
`pre`, the view of `replayHistory` (`historyView`) is the view of `replayS` under the answers
through the index (`replayView`). -/
theorem replay_view (prog : LeanIsaProgram) (seed d : Digest) (hash : Bytes → Option Digest)
    (hiv : hash (ivInput prog) = some seed) (pre : Digest → ℕ → Option Bytes) (π : Proof) :
    (replayHistory (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) hash pre keccakPermAnswers π).bind
        (historyView (SecondDigest.seededSecondDigest prog
          ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩)) =
      (replayS (indexAnswers prog hash pre) (bytecodeWords prog) seed d π).map (replayView pre) := by
  set V := SecondDigest.seededSecondDigest prog ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩
  set H := indexAnswers prog hash pre
  have hfront : V.front = openingFront (bytecodeWords prog)
      (SecondDigest.publicInputPhase₂ · d seed) := by
    show openingFront _ _ = _
    simp only [V, digest_ofDigest]
  have hprog := (SecondDigest.secondDigestFacts prog
    ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩).program_eq
  unfold replayHistory
  rw [seed_run prog seed d hash hiv pre]
  dsimp only
  have hs0 : (⟨⟨keccakF1600 (SecondDigest.seedInput₂ seed d seed), []⟩, π.stream, π.openings, []⟩ :
      VerifierProgramState) = seedState seed d π := rfl
  rw [hs0]
  unfold replayS
  have hA := xrunWith_map H keccakPermAnswers (markedWord pre) V.front (seedState seed d π) []
  rw [hfront, vrun_openingFront₂] at hA
  rw [← hfront] at hA
  have hfull : ∀ r, xrunWith H keccakPermAnswers (markedWord pre) V.program (seedState seed d π) [] =
      some r → commits r.2.2 = r.2.1.roots.map fun x ↦ (x.2.1, x.2.2, markedWord pre x.1 x.2.1 x.2.2) := by
    intro r hr
    obtain ⟨l, rs, he, -, hroots, hc⟩ := xrunWith_records H keccakPermAnswers (markedWord pre) _ _ _ hr
    simp only [List.nil_append] at he hroots
    simp only [seedState, List.nil_append] at hroots
    rw [he, hc, hroots]
  generalize hP : xrunWith H keccakPermAnswers (markedWord pre) V.program (seedState seed d π) [] = Pr
    at hfull
  have hP' := hP
  rw [hprog, xrunWith_bind, xrunWith_bind] at hP'
  generalize hX : xrunWith H keccakPermAnswers (markedWord pre) V.front (seedState seed d π) [] = X
    at hA hP'
  rcases X with _ | ⟨x, s1, h1⟩
  · have e : frontS (bytecodeWords prog) d seed (seedState seed d π) = none := by
      cases e : frontS (bytecodeWords prog) d seed (seedState seed d π)
      · rfl
      · rw [e] at hA; simp at hA
    rw [e]
    simp only [Option.bind_none] at hP'
    subst hP'
    rfl
  obtain ⟨⟨⟨⟨layout, R⟩, cs, ρ⟩, s1'⟩, hy, hyx⟩ := Option.map_eq_some_iff.1 hA.symm
  simp only [frontT, Prod.mk.injEq] at hyx
  obtain ⟨rfl, rfl⟩ := hyx
  rw [hy]
  dsimp only
  simp only [Option.bind_some] at hP'
  have hB := xrunWith_map H keccakPermAnswers (markedWord pre)
    (verifyWhirT layout.stackLog R (Doom.batchedT (cs.map StackD.toT) ρ)
      (Doom.batchedW (cs.map StackD.toT) ρ)) s1' h1
  rw [vrun_verifyWhirT] at hB
  generalize hY : xrunWith H keccakPermAnswers (markedWord pre)
    (verifyWhirT layout.stackLog R (Doom.batchedT (cs.map StackD.toT) ρ)
      (Doom.batchedW (cs.map StackD.toT) ρ)) s1' h1 = Y at hB hP'
  rcases Y with _ | ⟨u, s2, h2⟩
  · have e : whirS H layout.stackLog R cs ρ s1' = none := by
      cases e : whirS H layout.stackLog R cs ρ s1'
      · rfl
      · rw [e] at hB; simp at hB
    rw [e]
    simp only [Option.bind_none] at hP'
    subst hP'
    rfl
  cases u
  obtain ⟨lw, rfl⟩ := xrunWith_extends H _ (markedWord pre) hY
  obtain ⟨levels, out, hlad, hw, quad, lq, l', hq, mids, last, hwk, hf, hres⟩ :=
    whir_of_xrunWith H (markedWord pre) layout.stackLog R cs ρ hY
  rw [hw]
  dsimp only
  simp only [xrunWith, Option.bind_some] at hP'
  subst hP'
  have hc := hfull _ rfl
  dsimp only at hc
  dsimp only
  split_ifs with hcond
  · simp only [Option.bind_some, Option.map_some]
    obtain ⟨lf, hlf⟩ := xrunWith_extends H _ (markedWord pre) hX
    rw [hlf] at hX hc ⊢
    have hrs := retSplit_of_xrunWith H _ (markedWord pre) hX lw
    simp only [List.nil_append] at hrs hc ⊢
    unfold historyView openingRun
    rw [hrs]
    dsimp only
    rw [hlad]
    dsimp only
    rw [hq]
    dsimp only
    rw [hwk]
    simp only [Option.map_some, replayView, Option.getD_some, hf, hres, hc]
  · rfl

end

end Recursion.NodeExtractor

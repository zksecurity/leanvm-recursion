/-
  Recursion.Bounded.Average

  The average advantage over a uniformly random permutation is at most the ideal advantage.
-/

import Recursion.Bounded.IdealBounds
import Recursion.Bounded.IdealRun
import Recursion.Bounded.Code

/-!
# The average over permutations

**A game on the whole records** (`GameOnRecords G game localGame`): a map of the game's outputs into
records whose evaluations are at most the output's, under which a winning output wins the local
game. Each of the four games is one (`collisionOnRecords`, `proofChallengeOnRecords`,
`batchingOnRecords`, `membershipOnRecords`): its output is the records' part for it, the other parts
empty.

**`average_le_idealAdvantage`**: for a game on the whole records, a call price `c ≥ 1`, a time and
a number of bits, `𝔼[f | game.advantageFor G c f time bits] ≤
localGame.idealAdvantage G (time / c) (bits + 1)`.

The programs of at most `bits` bits are finitely many (`finite_programs`: a program's code
determines it), so for each permutation one of them attains the advantage (`advantageFor_attained`).
The ideal adversary (`bestAdversary`) stores that program's code with a marker after it, `bits + 1`
bits (`programBits`, from which `programOfBits` recovers the program); after the salt it runs the
program's first round, then the rest of its run with its calls asked of the permutation
(`continueComp`) within `time - c · seedEvaluations G` steps, and outputs the records of the output
the run returns if its check is within the time, and no records otherwise. A checked output's
evaluations are at least the seed's (`seedEvaluations_le`), so its run ends within those steps. On
every run, the adversary's calls, each costing the run at least `c + 1` steps, and the evaluations
of checking its records are together at most `time / c` (`idealRun_then`): a checked output's run
and its check take at most `time` steps at `c` steps an evaluation, and an output not checked has
the seed's evaluations, which the steps left after the last call cover. On every permutation and
salt where the stored program's checked output wins, the adversary outputs the records of the same
output (`simulateQ_continueComp`), so the ideal advantage is at least the average. Where
`time < c · seedEvaluations G` no output is checked and the average is zero.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion Recursion.Salted
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The games on the whole records -/

/-- **A game on the whole records**: a map of the game's outputs into records, of at most the
output's evaluations, under which an output that wins the game wins the local game. -/
structure GameOnRecords (G : SaltedGuest) (game : Game) (localGame : LocalGame) where
  /-- The records of an output. -/
  lift : game.Output → Records
  /-- An output that wins the game wins the local game with its records. -/
  wins : ∀ f salt output, game.Wins f salt output → localGame.WonFor G f salt (lift output)
  /-- The records' evaluations are at most the output's. -/
  evaluations_le : ∀ output, (lift output).evaluations G ≤ game.evaluations output

/-- **The collision game on the whole records**: its records the collision part. -/
def collisionOnRecords (G : SaltedGuest) : GameOnRecords G (collisionGameFor G) .collision where
  lift output := ⟨output, ⟨[], []⟩, [], []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    have h := evaluations_parts G (output : List CollisionRecord) ⟨[], []⟩ [] []
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
    exact h.le

/-- **The proof-challenge game on the whole records**: its records the proof part. -/
def proofChallengeOnRecords (G : SaltedGuest) :
    GameOnRecords G (proofChallengeGameFor G) .badProofChallenge where
  lift output := ⟨[], output, [], []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    have h := evaluations_parts G [] (output : ProofRecords) [] []
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
    exact h.le

/-- **The batching game on the whole records**: its records the batching part. -/
def batchingOnRecords (G : SaltedGuest) :
    GameOnRecords G (batchingGameFor G) .badBatchingChallenge where
  lift output := ⟨[], ⟨[], []⟩, output, []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    have h := evaluations_parts G [] ⟨[], []⟩ (output : List BatchingRecord) []
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
    exact h.le

/-- **The membership game on the whole records**: its records the matrix part. -/
def membershipOnRecords (G : SaltedGuest) :
    GameOnRecords G (membershipGameFor G) .badMembershipChallenge where
  lift output := ⟨[], ⟨[], []⟩, [], output⟩
  wins _ _ _ h := h
  evaluations_le output := by
    have h := evaluations_parts G [] ⟨[], []⟩ [] (output : List MatrixRecord)
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
    exact h.le

/-! ## Codes as numbers -/

/-- **The number of a bit list with a marker after it**, least significant bit first. -/
def markedValue : List Bool → ℕ
  | [] => 1
  | b :: l => 2 * markedValue l + (if b then 1 else 0)

theorem one_le_markedValue : ∀ l, 1 ≤ markedValue l
  | [] => le_rfl
  | b :: l => by have := one_le_markedValue l; simp only [markedValue]; omega

theorem markedValue_lt : ∀ l, markedValue l < 2 ^ (l.length + 1)
  | [] => by simp [markedValue]
  | b :: l => by
    have := markedValue_lt l
    simp only [markedValue, List.length_cons, pow_succ] at this ⊢
    split <;> omega

theorem markedValue_injective : Function.Injective markedValue := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b l' =>
      have := one_le_markedValue l'
      rcases b with _ | _ <;> simp only [markedValue, Bool.false_eq_true, ↓reduceIte] at h <;> omega
  | cons b l ih =>
    intro l' h
    cases l' with
    | nil =>
      have := one_le_markedValue l
      rcases b with _ | _ <;> simp only [markedValue, Bool.false_eq_true, ↓reduceIte] at h <;> omega
    | cons b' l' =>
      have key : b = b' ∧ markedValue l = markedValue l' := by
        rcases b with _ | _ <;> rcases b' with _ | _ <;>
          simp only [markedValue, Bool.false_eq_true, ↓reduceIte] at h <;>
          first | exact ⟨rfl, by omega⟩ | omega
      obtain ⟨rfl, h2⟩ := key
      rw [ih h2]

/-- **A program's stored bits**: its code with a marker after it, as `bits + 1` bits. -/
def programBits (bits : ℕ) (P : MachineProgram) : BitVec (bits + 1) :=
  BitVec.ofNat (bits + 1) (markedValue (programCode P))

theorem programBits_injective {bits : ℕ} {P P' : MachineProgram} (h : P.bits ≤ bits)
    (h' : P'.bits ≤ bits) (he : programBits bits P = programBits bits P') : P = P' := by
  have hv := congrArg BitVec.toNat he
  simp only [programBits, BitVec.toNat_ofNat] at hv
  have h1 := markedValue_lt (programCode P)
  have h2 := markedValue_lt (programCode P')
  have p1 : 2 ^ ((programCode P).length + 1) ≤ 2 ^ (bits + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold MachineProgram.bits at h; omega)
  have p2 : 2 ^ ((programCode P').length + 1) ≤ 2 ^ (bits + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold MachineProgram.bits at h'; omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  exact programCode_injective (markedValue_injective hv)

open Classical in
/-- **The program stored in `bits + 1` bits**: the program of at most `bits` bits stored there. -/
noncomputable def programOfBits (bits : ℕ) (a : BitVec (bits + 1)) : MachineProgram :=
  if h : ∃ P : MachineProgram, P.bits ≤ bits ∧ programBits bits P = a then Classical.choose h
  else #[]

theorem programOfBits_programBits {bits : ℕ} {P : MachineProgram} (h : P.bits ≤ bits) :
    programOfBits bits (programBits bits P) = P := by
  have hex : ∃ P' : MachineProgram, P'.bits ≤ bits ∧ programBits bits P' = programBits bits P :=
    ⟨P, h, rfl⟩
  simp only [programOfBits, hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact programBits_injective h1 h h2

/-! ## The best program -/

theorem finite_programs (bits : ℕ) : {P : OracleProgram | P.bits ≤ bits}.Finite :=
  (List.finite_length_le Bool bits).preimage programCode_injective.injOn

/-- **A supremum over the programs of at most `bits` bits is attained**, when there is one. -/
theorem iSup_programs_attained (F : OracleProgram → ℝ≥0∞) (bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    ∃ P : OracleProgram, P.bits ≤ bits ∧ (⨆ P : OracleProgram, ⨆ _ : P.bits ≤ bits, F P) = F P := by
  set T := (finite_programs bits).toFinset
  have hT : T.Nonempty := by
    obtain ⟨P, hP⟩ := hne
    exact ⟨P, (finite_programs bits).mem_toFinset.mpr hP⟩
  obtain ⟨P, hP, hmax⟩ := T.exists_max_image F hT
  have hP' : P.bits ≤ bits := (finite_programs bits).mem_toFinset.mp hP
  refine ⟨P, hP', le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun P'' hP'' ↦ hmax P'' ((finite_programs bits).mem_toFinset.mpr hP'')
  · exact le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ bits) ↦ F P) P hP'

/-- **The advantage at a permutation is attained** by a program of at most `bits` bits, when there
is one. -/
theorem advantageFor_attained (game : Game) (G : SaltedGuest) (c : ℕ) (f : Permutation)
    (time bits : ℕ) (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    ∃ P : OracleProgram, P.bits ≤ bits ∧ game.advantageFor G c f time bits =
      Pr[salt | ∃ output ∈ P.checkedOutputFor G game c f salt time, game.Wins f salt output] :=
  iSup_programs_attained _ bits hne

/-! ## The ideal adversary -/

/-- Records with nothing in them. -/
def noRecords : Records := ⟨[], ⟨[], []⟩, [], []⟩

/-- **Every check evaluates the seed.** -/
theorem seedEvaluations_le (G : SaltedGuest) (r : Records) :
    seedEvaluations G ≤ r.evaluations G := by
  obtain ⟨c, p, b, m⟩ := r
  rw [evaluations_parts]
  omega

theorem evaluations_noRecords (G : SaltedGuest) : noRecords.evaluations G = seedEvaluations G := by
  unfold noRecords
  rw [evaluations_parts]
  simp

variable {G : SaltedGuest} {game : Game} {localGame : LocalGame}

/-- **The records a run returns**: of the output it returns, if the output's check is within the
time at `c` steps an evaluation. -/
def finishRecords (embedding : GameOnRecords G game localGame) (c time : ℕ) :
    Option (MachineValue × ℕ) → Records
  | some (result, steps) =>
    match (decodeValue result : Option game.Output) with
    | some output =>
      if steps + c * game.evaluations output ≤ time then embedding.lift output else noRecords
    | none => noRecords
  | none => noRecords

/-- **The stored program's run on the salt and its seed**, its calls asked of the permutation at
`c` steps each. -/
noncomputable def idealRun (embedding : GameOnRecords G game localGame) (c time bits : ℕ)
    (stored : BitVec (bits + 1)) (input : Salt × Digest) :
    OracleComp (Common.permutationOracleSpec KeccakState) Records :=
  let P := programOfBits bits stored
  match runMachineProgram P time (encodeValue input) with
  | none => pure noRecords
  | some first => finishRecords embedding c time <$>
      continueComp P c (time - c * seedEvaluations G) time (time + 1) first

/-- **The run's calls and the evaluations of checking its records are together at most
`time / c`**, where `c · seedEvaluations G ≤ time`. -/
theorem idealRun_then (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    {time : ℕ} (hS : c * seedEvaluations G ≤ time) (bits : ℕ) (stored : BitVec (bits + 1))
    (input : Salt × Digest) :
    QueryCostThenAtMost (idealRun embedding c time bits stored input) (fun _ ↦ 1)
      (fun r ↦ r.evaluations G) (time / c) := by
  have hS' : seedEvaluations G ≤ time / c :=
    (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; exact hS)
  unfold idealRun
  dsimp only
  split
  · show noRecords.evaluations G ≤ time / c
    rw [evaluations_noRecords]
    exact hS'
  · refine (QueryCostThenAtMost.map_iff _).mpr ((continueComp_then _ hc time
      (seedEvaluations G) time _ (fun o ↦ ?_) _ _).mono (max_le (Nat.div_le_div_right
        (Nat.sub_le _ _)) hS'))
    simp only [Function.comp]
    rcases o with _ | ⟨result, steps⟩
    · left
      simp only [finishRecords, evaluations_noRecords, le_refl]
    · simp only [finishRecords]
      split
      · rename_i output _
        split
        · rename_i hle
          right
          refine ⟨result, steps, rfl, ?_⟩
          refine (embedding.evaluations_le output).trans ((Nat.le_div_iff_mul_le hc).mpr ?_)
          rw [Nat.mul_comm]
          omega
        · left
          rw [evaluations_noRecords]
      · left
        rw [evaluations_noRecords]

open Classical in
/-- **The best program at a permutation**: one that attains the advantage. -/
noncomputable def bestProgram (game : Game) (G : SaltedGuest) (c time bits : ℕ)
    (π : Equiv.Perm KeccakState) : OracleProgram :=
  if h : ∃ P : OracleProgram, P.bits ≤ bits then
    Classical.choose (advantageFor_attained game G c (⇑π) time bits h)
  else #[]

/-- **The ideal adversary of the best programs**: it stores the best program at the permutation and
runs it. -/
noncomputable def bestAdversary (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    {time : ℕ} (hS : c * seedEvaluations G ≤ time) (bits : ℕ) :
    IdealAdversary G (time / c) (bits + 1) where
  store π := programBits bits (bestProgram game G c time bits π)
  compute := idealRun embedding c time bits
  queries_le := idealRun_then embedding hc hS bits

/-- **Where the best program's checked output wins, the adversary's output wins the local game.** -/
theorem bestAdversary_wins (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    {time : ℕ} (hS : c * seedEvaluations G ≤ time) (bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) (π : Equiv.Perm KeccakState) (salt : Salt)
    (h : ∃ output ∈ (bestProgram game G c time bits π).checkedOutputFor G game c (⇑π) salt time,
      game.Wins (⇑π) salt output) :
    localGame.WonFor G (⇑π) salt ((bestAdversary embedding hc hS bits).output π salt) := by
  obtain ⟨output, hr, hwin⟩ := h
  have hspec := Classical.choose_spec (advantageFor_attained game G c (⇑π) time bits hne)
  have hbest : bestProgram game G c time bits π =
      Classical.choose (advantageFor_attained game G c (⇑π) time bits hne) := by
    simp only [bestProgram, hne, ↓reduceDIte]
  set P := bestProgram game G c time bits π
  have hbits : P.bits ≤ bits := hbest ▸ hspec.1
  -- The checked output's run.
  have hr' : P.checkedOutputFor G game c (⇑π) salt time = some output := hr
  unfold OracleProgram.checkedOutputFor at hr'
  obtain ⟨⟨result, steps⟩, hrun, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨output', hdec, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨⟨⟩, hguard, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  have hrr : output' = output := Option.some_injective _ hr'
  subst hrr
  have hle : steps + c * game.evaluations output' ≤ time := by
    unfold guard at hguard
    split at hguard
    · assumption
    · cases hguard
  unfold OracleProgram.run OracleProgram.runWith at hrun
  obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  have hcont := continues_of_continueRun P c (⇑π) time (time + 1) first _ hrest
  -- the checked output's evaluations are at least the seed's, so its run ends within
  -- `time - c · seedEvaluations G` steps
  have hseedle : c * seedEvaluations G ≤ c * game.evaluations output' :=
    Nat.mul_le_mul_left _ ((seedEvaluations_le G _).trans (embedding.evaluations_le output'))
  have hsim := simulateQ_continueComp π hcont (time - c * seedEvaluations G) time (time + 1)
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
  -- The adversary's output.
  have hseed : Id.run (keccak256With (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program)) =
      seedUnder G (⇑π) salt := rfl
  have hrec : (Id.run (simulateQ (permutationImpl π) (idealRun embedding c time bits
      (programBits bits P) (salt, seedUnder G (⇑π) salt))) : Records) =
        embedding.lift output' := by
    unfold idealRun
    dsimp only
    rw [programOfBits_programBits hbits, hfirst]
    dsimp only
    rw [simulateQ_map, hsim]
    simp only [map_pure, finishRecords, hdec]
    rw [ite_eq_left hle]
    rfl
  show localGame.WonFor G (⇑π) salt (Id.run (simulateQ (permutationImpl π)
    (idealRun embedding c time bits (programBits bits P) (salt, Id.run (keccak256With
      (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program))))))
  rw [hseed, hrec]
  exact embedding.wins _ _ _ hwin

/-! ## The average -/

open Classical in
theorem uniformProbability_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (P : α → β → Prop) :
    uniformProbability (fun x : α × β ↦ P x.1 x.2) =
      (∑ a, uniformProbability (P a)) / Fintype.card α := by
  rw [uniformProbability_eq_card]
  simp only [uniformProbability_eq_card]
  have hc : ((Finset.univ.filter fun x : α × β ↦ P x.1 x.2).card : ℝ≥0∞) =
      ∑ a, ((Finset.univ.filter (P a)).card : ℝ≥0∞) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  rw [hc, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

theorem uniformProbability_mono {α : Type} [Fintype α] [Nonempty α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : uniformProbability P ≤ uniformProbability Q :=
  MeasureTheory.measure_mono fun x hx ↦ h x hx

/-- **The average advantage is the probability that the best program wins**, over a uniformly
random permutation and salt. -/
theorem average_eq (game : Game) (G : SaltedGuest) (c time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    𝔼[f | game.advantageFor G c f time bits] =
      uniformProbability (fun x : Equiv.Perm KeccakState × Salt ↦
        ∃ output ∈ (bestProgram game G c time bits x.1).checkedOutputFor G game c (⇑x.1) x.2 time,
          game.Wins (⇑x.1) x.2 output) := by
  have hadv : ∀ π : Equiv.Perm KeccakState, game.advantageFor G c (⇑π) time bits =
      Pr[salt | ∃ output ∈
        (bestProgram game G c time bits π).checkedOutputFor G game c (⇑π) salt time,
        game.Wins (⇑π) salt output] := by
    intro π
    have hbest : bestProgram game G c time bits π =
        Classical.choose (advantageFor_attained game G c (⇑π) time bits hne) := by
      simp only [bestProgram, hne, ↓reduceDIte]
    rw [hbest]
    exact (Classical.choose_spec (advantageFor_attained game G c (⇑π) time bits hne)).2
  rw [uniformProbability_prod (fun π salt ↦ ∃ output ∈
    (bestProgram game G c time bits π).checkedOutputFor G game c (⇑π) salt time,
      game.Wins (⇑π) salt output)]
  unfold permutationAverage
  rw [Finset.sum_congr rfl fun π _ ↦ hadv π]

/-- **A checked output's run and check fit in the time**, so its check's seed does. -/
theorem seed_le_of_checked (embedding : GameOnRecords G game localGame) {P : OracleProgram}
    {c : ℕ} {f : Permutation} {salt : Salt} {time : ℕ} {output : game.Output}
    (h : output ∈ P.checkedOutputFor G game c f salt time) : c * seedEvaluations G ≤ time := by
  have h' : P.checkedOutputFor G game c f salt time = some output := h
  unfold OracleProgram.checkedOutputFor at h'
  obtain ⟨⟨result, steps⟩, -, h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨output', -, h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨⟨⟩, hguard, h'⟩ := Option.bind_eq_some_iff.mp h'
  have hle : steps + c * game.evaluations output' ≤ time := by
    unfold guard at hguard
    split at hguard
    · assumption
    · cases hguard
  have := Nat.mul_le_mul_left c
    ((seedEvaluations_le G _).trans (embedding.evaluations_le output'))
  omega

/-- **The average advantage over a uniformly random permutation is at most the ideal advantage**
of the local game, at `time / c` queries and `bits + 1` stored bits. -/
theorem average_le_idealAdvantage (embedding : GameOnRecords G game localGame) {c : ℕ}
    (hc : 1 ≤ c) (time bits : ℕ) :
    𝔼[f | game.advantageFor G c f time bits] ≤
      localGame.idealAdvantage G (time / c) (bits + 1) := by
  by_cases hS : c * seedEvaluations G ≤ time
  · by_cases hne : ∃ P : OracleProgram, P.bits ≤ bits
    · rw [average_eq game G c time bits hne]
      exact le_iSup_of_le (bestAdversary embedding hc hS bits)
        (uniformProbability_mono fun x hx ↦ bestAdversary_wins embedding hc hS bits hne x.1 x.2 hx)
    · have h0 : ∀ f : Permutation, game.advantageFor G c f time bits = 0 := fun f ↦
        le_antisymm (iSup₂_le fun P hP ↦ absurd ⟨P, hP⟩ hne) bot_le
      simp only [permutationAverage, h0, Finset.sum_const_zero, ENNReal.zero_div, zero_le]
  · -- no output is checked within the time
    have h0 : ∀ f : Permutation, game.advantageFor G c f time bits = 0 := fun f ↦
      le_antisymm (iSup₂_le fun P _ ↦ le_of_eq (le_antisymm
        ((uniformProbability_mono (Q := fun _ ↦ False) fun salt ⟨_, ho, _⟩ ↦
          hS (seed_le_of_checked embedding ho)).trans (le_of_eq (by
            unfold uniformProbability; simp))) bot_le)) bot_le
    simp only [permutationAverage, h0, Finset.sum_const_zero, ENNReal.zero_div, zero_le]

end Recursion.Bounded

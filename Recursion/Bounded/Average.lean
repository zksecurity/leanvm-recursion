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
localGame.idealAdvantage G (time / (c + 1) + time / c) (bits + 1)`.

The programs of at most `bits` bits are finitely many (`finite_programs`: a program's code
determines it), so for each permutation one of them attains the advantage (`advantageFor_attained`).
The ideal adversary (`bestAdversary`) stores that program's code with a marker after it, `bits + 1`
bits (`programBits`, from which `programOfBits` recovers the program); after the salt it runs the
program's first round, then the rest of its run with its calls asked of the permutation
(`continueComp`, at most `time / (c + 1)` of them, a call costing at least `c + 1` steps), and
outputs the records of the output the run returns if its check is within the time. Its checking is
`time / c`, the most evaluations at `c` steps each within the time. On every permutation and salt
where the stored program's checked output wins, the adversary outputs the records of the same
output (`simulateQ_continueComp`), so the ideal advantage is at least the average.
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

theorem evaluations_parts (G : SaltedGuest) (c : List CollisionRecord) (p : ProofRecords)
    (b : List BatchingRecord) (m : List MatrixRecord) :
    (Records.mk c p b m).evaluations G = seedEvaluations G +
      (c.map CollisionRecord.evaluations).sum +
      (p.list.map fun x ↦ keccakBlocks (272 + x.length)).sum +
      (p.proofs.map fun q ↦ statementEvaluations q.1 + proofEvaluations q.2).sum +
      (b.map BatchingRecord.evaluations).sum + (m.map MatrixRecord.evaluations).sum := by
  simp only [Records.evaluations, seedEvaluations, List.map_cons, List.sum_cons]
  omega

/-- **The collision game on the whole records**: its records the collision part. -/
def collisionOnRecords (G : SaltedGuest) : GameOnRecords G (collisionGameFor G) .collision where
  lift output := ⟨output, ⟨[], []⟩, [], []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    rw [evaluations_parts]
    simp [collisionGameFor]

/-- **The proof-challenge game on the whole records**: its records the proof part. -/
def proofChallengeOnRecords (G : SaltedGuest) :
    GameOnRecords G (proofChallengeGameFor G) .badProofChallenge where
  lift output := ⟨[], output, [], []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    rw [evaluations_parts]
    simp [proofChallengeGameFor]

/-- **The batching game on the whole records**: its records the batching part. -/
def batchingOnRecords (G : SaltedGuest) :
    GameOnRecords G (batchingGameFor G) .badBatchingChallenge where
  lift output := ⟨[], ⟨[], []⟩, output, []⟩
  wins _ _ _ h := h
  evaluations_le output := by
    rw [evaluations_parts]
    simp [batchingGameFor]

/-- **The membership game on the whole records**: its records the matrix part. -/
def membershipOnRecords (G : SaltedGuest) :
    GameOnRecords G (membershipGameFor G) .badMembershipChallenge where
  lift output := ⟨[], ⟨[], []⟩, [], output⟩
  wins _ _ _ h := h
  evaluations_le output := by
    rw [evaluations_parts]
    simp [membershipGameFor]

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

/-- **The advantage at a permutation is attained** by a program of at most `bits` bits, when there
is one. -/
theorem advantageFor_attained (game : Game) (G : SaltedGuest) (c : ℕ) (f : Permutation)
    (time bits : ℕ) (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    ∃ P : OracleProgram, P.bits ≤ bits ∧ game.advantageFor G c f time bits =
      Pr[salt | ∃ output ∈ P.checkedOutputFor G game c f salt time, game.Wins f salt output] := by
  set T := (finite_programs bits).toFinset
  have hT : T.Nonempty := by
    obtain ⟨P, hP⟩ := hne
    exact ⟨P, (finite_programs bits).mem_toFinset.mpr hP⟩
  obtain ⟨P, hP, hmax⟩ := T.exists_max_image
    (fun P : OracleProgram ↦
      Pr[salt | ∃ output ∈ P.checkedOutputFor G game c f salt time, game.Wins f salt output]) hT
  have hP' : P.bits ≤ bits := (finite_programs bits).mem_toFinset.mp hP
  refine ⟨P, hP', le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun P'' hP'' ↦ hmax P'' ((finite_programs bits).mem_toFinset.mpr hP'')
  · exact le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ bits) ↦
      Pr[salt | ∃ output ∈ P.checkedOutputFor G game c f salt time, game.Wins f salt output]) P hP'

/-! ## The ideal adversary -/

/-- Records with nothing in them. -/
def noRecords : Records := ⟨[], ⟨[], []⟩, [], []⟩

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
  | some first => finishRecords embedding c time <$> continueComp P c time time (time + 1) first

theorem idealRun_cost (embedding : GameOnRecords G game localGame) (c time bits : ℕ)
    (stored : BitVec (bits + 1)) (input : Salt × Digest) :
    Common.QueryCostAtMost (idealRun embedding c time bits stored input) (fun _ ↦ 1)
      (time / (c + 1)) := by
  unfold idealRun
  dsimp only
  split
  · trivial
  · exact Common.isWeightBound_map _ ((continueComp_cost _ _ _ _ _ _).mono
      (Nat.div_le_div_right (Nat.sub_le _ _)))

open Classical in
/-- **The best program at a permutation**: one that attains the advantage. -/
noncomputable def bestProgram (game : Game) (G : SaltedGuest) (c time bits : ℕ)
    (π : Equiv.Perm KeccakState) : OracleProgram :=
  if h : ∃ P : OracleProgram, P.bits ≤ bits then
    Classical.choose (advantageFor_attained game G c (⇑π) time bits h)
  else #[]

/-- **The ideal adversary of the best programs**: it stores the best program at the permutation and
runs it. -/
noncomputable def bestAdversary (embedding : GameOnRecords G game localGame) (c time bits : ℕ) :
    IdealAdversary G ((time / (c + 1) + time / c : ℕ) : ℝ≥0∞) (bits + 1) where
  store π := programBits bits (bestProgram game G c time bits π)
  compute := idealRun embedding c time bits
  calls := time / (c + 1)
  calls_le := idealRun_cost embedding c time bits
  checking := time / c
  queries_le := le_rfl

/-- **Where the best program's checked output wins, the adversary's output wins the local game.** -/
theorem bestAdversary_wins (embedding : GameOnRecords G game localGame) {c : ℕ} (hc : 1 ≤ c)
    (time bits : ℕ) (hne : ∃ P : OracleProgram, P.bits ≤ bits) (π : Equiv.Perm KeccakState)
    (salt : Salt)
    (h : ∃ output ∈ (bestProgram game G c time bits π).checkedOutputFor G game c (⇑π) salt time,
      game.Wins (⇑π) salt output) :
    ∃ records ∈ (bestAdversary embedding c time bits).output π salt,
      localGame.WonFor G (⇑π) salt records := by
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
  unfold OracleProgram.run at hrun
  obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  have hcont := continues_of_continueRun P c (⇑π) time (time + 1) first _ hrest
  have hsim := simulateQ_continueComp π hcont time time (time + 1) (by simp only; omega)
    (by simp only; omega) (by simp only; omega)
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
  have hcheck : (embedding.lift output').evaluations G ≤ time / c := by
    refine (embedding.evaluations_le output').trans ((Nat.le_div_iff_mul_le hc).mpr ?_)
    rw [Nat.mul_comm]
    omega
  refine ⟨embedding.lift output', ?_, embedding.wins _ _ _ hwin⟩
  show (if (Id.run (simulateQ (permutationImpl π) (idealRun embedding c time bits
      (programBits bits P) (salt, Id.run (keccak256With (fun s ↦ pure (π s))
        (digestBytes salt ++ ivInput G.program))))) : Records).evaluations G ≤ time / c then
      some (Id.run (simulateQ (permutationImpl π) (idealRun embedding c time bits
        (programBits bits P) (salt, Id.run (keccak256With (fun s ↦ pure (π s))
          (digestBytes salt ++ ivInput G.program))))) : Records)
      else none) = some (embedding.lift output')
  rw [hseed, hrec, ite_eq_left hcheck]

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

/-- **The average advantage over a uniformly random permutation is at most the ideal advantage**
of the local game, at `time / (c + 1) + time / c` queries and `bits + 1` stored bits. -/
theorem average_le_idealAdvantage (embedding : GameOnRecords G game localGame) {c : ℕ}
    (hc : 1 ≤ c) (time bits : ℕ) :
    𝔼[f | game.advantageFor G c f time bits] ≤
      localGame.idealAdvantage G ((time / (c + 1) + time / c : ℕ) : ℝ≥0∞) (bits + 1) := by
  by_cases hne : ∃ P : OracleProgram, P.bits ≤ bits
  · rw [average_eq game G c time bits hne]
    exact le_iSup_of_le (bestAdversary embedding c time bits) (uniformProbability_mono fun x hx ↦
      bestAdversary_wins embedding hc time bits hne x.1 x.2 hx)
  · have h0 : ∀ f : Permutation, game.advantageFor G c f time bits = 0 := fun f ↦
      le_antisymm (iSup₂_le fun P hP ↦ absurd ⟨P, hP⟩ hne) bot_le
    simp only [permutationAverage, h0, Finset.sum_const_zero, ENNReal.zero_div, zero_le]

end Recursion.Bounded

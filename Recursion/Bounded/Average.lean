/-
  Recursion.Bounded.Average

  The average advantage over a uniformly random permutation is at most the ideal advantage.
-/

import Recursion.Bounded.IdealBounds
import Recursion.Bounded.IdealRun
import Recursion.Bounded.Code

/-!
# The average over permutations

**`average_le_idealAdvantage`**: for a game, a time and a number of bits,
`𝔼[f | game.advantageFor G f time bits] ≤ game.idealAdvantage G (time / 2 + time) (bits + 1)`.

The programs of at most `bits` bits are finitely many (`finite_programs`: a program's code
determines it), so for each permutation one of them attains the advantage (`advantageFor_attained`).
The ideal adversary (`bestAdversary`) stores that program's code with a marker after it, `bits + 1`
bits (`programBits`, from which `programOfBits` recovers the program); after the salt it runs the
program's first round, then the rest of its run with its calls asked of the permutation
(`continueComp`, at most `time / 2` of them), and outputs the records the run returns if their
check is within the time. Its checking is the time. On every permutation and salt where the stored
program's checked output wins, the adversary outputs the same records (`simulateQ_continueComp`),
so the ideal advantage is at least the average.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion Recursion.Salted
open OracleComp OracleSpec
open scoped ENNReal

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
theorem advantageFor_attained (game : Game) (G : SaltedGuest) (f : Permutation) (time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    ∃ P : OracleProgram, P.bits ≤ bits ∧ game.advantageFor G f time bits =
      Pr[salt | ∃ records ∈ P.checkedOutputFor G f salt time, game.WonFor G f salt records] := by
  set T := (finite_programs bits).toFinset
  have hT : T.Nonempty := by
    obtain ⟨P, hP⟩ := hne
    exact ⟨P, (finite_programs bits).mem_toFinset.mpr hP⟩
  obtain ⟨P, hP, hmax⟩ := T.exists_max_image
    (fun P : OracleProgram ↦
      Pr[salt | ∃ records ∈ P.checkedOutputFor G f salt time, game.WonFor G f salt records]) hT
  have hP' : P.bits ≤ bits := (finite_programs bits).mem_toFinset.mp hP
  refine ⟨P, hP', le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun P'' hP'' ↦ hmax P'' ((finite_programs bits).mem_toFinset.mpr hP'')
  · exact le_iSup₂ (f := fun (P : OracleProgram) (_ : P.bits ≤ bits) ↦
      Pr[salt | ∃ records ∈ P.checkedOutputFor G f salt time, game.WonFor G f salt records]) P hP'

/-! ## The ideal adversary -/

/-- Records with nothing in them. -/
def noRecords : Records := ⟨[], ⟨[], []⟩, [], []⟩

/-- **The records a run returns**, if they are records whose check is within the time. -/
def finishRecords (G : SaltedGuest) (time : ℕ) : Option (MachineValue × ℕ) → Records
  | some (result, steps) =>
    match (decodeValue result : Option Records) with
    | some records => if steps + records.evaluations G ≤ time then records else noRecords
    | none => noRecords
  | none => noRecords

/-- **The stored program's run on the salt and its seed**, its calls asked of the permutation. -/
noncomputable def idealRun (G : SaltedGuest) (time bits : ℕ) (stored : BitVec (bits + 1))
    (input : Salt × Digest) : OracleComp (Common.permutationOracleSpec KeccakState) Records :=
  let P := programOfBits bits stored
  match runMachineProgram P time (encodeValue input) with
  | none => pure noRecords
  | some first => finishRecords G time <$> continueComp P time time (time + 1) first

theorem idealRun_cost (G : SaltedGuest) (time bits : ℕ) (stored : BitVec (bits + 1))
    (input : Salt × Digest) :
    Common.QueryCostAtMost (idealRun G time bits stored input) (fun _ ↦ 1) (time / 2) := by
  unfold idealRun
  dsimp only
  split
  · trivial
  · exact Common.isWeightBound_map _ ((continueComp_cost _ _ _ _ _).mono
      (Nat.div_le_div_right (Nat.sub_le _ _)))

open Classical in
/-- **The best program at a permutation**: one that attains the advantage. -/
noncomputable def bestProgram (game : Game) (G : SaltedGuest) (time bits : ℕ)
    (π : Equiv.Perm KeccakState) : OracleProgram :=
  if h : ∃ P : OracleProgram, P.bits ≤ bits then
    Classical.choose (advantageFor_attained game G (⇑π) time bits h)
  else #[]

/-- **The ideal adversary of the best programs**: it stores the best program at the permutation and
runs it. -/
noncomputable def bestAdversary (game : Game) (G : SaltedGuest) (time bits : ℕ) :
    IdealAdversary G ((time / 2 + time : ℕ) : ℝ≥0∞) (bits + 1) where
  store π := programBits bits (bestProgram game G time bits π)
  compute := idealRun G time bits
  calls := time / 2
  calls_le := idealRun_cost G time bits
  checking := time
  queries_le := le_rfl

/-- **Where the best program's checked output wins, so does the adversary's output.** -/
theorem bestAdversary_wins (game : Game) (G : SaltedGuest) (time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) (π : Equiv.Perm KeccakState) (salt : Salt)
    (h : ∃ records ∈ (bestProgram game G time bits π).checkedOutputFor G (⇑π) salt time,
      game.WonFor G (⇑π) salt records) :
    ∃ output ∈ (bestAdversary game G time bits).output π salt, game.WonFor G (⇑π) salt output := by
  obtain ⟨records, hr, hwin⟩ := h
  have hspec := Classical.choose_spec (advantageFor_attained game G (⇑π) time bits hne)
  have hbest : bestProgram game G time bits π =
      Classical.choose (advantageFor_attained game G (⇑π) time bits hne) := by
    simp only [bestProgram, hne, ↓reduceDIte]
  set P := bestProgram game G time bits π
  have hbits : P.bits ≤ bits := hbest ▸ hspec.1
  -- The checked output's run.
  have hr' : P.checkedOutputFor G (⇑π) salt time = some records := hr
  unfold OracleProgram.checkedOutputFor at hr'
  obtain ⟨⟨result, steps⟩, hrun, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨records', hdec, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨⟨⟩, hguard, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  have hrr : records' = records := Option.some_injective _ hr'
  subst hrr
  have hle : steps + records'.evaluations G ≤ time := by
    unfold guard at hguard
    split at hguard
    · assumption
    · cases hguard
  unfold OracleProgram.run at hrun
  obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  have hcont := continues_of_continueRun P (⇑π) time (time + 1) first _ hrest
  have hsim := simulateQ_continueComp π hcont time time (time + 1) (by simp only; omega)
    (by simp only; omega) (by simp only; omega)
  -- The adversary's output.
  have hseed : Id.run (keccak256With (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program)) =
      seedUnder G (⇑π) salt := rfl
  have hrec : (Id.run (simulateQ (permutationImpl π) (idealRun G time bits
      (programBits bits P) (salt, seedUnder G (⇑π) salt))) : Records) = records' := by
    unfold idealRun
    dsimp only
    rw [programOfBits_programBits hbits, hfirst]
    dsimp only
    rw [simulateQ_map, hsim]
    simp only [map_pure, finishRecords, hdec]
    rw [ite_eq_left hle]
    rfl
  refine ⟨records', ?_, hwin⟩
  show (if (Id.run (simulateQ (permutationImpl π) (idealRun G time bits (programBits bits P)
      (salt, Id.run (keccak256With (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program))))) :
      Records).evaluations G ≤ time then some (Id.run (simulateQ (permutationImpl π)
        (idealRun G time bits (programBits bits P) (salt, Id.run (keccak256With
          (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program))))) : Records)
      else none) = some records'
  rw [hseed, hrec, ite_eq_left (by omega)]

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
theorem average_eq (game : Game) (G : SaltedGuest) (time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    𝔼[f | game.advantageFor G f time bits] =
      uniformProbability (fun x : Equiv.Perm KeccakState × Salt ↦
        ∃ records ∈ (bestProgram game G time bits x.1).checkedOutputFor G (⇑x.1) x.2 time,
          game.WonFor G (⇑x.1) x.2 records) := by
  have hadv : ∀ π : Equiv.Perm KeccakState, game.advantageFor G (⇑π) time bits =
      Pr[salt | ∃ records ∈ (bestProgram game G time bits π).checkedOutputFor G (⇑π) salt time,
        game.WonFor G (⇑π) salt records] := by
    intro π
    have hbest : bestProgram game G time bits π =
        Classical.choose (advantageFor_attained game G (⇑π) time bits hne) := by
      simp only [bestProgram, hne, ↓reduceDIte]
    rw [hbest]
    exact (Classical.choose_spec (advantageFor_attained game G (⇑π) time bits hne)).2
  rw [uniformProbability_prod (fun π salt ↦ ∃ records ∈
    (bestProgram game G time bits π).checkedOutputFor G (⇑π) salt time,
      game.WonFor G (⇑π) salt records)]
  unfold permutationAverage
  rw [Finset.sum_congr rfl fun π _ ↦ hadv π]

/-- **The average advantage over a uniformly random permutation is at most the ideal advantage**,
at `time / 2 + time` queries and `bits + 1` stored bits. -/
theorem average_le_idealAdvantage (game : Game) (G : SaltedGuest) (time bits : ℕ) :
    𝔼[f | game.advantageFor G f time bits] ≤
      game.idealAdvantage G ((time / 2 + time : ℕ) : ℝ≥0∞) (bits + 1) := by
  by_cases hne : ∃ P : OracleProgram, P.bits ≤ bits
  · rw [average_eq game G time bits hne]
    exact le_iSup_of_le (bestAdversary game G time bits) (uniformProbability_mono fun x hx ↦
      bestAdversary_wins game G time bits hne x.1 x.2 hx)
  · have h0 : ∀ f : Permutation, game.advantageFor G f time bits = 0 := fun f ↦
      le_antisymm (iSup₂_le fun P hP ↦ absurd ⟨P, hP⟩ hne) bot_le
    simp only [permutationAverage, h0, Finset.sum_const_zero, ENNReal.zero_div, zero_le]

end Recursion.Bounded

/-
  Recursion.Extractor.Walk

  Lemma P: a reading doomed at a stop of an accepted history and not doomed at a later stop, with
  no opening between, gives a group of the history with bad challenges.
-/

module

public import Recursion.Extractor.Readings

/-!
# Lemma P

Let the verifier accept along `H`, and let `ρ` be a reachable reading of the prefix of `H` of length
`N`. A **stop** of `H` is a prefix length at which `H` ends with a prover move (`Boundary`) or the
program is at a prover move or the verdict (`MoveAt`). Let `a ≤ b ≤ N` be stops with no query node
of the program at the prefixes from `a` to below `b`. If `ρ` is doomed at `a` and not at `b`, then
(**`badGroup_of_reading`**) a group of `H` from a boundary `h₁` to its end `h₂` has challenges bad
on `h₁` (`BadChallenges`), witnessed by the reading (`BadChallengesIn`): the prefix of `ρ` at `h₁` is
the reading that is doomed at `h₁` and not after the group, and its run over the group is a prefix
of `ρ`.

*Proof.* Along the run: at a prover move doom is kept (the certificate's `read`, `grind`,
`commit`), from a boundary the group runs to its end without a boundary, and the end lies at or
before `b` because `b` is a stop; a group whose end is not doomed is bad, its events being
challenges and the same on `ρ` and on `H`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open Recursion.Density
open VerifierProgram

@[expose] public section

variable (V : SeededVerifier) [V.Facts]

section Steps

variable {V} {H : List Ev}
  (hacc : V.program.after H = some (.ret true))
  {N : ℕ} {ρ : List Ev} (hρ : ReadsFewer ρ (H.take N))
  (hr : V.program.Reachable ρ)

omit [V.Facts] in
include hacc in
/-- A prover move or the verdict before the end of an accepted history is a prover move. -/
theorem move_lt {a : ℕ} (ha : MoveAt V H a) (hlt : a < H.length) :
    ∃ e, H[a]? = some e ∧ ((∃ x, e = .read x) ∨ (∃ b, e = .grind b) ∨
      ∃ ht wd W, e = .commit ht wd W) ∧ ∃ q, V.program.after (H.take (a + 1)) = some q := by
  obtain ⟨p, hp, hm⟩ := ha
  obtain ⟨e, he⟩ : ∃ e, H[a]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hsplit : H.take (a + 1) = H.take a ++ [e] := by
    rw [List.take_add_one, he]; rfl
  obtain ⟨q, hq⟩ := Recursion.after_of_prefix hacc (List.take_prefix (a + 1) H)
  refine ⟨e, he, ?_, q, hq⟩
  rw [hsplit, VerifierProgram.after_append_single e hp] at hq
  cases p with
  | ret c => cases e <;> simp [VerifierProgram.after] at hq
  | fail => exact absurd hm id
  | sample k => exact absurd hm id
  | query i ps k => exact absurd hm id
  | read k => cases e <;> simp_all [VerifierProgram.after]
  | grind b k => cases e <;> simp_all [VerifierProgram.after]
  | commit ht w k => cases e <;> simp_all [VerifierProgram.after]

include hρ in
theorem readsFewer_take_take {n : ℕ} (hn : n ≤ N) : ReadsFewer (ρ.take n) (H.take n) := by
  have := hρ.take n
  rwa [List.take_take, min_eq_left hn] at this

include hacc hρ hr in
/-- **A prover move keeps the reading's doom.** -/
theorem doom_move {a : ℕ} (ha : MoveAt V H a) (haN : a < N) (hN : N ≤ H.length)
    (hD : Dm V (ρ.take a)) :
    Boundary (H.take (a + 1)) ∧ Dm V (ρ.take (a + 1)) := by
  obtain ⟨e, he, hm, -⟩ := move_lt hacc ha (by omega)
  obtain ⟨p, hp, hpm⟩ := ha
  have hlen := hρ.length_eq
  rw [List.length_take, min_eq_left hN] at hlen
  have hsplitH : H.take (a + 1) = H.take a ++ [e] := by rw [List.take_add_one, he]; rfl
  obtain ⟨e₀, he₀⟩ : ∃ e₀, ρ[a]? = some e₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hsplitρ : ρ.take (a + 1) = ρ.take a ++ [e₀] := by rw [List.take_add_one, he₀]; rfl
  have hfe : EvListsFewer e₀ e := by
    have := readsFewer_take_take hρ (n := a + 1) (by omega)
    rw [hsplitH, hsplitρ] at this
    have hd := this.drop a
    rw [List.drop_left' (by simp; omega), List.drop_left' (by simp; omega)] at hd
    exact List.forall₂_cons.mp hd |>.1
  have hreach : V.program.Reachable (ρ.take (a + 1)) :=
    reachable_of_prefix hr (List.take_prefix _ _)
  have hafter : V.program.after (ρ.take a) = some p := by
    rw [after_eq_of_readsFewer (readsFewer_take_take hρ (by omega))]; exact hp
  have hra := reachable_of_prefix hr (List.take_prefix a ρ)
  refine ⟨?_, ?_⟩
  · rw [hsplitH]
    rcases hm with ⟨x, rfl⟩ | ⟨b, rfl⟩ | ⟨ht, wd, W, rfl⟩
    · exact boundary_append_read _ _
    · exact boundary_append_grind _ _
    · exact boundary_append_commit _ _ _ _
  · rw [hsplitρ]
    have hq := Recursion.after_of_prefix (P := V.program) hacc
      (List.take_prefix (a + 1) H)
    obtain ⟨q, hq⟩ := hq
    rw [hsplitH, VerifierProgram.after_append_single e hp] at hq
    rcases hfe with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
    · cases p with
      | ret c => cases e₀ <;> simp [VerifierProgram.after] at hq
      | fail => simp [VerifierProgram.after] at hq
      | sample k => exact absurd hpm id
      | query i ps k => exact absurd hpm id
      | read k =>
        cases e₀ <;> simp only [VerifierProgram.after, reduceCtorEq, Option.some.injEq] at hq
        exact SeededVerifier.Facts.doom_read _ hra hafter hD
      | grind b k =>
        cases e₀ <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
        rename_i b'
        by_cases hbb : b = b'
        · subst hbb
          exact SeededVerifier.Facts.doom_grind hra hafter hD
        · simp [hbb] at hq
      | commit ht w k =>
        cases e₀ <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
        rename_i ht' w' W
        by_cases hs : ht = ht' ∧ w = w'
        · obtain ⟨rfl, rfl⟩ := hs
          rw [hsplitρ] at hreach
          exact SeededVerifier.Facts.doom_commit W hra hafter
            (wellShaped_of_reachable hreach) hD
        · simp [hs] at hq
    · cases p with
      | commit ht' w' k =>
        simp only [VerifierProgram.after] at hq
        by_cases hs : ht' = ht ∧ w' = w
        · obtain ⟨rfl, rfl⟩ := hs
          rw [hsplitρ] at hreach
          exact SeededVerifier.Facts.doom_commit W hra hafter
            (wellShaped_of_reachable hreach) hD
        · simp [hs] at hq
      | _ => simp [VerifierProgram.after] at hq

end Steps

/-- **A stop** of `H`: the prefix of length `n` ends with a prover move, or the program is at a
prover move or the verdict there. -/
def Stop (H : List Ev) (n : ℕ) : Prop := Boundary (H.take n) ∨ MoveAt V H n

/-- No query node of the program at the prefixes of `H` from `a` to below `b`. -/
def QueryFree (H : List Ev) (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → ∀ j ps (k : List (List K) → VerifierProgram Bool),
    V.program.after (H.take n) ≠ some (.query j ps k)

theorem noCommit_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h)
    (hc : ∀ e ∈ h, ∀ ht w W, e ≠ Ev.commit ht w W) : ∀ e ∈ h₀, ∀ ht w W, e ≠ Ev.commit ht w W := by
  induction hh with
  | nil => simp
  | cons he _ ih =>
    intro e hmem ht w W hEq
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases he with rfl | ⟨ht', w', W₀, W', rfl, rfl, -⟩
      · exact hc _ List.mem_cons_self ht w W hEq
      · exact hc _ List.mem_cons_self ht' w' W' rfl
    · exact ih (fun e he' ↦ hc e (List.mem_cons_of_mem _ he')) e hmem ht w W hEq

/-- **Bad challenges witnessed by a reading**: the challenges from `h₁` to `h₂` are bad on `h₁`, with
a witness whose run over the group is a prefix of the reading `ρ`. -/
def BadChallengesIn (ρ h₁ h₂ : List Ev) : Prop :=
  h₁ <+: h₂ ∧ ¬ OpensColumns h₁ h₂ ∧ ∃ h₀, ReadsFewer h₀ h₁ ∧ V.program.Reachable h₀ ∧
    h₀ ++ h₂.drop h₁.length <+: ρ ∧ V.doom h₀ ∧ ¬ V.doom (h₀ ++ h₂.drop h₁.length)

omit [V.Facts] in
theorem BadChallengesIn.bad {ρ h₁ h₂ : List Ev} (h : BadChallengesIn V ρ h₁ h₂) :
    BadChallenges V h₁ h₂ := by
  obtain ⟨h1, h2, h₀, h3, h4, -, h5, h6⟩ := h
  exact ⟨h1, h2, h₀, h3, h4, h5, h6⟩

section Group

variable {V} {H : List Ev}
  (hacc : V.program.after H = some (.ret true))
  {N : ℕ} {ρ : List Ev} (hρ : ReadsFewer ρ (H.take N))
  (hr : V.program.Reachable ρ)

omit [V.Facts] in
include hacc in
theorem query_node_of_event {n : ℕ} {rows : List (List K)} (hn : H[n]? = some (.query rows)) :
    ∃ j ps k, V.program.after (H.take n) = some (.query j ps k) := by
  have hlt : n < H.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hn; cases hn
  obtain ⟨q, hq⟩ := Recursion.after_of_prefix hacc (List.take_prefix (n + 1) H)
  obtain ⟨p, hp⟩ := Recursion.after_of_prefix hacc (List.take_prefix n H)
  rw [List.take_add_one, hn] at hq
  simp only [Option.toList_some] at hq
  rw [VerifierProgram.after_append_single _ hp] at hq
  cases p <;> simp [VerifierProgram.after] at hq
  exact ⟨_, _, _, hp⟩

omit [V.Facts] in
include hacc hρ hr in
/-- **A group from a doomed boundary**: it ends at or before the next stop `b`; at its end the
reading is doomed, or the group is bad. -/
theorem group_step {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (hN : N ≤ H.length)
    (ha : Boundary (H.take a)) (hb : Stop V H b) (hfree : QueryFree V H a b)
    (hDa : Dm V (ρ.take a)) (hDb : ¬ Dm V (ρ.take b)) :
    (∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
      BadChallengesIn V ρ h₁ h₂) ∨
    ∃ c, a ≤ c ∧ c < b ∧ MoveAt V H c ∧ Dm V (ρ.take c) := by
  have haH : (H.take a).length = a := by simp; omega
  obtain ⟨h_e, -, hpe, hg⟩ := exists_groupEnd hacc (H.length - a + 1) (H.take a)
    (by simp; omega) (List.take_prefix _ _) (List.prefix_refl _) (noBnd_refl _)
  have hec : h_e = H.take h_e.length := List.prefix_iff_eq_take.mp hpe
  set c := h_e.length with hc
  obtain ⟨hpre, hnb, p, hp, hm⟩ := hg
  have hac : a ≤ c := by have := hpre.length_le; omega
  have hcH : c ≤ H.length := hpe.length_le
  have hcb : c ≤ b := by
    by_contra hcb
    rcases Nat.eq_or_lt_of_le hab with rfl | hab'
    · exact hDb hDa
    rcases hb with hbB | hbM
    · refine hnb b (by omega) (by omega) ?_
      rw [hec, List.take_take, min_eq_left (by omega)]; exact hbB
    · obtain ⟨e, he, hme, -⟩ := move_lt hacc hbM (by omega)
      refine hnb (b + 1) (by omega) (by omega) ?_
      rw [hec, List.take_take, min_eq_left (by omega), List.take_add_one, he]
      rcases hme with ⟨x, rfl⟩ | ⟨b', rfl⟩ | ⟨ht, wd, W, rfl⟩
      · exact boundary_append_read _ _
      · exact boundary_append_grind _ _
      · exact boundary_append_commit _ _ _ _
  by_cases hDc : Dm V (ρ.take c)
  · refine .inr ⟨c, hac, ?_, ⟨p, by rw [← hec]; exact hp, hm⟩, hDc⟩
    rcases Nat.eq_or_lt_of_le hcb with h | h
    · rw [h] at hDc; exact absurd hDc hDb
    · exact h
  · -- The group's events are no commitment, and are the same on the reading.
    have hnc : ∀ e ∈ h_e.drop a, ∀ ht w W, e ≠ Ev.commit ht w W := by
      intro e he ht w W rfl
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
      rw [List.getElem_drop] at hie
      rw [List.length_drop] at hi
      refine hnb (a + i + 1) (by omega) (by omega) ?_
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hie]
      exact boundary_append_commit _ _ _ _
    have hfe : ReadsFewer ((ρ.take c).drop a) (h_e.drop a) := by
      rw [hec]; exact (readsFewer_take_take hρ (by omega)).drop a
    have heq := eq_of_readsFewer_noCommit hfe (noCommit_of_readsFewer hfe hnc)
    have hrun : ρ.take a ++ h_e.drop (H.take a).length = ρ.take c := by
      rw [haH, ← heq, show ρ.take a = (ρ.take c).take a by rw [List.take_take, min_eq_left hac],
        List.take_append_drop]
    refine .inl ⟨H.take a, h_e, hpe, ha, ⟨hpre, hnb, p, hp, hm⟩, hpre, ?_,
      ρ.take a, readsFewer_take_take hρ (by omega), reachable_of_prefix hr (List.take_prefix _ _),
      by rw [hrun]; exact List.take_prefix _ _, hDa, by rw [hrun]; exact hDc⟩
    rintro ⟨rows, hmem⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    rw [List.getElem?_drop, haH, hec, List.getElem?_take] at hi
    split at hi
    · rename_i hlt
      obtain ⟨j, ps, k, hk⟩ := query_node_of_event hacc hi
      exact hfree (a + i) (by omega) (by omega) j ps k hk
    · cases hi

include hacc hρ hr in
/-- **Lemma P.** -/
theorem badGroup_of_reading (hN : N ≤ H.length) {b : ℕ} (hbN : b ≤ N)
    (hb : Stop V H b) (hDb : ¬ Dm V (ρ.take b)) :
    ∀ a, a ≤ b → Stop V H a → QueryFree V H a b → Dm V (ρ.take a) →
      ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
        BadChallengesIn V ρ h₁ h₂ := by
  intro a
  induction hd : b - a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    intro hab ha hfree hDa
    have hmove : ∀ c, a ≤ c → c < b → MoveAt V H c → Dm V (ρ.take c) →
        ∃ h₁ h₂, h₂ <+: H ∧ Boundary h₁ ∧ GroupEnd V.program h₁ h₂ ∧
          BadChallengesIn V ρ h₁ h₂ := by
      intro c hac hcb hc hDc
      obtain ⟨hB, hD⟩ := doom_move hacc hρ hr hc (by omega) hN hDc
      exact ih (b - (c + 1)) (by omega) (c + 1) rfl (by omega) (.inl hB)
        (fun n h1 h2 ↦ hfree n (by omega) h2) hD
    rcases ha with hB | hM
    · rcases group_step hacc hρ hr hab hbN hN hB hb hfree hDa hDb with h | ⟨c, hac, hcb, hc, hDc⟩
      · exact h
      · exact hmove c hac hcb hc hDc
    · rcases Nat.eq_or_lt_of_le hab with rfl | hab'
      · exact absurd hDa hDb
      · exact hmove a le_rfl hab' hM hDa

end Group

end
end Recursion

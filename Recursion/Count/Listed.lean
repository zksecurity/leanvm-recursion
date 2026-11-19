/-
  Recursion.Count.Listed

  The listed history is good: at most `eventsBound π` events, rows of at most the listed inputs'
  size.
-/

module

public import Recursion.Count.CheckCost
public import Recursion.Count.Doom.Within

/-!
# The listed history is good

A row of a committed word of the listed history is the leaf a descent reaches (`listedWordC`):
the words of a listed input of `8w` bytes, `w` words, so at most the listed inputs' size
(`listedWordC_rows`). Every commitment of the counted run's history holds a word of the run
(`xrunW_commits`), so **`historyC_good`**: every prefix of the listed history is good at
`histBound π`: at most `eventsBound π` events, rows of `bytesSize (keysOf prog L)` words, openings
of at most `256` rows of at most `256` words.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open Recursion.Counted

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

theorem preimage_some {pairs : List (Bytes × Digest)} {d : Digest} {len : ℕ} {x : Bytes}
    (h : Extraction.preimage pairs d len = some x) : x.length = len ∧ ∃ d', (x, d') ∈ pairs := by
  unfold Extraction.preimage at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i p hp
    split at h
    · cases h
      have hm := List.mem_of_find?_eq_some hp
      have hh := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.2, p.2, hm⟩
    · simp at h

theorem descend_some {pairs : List (Bytes × Digest)} {w : ℕ} :
    ∀ {ht : ℕ} {d : Digest} {v : ℕ} {l : List K},
      Extraction.MerkleProofs.descend pairs w ht d v = some l →
        l.length = w ∧ ∃ x d', (x, d') ∈ pairs ∧ x.length = 8 * w
  | 0, d, v, l, h => by
    simp only [Extraction.MerkleProofs.descend, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨hl, d', hd⟩ := preimage_some hx
    exact ⟨Extraction.MerkleProofs.length_bytesWords w x, x, d', hd, hl⟩
  | ht + 1, d, v, l, h => by
    simp only [Extraction.MerkleProofs.descend, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact descend_some hx

theorem le_bytesSize {keys : List Bytes} {x : Bytes} (hx : x ∈ keys) : x.length ≤ bytesSize keys :=
  bytesSize_ge hx

/-- **A row of a listed word** is at most the listed inputs' size. -/
theorem listedWordC_rows (H : Bytes → Option Digest) (keys : List Bytes) (root : Digest)
    (ht w v : ℕ) : (listedWordC H keys root ht w v).length ≤ bytesSize keys := by
  unfold listedWordC
  rcases hd : Extraction.MerkleProofs.descend (Extraction.answerPairs H keys) w ht root v with
    _ | l
  · simp
  · obtain ⟨hl, x, d', hm, hx⟩ := descend_some hd
    have := le_bytesSize (Extraction.MerkleProofs.mem_answerPairs.mp hm).1
    simp only [Option.getD_some]
    omega

theorem commits_singleton_append (h : List Ev) (e : Ev) :
    commits (h ++ [e]) = commits h ++ commits [e] := commits_append h [e]

section Run

variable (H : Bytes → Option Digest) (hp : ℕ → ℕ)

/-- **The commitments of a counted run's history**: the history's, and words of the run. -/
theorem xrunW_commits (W : Digest → ℕ → ℕ → Counted Word) {α : Type} (p : CProgram α) :
    ∀ (s : VerifierProgramState) (h : List Ev) {a : α} {s' : VerifierProgramState}
      {hist : List Ev}, (Steps.xrunW H hp W p s h).val = some (a, s', hist) →
        ∀ c ∈ commits hist, c ∈ commits h ∨ ∃ r, c.2.2 = (W r c.1 c.2.1).val := by
  induction p with
  | tick n k ih =>
    intro s h a' s' hist hr
    simp only [Steps.xrunW, bind_val, tick] at hr
    exact ih s h hr
  | ret a =>
    intro s h a' s' hist hr c hc
    simp only [Steps.xrunW, step_val, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    exact .inl hc
  | fail => intro s h a' s' hist hr; simp [Steps.xrunW] at hr
  | read k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, hs]
    · simp only [Steps.xrunW, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsObserve with _ | sp
      · simp
      · intro a' s' hist hr c hc
        simp only [bind_val, append_val] at hr
        rcases ih x _ _ hr c hc with h1 | h1
        · simp only [commits_append, commits, List.append_nil] at h1; exact .inl h1
        · exact .inr h1
  | sample k ih =>
    intro s h
    simp only [Steps.xrunW, bind_val, squeezeS, priced_val]
    rcases squeeze (m := Option) keccakPermAnswers s.sponge with _ | r
    · simp
    · intro a' s' hist hr c hc
      simp only [bind_val, append_val] at hr
      rcases ih r.1 _ _ hr c hc with h1 | h1
      · simp only [commits_append, commits, List.append_nil] at h1; exact .inl h1
      · exact .inr h1
  | grind b k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x, xs⟩
    · simp [Steps.xrunW, hs]
    · simp only [Steps.xrunW, hs, bind_val, absorbS, squeezeS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x dsPowNonce with _ | sp
      · simp
      · simp only [bind_val, priced_val]
        rcases squeeze (m := Option) keccakPermAnswers sp with _ | r
        · simp
        · simp only [bind_val]
          split
          · intro a' s' hist hr c hc
            simp only [bind_val, append_val] at hr
            rcases ih _ _ hr c hc with h1 | h1
            · simp only [commits_append, commits, List.append_nil] at h1; exact .inl h1
            · exact .inr h1
          · simp
  | commit ht w k ih =>
    intro s h
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [Steps.xrunW, hs]
    · simp [Steps.xrunW, hs]
    · simp only [Steps.xrunW, hs, bind_val, absorbS, priced_val]
      rcases absorb (m := Option) keccakPermAnswers s.sponge x0 dsObserve with _ | sp0
      · simp
      · simp only [bind_val, priced_val]
        rcases absorb (m := Option) keccakPermAnswers sp0 x1 dsObserve with _ | sp1
        · simp
        · simp only [bind_val]
          rcases digestFromHalves (x0, x1) with _ | root
          · simp
          · intro a' s' hist hr c hc
            simp only [bind_val, append_val] at hr
            rcases ih _ _ hr c hc with h1 | h1
            · simp only [commits_append, commits, List.mem_append,
                List.mem_singleton] at h1
              rcases h1 with h1 | rfl
              · exact .inl h1
              · exact .inr ⟨root, rfl⟩
            · exact .inr h1
  | query i ps k ih =>
    intro s h
    simp only [Steps.xrunW, bind_val]
    rcases hro : s.roots[i]? with _ | ⟨root, ht', w⟩ <;>
      rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp
    · simp
    · simp
    · simp only [bind_val, openS, priced_val]
      rcases openPhaseWithHash (m := Option) H root ht' w ps phase with _ | _ | rows
      · simp
      · simp
      · intro a' s' hist hr c hc
        simp only [bind_val, append_val] at hr
        rcases ih rows _ _ hr c hc with h1 | h1
        · simp only [commits_append, commits, List.append_nil] at h1; exact .inl h1
        · exact .inr h1

end Run

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The listed history's commitments** hold listed words. -/
theorem historyC_rows (L : List Bytes) (π : Proof) :
    ∀ c ∈ commits (Steps.historyC prog input L π).val, ∀ v,
      (c.2.2 v).length ≤ bytesSize (keysOf prog L) := by
  unfold Steps.historyC
  simp only [bind_val, tick]
  rcases (seedRun (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
    (seedOf prog input)).val with _ | seed
  · simp [commits]
  · simp only [bind_val]
    rcases hr : (Steps.xrunW (listedTable prog keccakAnswers L) (lookupPrice (keysOf prog L))
      (word prog L) (programC prog input) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []).val with
        _ | ⟨a, s', hist⟩
    · simp [commits]
    · intro c hc v
      simp only [step_val] at hc
      rcases xrunW_commits _ _ _ _ _ _ hr c hc with h1 | ⟨r, h1⟩
      · simp [commits] at h1
      · rw [h1]
        simp only [word, priced_val]
        exact listedWordC_rows _ _ _ _ _ _

/-- **Every prefix of the listed history is good.** -/
theorem historyC_good (L : List Bytes) (π : Proof) (m : ℕ) :
    GoodHist (histBound π) (bytesSize (keysOf prog L))
      ((Steps.historyC prog input L π).val.take m) := by
  refine ⟨?_, fun c hc v ↦ ?_, (historyC_shaped prog input L π).take m⟩
  · unfold histBound
    have := Nat.mul_le_mul_left (gapMax + 1)
      ((List.length_take_le' m _).trans (historyC_length_le prog input L π))
    omega
  have hp := List.take_append_drop m (Steps.historyC prog input L π).val
  have : c ∈ commits (Steps.historyC prog input L π).val := by
    rw [← hp, commits_append]; exact List.mem_append_left _ hc
  exact historyC_rows prog input L π c this v

end
end Recursion.Steps

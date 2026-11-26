/-
  Recursion.Bounded.HalvesEvent

  At Keccak's halves, a program that only calls the permutation has the checked output it has
  against Keccak-f[1600], and a won proof game is won over the pair.
-/

module

public import Recursion.Salted.Continues
public import Recursion.Seg.ProofTest
public import Recursion.Seg.Perm
public import RecursionStatement.Salted.Halves

/-!
# The proof game at Keccak's halves

At Keccak's halves `T` (`keccakHalves`):

* `pairOutputFor_of_run`: a program whose run against Keccak-f[1600] returns proof records has
  the same run against `T`, its calls answered by `V ∘ U` at the same price
  (`ContinuesWith.map`), and so the same checked output.
* `winsProofAt_of_winsProof`: records that win the proof game win it over `T`: the seed, the keyed
  hash, the statements' digests and the permutation over `V ∘ U` are Keccak's, and a bad group for
  the doom of the certificate is a bad group for the doom at Keccak's segments, which decides it on
  reachable histories (`badGroup_deployed`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Protocol.Compile.Rom Recursion.Split
open Recursion.SecondDigest Common

@[expose] public section

/-! ## The run -/

/-- A call of the permutation, read as a query to the pair. -/
theorem decode_pairQuery_call {v : MachineValue} {q : PermutationQuery KeccakState}
    (h : decodeValue v = some q) : decodeValue v = some (PairQuery.call q) := by
  simp only [decodeValue] at h
  split at h
  · rename_i x
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have hs' : (decodeValue x : Option KeccakState) = some s := hs
    show (decodeValue x : Option KeccakState).map (fun x ↦ PairQuery.call (.forward x)) = _
    rw [hs']
    rfl
  · rename_i y
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have hs' : (decodeValue y : Option KeccakState) = some s := hs
    show (decodeValue y : Option KeccakState).map (fun y ↦ PairQuery.call (.inverse y)) = _
    rw [hs']
    rfl
  · cases h

/-- **At Keccak's halves, a call is answered as Keccak-f[1600] answers it.** -/
theorem pairAnswer_call (q : PermutationQuery KeccakState) :
    pairAnswer keccakHalves (.call q) = permutationAnswer keccakF q := by
  have hp : keccakHalves.perm = keccakF1600 := Seg.keccakHalves_perm
  generalize keccakHalves = T at hp ⊢
  rcases q with x | y
  · exact congrFun hp x
  · have hinj : Function.Injective keccakF1600 := by
      rw [← hp]
      exact fun a b h ↦ T.1.injective (T.2.injective h)
    have hy : keccakF1600 (T.1.symm (T.2.symm y)) = y := by
      rw [← hp]
      simp [Tables.perm]
    show T.1.symm (T.2.symm y) = Function.invFun keccakF1600 y
    exact hinj (hy.trans (Function.invFun_eq (f := keccakF1600) ⟨_, hy⟩).symm)

/-- **A run against Keccak-f[1600] within its time is the run against Keccak's halves.** -/
theorem runWith_of_run {P : OracleProgram} {c time : ℕ}
    {x : MachineValue} {out : MachineValue × ℕ} (h : P.run c keccakF time x = some out)
    (ht : out.2 ≤ time) : P.runWith (pairAnswer keccakHalves) (pairPrice c) time x = some out := by
  obtain ⟨v₀, p₀, h0, hc⟩ := continues_of_run h
  exact runWith_of_continuesWith h0 (hc.map PairQuery.call (fun _ _ ↦ decode_pairQuery_call)
    pairAnswer_call (fun _ ↦ rfl)) ht

/-- **At Keccak's halves, the checked output of a program's records** is the records its run
against Keccak-f[1600] returns, where the run and the check fit in the time. -/
theorem pairOutputFor_of_run {R : OracleProgram}
    {G : SaltedGuest} {c : ℕ} {salt : Salt} {time tR : ℕ} {v : MachineValue} {r : ProofRecords}
    (hrun : R.run c keccakF time (encodeValue (salt, seedUnder G keccakF salt)) = some (v, tR))
    (hdec : decodeValue v = some r) (ht : tR + c * proofEvaluationsFor G r ≤ time) :
    R.pairOutputFor G (proofGameFor G) c keccakHalves salt time = some r := by
  have hs : seedUnder G keccakHalves.perm salt = seedUnder G keccakF salt := by
    rw [Seg.keccakHalves_perm]
  unfold OracleProgram.pairOutputFor
  dsimp only [proofGameFor]
  rw [hs, runWith_of_run hrun (by simp only; omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, hdec]
  simp only [guard, ht, ↓reduceIte]
  rfl

/-! ## The win -/

/-- **A bad group for the certificate's doom is a bad group for the doom at Keccak's segments**,
where the list has no collision: its histories are reachable, and on them the two dooms agree
(`leanVmDoomDecides₂`). -/
theorem badGroup_deployed {prog : LeanIsaProgram} {input : PublicInput₂}
    {hash : Bytes → Option Digest} {perm : KeccakState → Option KeccakState} {L : List Bytes}
    {π : Proof} (hcol : ¬ Collision prog hash L)
    (h : BadGroup (seededSecondDigest prog input) hash perm L π) :
    BadGroup (Seg.seededAt₂ deployedSegments prog input) hash perm L π := by
  obtain ⟨hacc, h₁, h₂, hp, hb, hg, h12, hno, h₀, hf, hr₀, hD, hnD⟩ := h
  have hr := reachable_listedHistory (seededSecondDigest prog input) (perm := perm)
    (answersInj_of_not_collision hcol) π
  have hs : Density.SameH h₁ h₀ := Density.sameH_of_readsFewer hf
  have hr₂ : (programOf₂ prog input).Reachable (h₀ ++ h₂.drop h₁.length) := by
    refine Density.reachable_append_samples hs hr₀ _ (Seg.samples_of_groupEnd hg hno) ?_
    obtain ⟨u, rfl⟩ := h12
    rw [List.drop_left]
    exact reachable_of_prefix hr hp
  refine ⟨hacc, h₁, h₂, hp, hb, hg, h12, hno, h₀, hf, hr₀, ?_, ?_⟩
  · exact (Seg.leanVmDoomDecides₂ prog input h₀ hr₀).2 hD
  · exact fun h ↦ hnD ((Seg.leanVmDoomDecides₂ prog input _ hr₂).1 h)

/-- **At Keccak's halves, records that win the proof game win it over the pair.** -/
theorem winsProofAt_of_winsProof (G : SaltedGuest) (salt : Salt) (r : ProofRecords)
    (h : WinsProof G salt r) : WinsProofAt G keccakHalves salt r := by
  have hseg : Seg.tableSegments keccakHalves = deployedSegments := Seg.keccakHalves_segments
  have hp : keccakHalves.perm = keccakF1600 := Seg.keccakHalves_perm
  generalize keccakHalves = T at hseg hp ⊢
  obtain ⟨hcol, p, hpm, hacc, hev⟩ := h
  have hseed : splitSeed G T salt = seedOfSalt G.program salt := by
    simp only [splitSeed, hp]
    rfl
  have hhash : splitKeyedHash G T (seedOfSalt G.program salt) =
      keyedAnswers G.program (seedOfSalt G.program salt) := by
    funext x
    simp only [splitKeyedHash, hp, keyedAnswers]
    split <;> rfl
  have hperm : splitPerm T = keccakPermAnswers := by
    funext s
    simp only [splitPerm, hp]
    rfl
  have hdig : ∀ seed (s : NodeStatement) n,
      statementDigestWith (spongeAnswers T.perm) seed s n = some (saltedStatementDigest seed s n) :=
    fun seed s n ↦ by rw [hp]; rfl
  unfold WinsProofAt SaltedProofEscape splitRecords
  dsimp only
  rw [hseed, hhash, hperm, hseg]
  refine ⟨hcol, (PublicInput.ofDigest (saltedStatementDigest (seedOfSalt G.program salt) p.1 p.2.1),
    p.2.2), ?_, hacc, ?_⟩
  · refine List.mem_filterMap.mpr ⟨p, hpm, ?_⟩
    rw [hdig]
    rfl
  · rcases hev with hb | hq
    · exact .inl (badGroup_deployed hcol hb)
    · exact .inr hq

end
end Recursion.Salted

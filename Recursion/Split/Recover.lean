/-
  Recursion.Split.Recover

  A split escape off the flags is a hit of a trial: at one of the adversary's half queries, or at
  one of the referee's calls after the IV.
-/

import Recursion.Split.IvExclusion
import Recursion.Split.Run
import LeanVM.Protocol.EndToEnd.Sound.Runs

/-!
# A split escape is a trial's hit

Let the adversary's log be consistent with the tables and the main log have no flag. A group of the
listed history that leaves a statement's doom (`SplitEscape`) is a group of leanVM's
random-oracle reading of the derived log: the derived log has no failure (`noFail_derivedLog`),
answers the hash as the list explains (`lookH_derivedLog_main`) and runs the listed verifier
(`xverifyM_derived`). leanVM's escape inequality (`final_escape`) gives a record of term at least
one; a group without squeezes escapes with probability one, which the test's sparsity excludes for
`δ < 1`. The record is the decoder's reading of an input at its completion (`mem_kinds_derivedLog`),
and that reading is the one at the input's first forward `U` query (`stepF_issue`), the trial's
record. Its group hits on the tables within `groupStates` states (`termF_of_term`). The query is
one of the adversary's, or the `U` query of a referee call; the IV's calls are excluded
(`ivCall_term_zero`). Hence `recover`.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Records of the derived log -/

/-- **The records of the derived log**: the decoder's readings of the inputs of forward
completions, at their completion. -/
theorem mem_kinds_derivedLog {T : Tables} {L : SplitLog} (hc : Consistent T L) (cut : ℕ)
    (iv : Bytes) {κ : Compile.Rom.Shape × KeccakState} :
    ∀ (n : ℕ) (hn : n ≤ L.length),
      κ ∈ (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take n))).kinds →
      ∃ (k : ℕ) (hk : k < n) (x : KeccakState),
        edgeSem T (L.take k) (L[k]'(by omega)) = some (.forward x, T.perm x) ∧
        κ = ((stepF leanVmSeeds anyProgram (derivedLog cut iv (L.take k))
          (decode leanVmSeeds anyProgram (derivedLog cut iv (L.take k))) x).1, T.perm x) := by
  intro n
  induction n with
  | zero => intro _ h; simp [derivedLog, DState.init, decode, decodeAux, Dec.init] at h
  | succ n ih =>
    intro hn h
    have hnl : n < L.length := by omega
    rcases derivedLog_step hc cut iv hnl with he | ⟨x, hed, he | ⟨s', bs', m', -, -, he⟩⟩
    · rw [he] at h
      obtain ⟨k, hk, x', h1, h2⟩ := ih (by omega) h
      exact ⟨k, by omega, x', h1, h2⟩
    all_goals
      first
        | (rw [he, kinds_decode_append_inr] at h)
        | (rw [he, show ∀ (A : Log) (b c : Entry), A ++ [b, c] = (A ++ [b]) ++ [c] from
            fun _ _ _ ↦ by simp, decode_append_inl, kinds_decode_append_inr] at h)
      rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk, x', h1, h2⟩ := ih (by omega) h
        exact ⟨k, by omega, x', h1, h2⟩
      · rw [List.mem_singleton] at h
        exact ⟨n, by omega, x, hed, h⟩

theorem edgeEntries_cut {cut cut' : ℕ} (iv : Bytes) {j : ℕ} (hj : j < cut) (hj' : j < cut')
    (R R' : TranscriptReplay) (ed : Common.PermutationQuery KeccakState × KeccakState) :
    edgeEntries cut iv j R R' ed = edgeEntries cut' iv j R R' ed := by
  rcases ed with ⟨x | y, z⟩
  · simp only [edgeEntries]
    split
    · split
      · simp [hj, hj']
      · rfl
    · rfl
  · rfl

/-- The derived log of a log no longer than both cuts does not depend on the cut. -/
theorem derivedLog_cut (iv : Bytes) :
    ∀ (ℓ : SplitLog) {cut cut' : ℕ}, ℓ.length ≤ cut → ℓ.length ≤ cut' →
      derivedLog cut iv ℓ = derivedLog cut' iv ℓ := by
  intro ℓ
  induction ℓ using List.reverseRecOn with
  | nil => intro _ _ _ _; rfl
  | append_singleton ℓ e ih =>
    intro cut cut' h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    rw [derivedLog_append, derivedLog_append, ih (cut := cut) (cut' := cut') (by omega) (by omega)]
    have hp : ∀ c, (dstates c iv ℓ).proj = (dstates 0 iv ℓ).proj := fun c ↦ by
      rw [dstates_proj, dstates_proj]
    have hr : ∀ c, (dstates c iv ℓ).replay = (dstates 0 iv ℓ).replay := fun c ↦ by
      rw [dstates_replay, dstates_replay]
    rw [hp cut, hr cut, hp cut', hr cut']
    congr 1
    cases (dstates 0 iv ℓ).proj.edge e with
    | none => rfl
    | some ed => exact edgeEntries_cut iv (by omega) (by omega) _ _ _

theorem pcalls_length_le (f : KeccakState → KeccakState) {α : Type} :
    ∀ (oa : OracleComp PSpec α) (n : ℕ), IsTotalQueryBound oa n → (pcalls f oa).length ≤ n
  | PFunctor.FreeM.pure a, n, _ => by simp [pcalls]
  | PFunctor.FreeM.liftBind s k, n, hn => by
    rw [show (PFunctor.FreeM.liftBind s k : OracleComp PSpec α) =
      (liftM (PSpec.query s) >>= k : OracleComp PSpec α) from rfl,
      isTotalQueryBound_query_bind_iff] at hn
    have := pcalls_length_le f (k (f s)) (n - 1) (hn.2 _)
    simp only [pcalls, List.length_cons]
    omega

theorem getElem?_flatMap_callHalves (T : Tables) :
    ∀ (l : List KeccakState) (c : ℕ) (hc : c < l.length),
      (l.flatMap (callHalves T))[2 * c]? = some (.fwd .u l[c], T.1 l[c]) ∧
        (l.flatMap (callHalves T))[2 * c + 1]? = some (.fwd .v (T.1 l[c]), T.perm l[c])
  | [], c, hc => by simp at hc
  | a :: l, 0, _ => by simp [callHalves]
  | a :: l, c + 1, hc => by
    have ih := getElem?_flatMap_callHalves T l c (by simpa using hc)
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem?_append_right (by simp only [callHalves, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right (by simp only [callHalves, List.length_cons, List.length_nil]; omega)]
    simp only [callHalves, List.length_cons, List.length_nil]
    rw [show 2 * (c + 1) - (0 + 1 + 1) = 2 * c by omega,
      show 2 * (c + 1) + 1 - (0 + 1 + 1) = 2 * c + 1 by omega]
    exact ih

theorem length_flatMap_callHalves (T : Tables) (l : List KeccakState) :
    (l.flatMap (callHalves T)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [callHalves, ih]; ring

end Recursion.Split

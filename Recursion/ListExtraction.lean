/-
  Recursion.ListExtraction

  Extraction from a fixed list of hash inputs: when the proof's extractor succeeds on an accepted
  proof, leanVM's extractor, reading the hash's answers at a list of inputs, returns a valid
  execution, if those answers are injective and the root's accepted openings are listed.
-/

module

public import RecursionStatement.Events
public import LeanVM.Protocol.Extraction.Sound

/-!
# Extraction from a list

leanVM's `Sound.extractor_of_extracted` runs the extractor on the answers of a prefix of the
random oracle's ordered log, under `¬ Fail` (no collision, and no answer that is a chunk of an
earlier input) and with no answer past the prefix equal to the root. Its uses of the log are two:
the answers are injective, and the word the prefix commits to is the word the whole log commits
to. With a fixed answer table and a list of inputs the second becomes a hypothesis about the
root: its accepted openings climb through listed inputs only (`RootListed`).

* `extract_listed`: then the root commits to the same word under the table and under its answers
  at the listed inputs.
* `extract_of_extracted_listed`: **extraction from a list**. If the table's answers at the listed
  inputs are injective, the announced root's accepted openings are listed, and the proof's
  extractor succeeds on an accepted proof, then `Extraction.extract` on the listed answers and
  the list returns a valid execution.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Listed answers -/

theorem listedAnswers_eq_some {H : Bytes → Option Digest} {keys : List Bytes} {x : Bytes}
    {d : Digest} : listedAnswers H keys x = some d ↔ x ∈ keys ∧ H x = some d := by
  unfold listedAnswers
  split <;> simp_all

/-- The listed answers are answers. -/
theorem listedAnswers_le {H : Bytes → Option Digest} {keys : List Bytes} :
    ∀ x v, listedAnswers H keys x = some v → H x = some v :=
  fun _ _ h ↦ (listedAnswers_eq_some.mp h).2

/-- The list covers the listed answers. -/
theorem keysCover_listedAnswers (H : Bytes → Option Digest) (keys : List Bytes) :
    Extraction.MerkleProofs.KeysCover (listedAnswers H keys) keys :=
  fun _ _ h ↦ (listedAnswers_eq_some.mp h).1

/-- A climb through listed inputs is a climb through the listed answers. -/
theorem climb_listed {H : Bytes → Option Digest} {keys : List Bytes} :
    ∀ (n : Digest) (q : ℕ) (path : List Digest) (r : Digest),
      (∀ x ∈ climbInputs H n q path, x ∈ keys) →
      climbWithHash (m := Option) H n q path = some r →
        climbWithHash (m := Option) (listedAnswers H keys) n q path = some r
  | _, _, [], _, _, h => h
  | n, q, s :: ss, r, hk, h => by
    rw [climb_cons, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p, hp, hc⟩ := h
    have hin : nodeInput n s q ∈ keys := hk _ (by simp [climbInputs])
    refine ⟨p, listedAnswers_eq_some.mpr ⟨hin, hp⟩, climb_listed p (q / 2) ss r ?_ hc⟩
    intro x hx
    exact hk x (by simp [climbInputs, hp, hx])

/-- An accepted opening whose inputs are listed is accepted through the listed answers. -/
theorem openOne_listed {H : Bytes → Option Digest} {keys : List Bytes} {r : Digest}
    {ht w q : ℕ} {o : Opening} (hk : ∀ x ∈ openingInputs H q o, x ∈ keys)
    (h : openOneWithHash (m := Option) H r ht w q o = some true) :
    openOneWithHash (m := Option) (listedAnswers H keys) r ht w q o = some true := by
  rw [openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  have hin : o.leaf.flatMap K.toBytes ∈ keys := hk _ (by simp [openingInputs])
  refine ⟨hw, hl, ld, listedAnswers_eq_some.mpr ⟨hin, hld⟩, climb_listed ld q o.path r ?_ hc⟩
  intro x hx
  exact hk x (by simp [openingInputs, hld, hx])

/-- **A listed root commits to the same word under the listed answers.** -/
theorem extract_listed {H : Bytes → Option Digest} {keys : List Bytes} {r : Digest} {ht w : ℕ}
    (hl : RootListed H keys r ht w) :
    extract H r ht w = extract (listedAnswers H keys) r ht w := by
  have heq : ∀ p, (fun o ↦ openOneWithHash (m := Option) H r ht w p o = some true) =
      (fun o ↦ openOneWithHash (m := Option) (listedAnswers H keys) r ht w p o = some true) :=
    fun p ↦ funext fun o ↦ propext ⟨fun h ↦ openOne_listed (hl p o h) h,
      openOne_mono listedAnswers_le⟩
  funext p
  show pickLeaf _ = pickLeaf _
  rw [heq p]

/-- The extractor's word reads the lanes of the extracted word: the two differ only at the
unlisted columns, zeros in the one and empty in the other. -/
theorem committedWord_getD_extract (H : Bytes → Option Digest) (r : Digest) (ht w v u : ℕ) :
    (Extraction.committedWord H r ht w v).reverse.getD u 0 = (extract H r ht w v).reverse.getD u 0 := by
  unfold Extraction.committedWord extract pickLeaf
  split <;> simp

/-! ## Extraction from a list -/

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- **Extraction from a list.** For an accepted proof whose extracted history, under the cache
`c`, gives the proof's extractor a good candidate: if the cache's hash answers at the listed
inputs `keys` are injective and every opening the cache accepts against the announced root climbs
through listed inputs, then leanVM's extractor, reading the cache's answers at the listed inputs
and the list, returns a valid execution. -/
theorem extract_of_extracted_listed {c : KeccakCalls.QueryCache} {π : Proof} {keys : List Bytes}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hinj : AnswersInj (listedAnswers (fun x ↦ c (.inl x)) keys))
    (hlisted : ∀ (lay : Layout) (R : ℕ) (st : VerifierProgramState) (root : Digest) (ht w : ℕ),
      Extraction.afterRoot (bytecodeWords prog) π = some ((lay, R), st) →
      st.roots.head? = some (root, ht, w) → RootListed (fun x ↦ c (.inl x)) keys root ht w)
    (hx : Extracted prog input c π) :
    ∃ t, Extraction.extract prog input (bytecodeWords prog)
      (listedAnswers (fun x ↦ c (.inl x)) keys) keys π = some t ∧ ValidExecution prog input t := by
  obtain ⟨s₀, q₀, hx, hs₀, hM₀⟩ := hx
  unfold extractStack at hx
  dsimp only at hx
  split at hx
  · rename_i s ρ W hann hfw
    split at hx
    · rename_i hq
      obtain ⟨⟨root, ht, w, -, hW, st, haf, hhead⟩, hgood, level, rest, hcfg⟩ :=
        commitment_eq hv hann hfw
      obtain ⟨q, hqc, hM⟩ := hq
      obtain ⟨t, hct, -⟩ := Halting.candidateExecution_of_extracted hgood.2.1 hM
      have hadm := hgood.2.2.1
      simp only [stackLog_verifierLayout] at hadm hcfg
      have hcand := mem_candidates (A' := Extraction.johnsonThreshold (leanIsaμ prog s) ρ) hqc
        (thrOf_eq_johnsonThreshold hadm hcfg).ge
      have hWk : W = extract (listedAnswers (fun x ↦ c (.inl x)) keys) root ht w :=
        hW.trans (extract_listed (hlisted _ _ _ _ _ _ haf hhead))
      have hagr : ∀ q : Vector K (2 ^ leanIsaμ prog s), Extraction.agreement ρ W q =
          Extraction.agreement ρ
            (Extraction.committedWord (listedAnswers (fun x ↦ c (.inl x)) keys) root ht w) q := by
        intro q
        unfold Extraction.agreement
        refine Finset.filter_congr fun v _ ↦ forall_congr' fun u ↦ ?_
        rw [committedWord_getD_extract, hWk]
      replace hcand : q.values ∈ Extraction.Candidates (leanIsaμ prog s) ρ
          (Extraction.johnsonThreshold (leanIsaμ prog s) ρ)
          (Extraction.committedWord (listedAnswers (fun x ↦ c (.inl x)) keys) root ht w) := by
        show _ ≤ (Extraction.agreement ρ _ q.values).card
        rw [← hagr]
        exact hcand
      have hμ : 16 ≤ leanIsaμ prog s ∧ leanIsaμ prog s ≤ 30 := by
        have h1 := hadm.1
        have h2 := hadm.2.1
        unfold Whir.minLogStack at h1
        unfold Whir.maxLogStack at h2
        omega
      have hR : 1 ≤ ρ ∧ ρ ≤ 4 := by
        have h1 := hadm.2.2.1
        have h2 := hadm.2.2.2
        omega
      exact Extraction.ExtractProofs.extract_of_candidate haf hhead
        (fun x y v hx hy ↦ hinj x y v hx hy) (keysCover_listedAnswers _ keys)
        (stackLog_verifierLayout prog s) hμ hR hcand hct
    · simp at hx
  · simp at hx

end
end Recursion

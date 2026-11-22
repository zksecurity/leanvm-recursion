/-
  Recursion.Extractor.StepCap

  The executions the erasure-decoding extractor returns take at most `2^30` steps.
-/

module

public import Recursion.Extractor.Trace
public import LeanVM.Protocol.Extraction.Halting

/-!
# The step cap of an extracted execution

The extractor runs the stack it decodes with leanVM's halting search (`candidateExecutionIn`),
which stops within the layout's step cap (`haltLoop_le`). The layout is the one the verifier's
front returns, `verifierLayout prog s` at sizes `s` the verifier admits (`front_layout`, from
leanVM's `readSizes_ret_sizes`). There the cap is at most `2^30` (`stepCap_le`): it counts the rows
of the six opcode tables, the memory's words and the bytecode's slots, and each of these eight
tables has a committed column (leanVM's `capCol`), hence a block of the stack of its height, so the
cap is at most the stack's size `2^μ`, and the verifier admits `μ ≤ 30`.

**`extractE_stepCount_le`**: every execution `extractE V` returns has at most `2^30` steps.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open VerifierProgram

@[expose] public section

/-- **The halting search stops within its fuel**: from `n` steps, at most `n + fuel`. -/
theorem haltLoop_le (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) :
    ∀ fuel n r m, Extraction.haltLoop memIdx codeIdx prog L fuel n r = some m → m ≤ n + fuel
  | 0, n, r, m, h => by
    simp only [Extraction.haltLoop] at h
    split_ifs at h
    cases h; omega
  | fuel + 1, n, r, m, h => by
    simp only [Extraction.haltLoop] at h
    split_ifs at h
    · cases h; omega
    · split at h
      · cases h
      · have := haltLoop_le memIdx codeIdx prog L fuel (n + 1) _ m h
        omega

/-- **An execution of a stack takes at most the layout's step cap.** -/
theorem candidateExecutionIn_stepCount_le {memIdx codeIdx : Std.HashMap UInt64 ℕ}
    {prog : LeanIsaProgram} {input : PublicInput} {layout : Layout} {μ : ℕ} {q : Vector K (2 ^ μ)}
    {t : Execution prog}
    (h : Extraction.candidateExecutionIn memIdx codeIdx prog input layout q = some t) :
    t.stepCount ≤ Extraction.stepCap layout := by
  unfold Extraction.candidateExecutionIn Extraction.haltingRunIn at h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  have := haltLoop_le _ _ _ _ _ _ _ _ hn
  simpa using this

/-- **The step cap at admissible sizes is at most `2^30`**: the eight tables it counts have
distinct committed columns, hence distinct blocks of the stack of their heights, so the cap is at
most the stack's size `2^μ`, and admissible sizes have `μ ≤ 30`. -/
theorem stepCap_le (prog : LeanIsaProgram) {s : Sizes} (hs : s.Admissible prog) :
    Extraction.stepCap (verifierLayout prog s) ≤ 2 ^ 30 := by
  rw [Halting.stepCap_verifierLayout, ← Halting.sum_kappa_capCol]
  let g : Fin 8 → Fin (blocks prog s).n := fun i ↦ blockOf (Halting.capCol i)
    (Halting.not_isVirtual_capCol i)
  have hg : ∀ i, kappa prog s (Halting.capCol i) = (blocks prog s).size (g i) := fun i ↦ by
    show _ = kappa prog s (stackOrder prog s)[(g i : ℕ)]
    rw [stackOrder_blockOf]
  have hinj : Function.Injective g := fun a b hab ↦ by
    have ha := stackOrder_blockOf prog s (Halting.capCol a) (Halting.not_isVirtual_capCol a)
    have hb := stackOrder_blockOf prog s (Halting.capCol b) (Halting.not_isVirtual_capCol b)
    have : Halting.capCol a = Halting.capCol b := by
      rw [← ha, ← hb]
      exact congrArg (fun x : Fin (blocks prog s).n ↦ (stackOrder prog s)[(x : ℕ)]) hab
    exact Halting.capCol_injective this
  have hμ : leanIsaμ prog s ≤ 30 := hs.2.2.2
  calc ∑ i, 2 ^ kappa prog s (Halting.capCol i)
      = ∑ i, 2 ^ (blocks prog s).size (g i) := by simp only [hg]
    _ = ∑ b ∈ Finset.univ.image g, 2 ^ (blocks prog s).size b :=
        (Finset.sum_image (f := fun b ↦ 2 ^ (blocks prog s).size b) (s := Finset.univ)
          fun a _ b _ hab ↦ hinj hab).symm
    _ ≤ ∑ b, 2 ^ (blocks prog s).size b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (blocks prog s).total := (Blocks.total_eq_sum _).symm
    _ ≤ 2 ^ leanIsaμ prog s := blocks_fits prog s
    _ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ

/-- **The front's layout is the verifier's layout at admissible sizes.** -/
theorem front_layout {V : SeededVerifier} {l : List Ev} {x : (Layout × ℕ) × List StackClaim × E}
    (h : V.front.after l = some (.ret x)) :
    ∃ s : Sizes, s.Admissible V.prog ∧ x.1.1 = verifierLayout V.prog s := by
  simp only [SeededVerifier.front, openingFront, bind_eq, pure_eq] at h
  obtain ⟨a, la, n1, -, hla, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lc, n2, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lb, n3, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lt, n4, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lp, n5, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lk, n6, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, lr, n7, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨_, ls, n8, -, -, h⟩ := after_bind_eq_ret _ _ _ h
  obtain ⟨-, hxa⟩ := ret_after_ret h
  have hax : x.1 = a := by rw [← hxa]
  obtain ⟨s, hs, -, hl, -⟩ := readSizes_ret_sizes V.prog hla
  exact ⟨s, hs, by rw [hax, hl]⟩

/-- **The opening run's layout is one the front returns.** -/
theorem openingRun_layout {V : SeededVerifier} {h : List Ev} {o : OpeningRun}
    (ho : openingRun V h = some o) :
    ∃ x l₁ l₂, V.front.retSplit h = some (x, l₁, l₂) ∧ o.layout = x.1.1 := by
  unfold openingRun at ho
  rcases hf : V.front.retSplit h with _ | ⟨⟨⟨layout, R⟩, claims, ρ⟩, l₁, l⟩
  · rw [hf] at ho; cases ho
  · rw [hf] at ho
    simp only at ho
    split at ho
    · split at ho
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp ho
        exact ⟨_, _, _, rfl, rfl⟩
      · cases ho
    · cases ho

/-- **The executions the erasure-decoding extractor returns take at most `2^30` steps.** -/
theorem extractE_stepCount_le (V : SeededVerifier) {hash : Bytes → Option Digest}
    {pre : Digest → ℕ → Option Bytes} {perm : KeccakState → Option KeccakState} {π : Proof}
    {t : Execution V.prog} (h : extractE V hash pre perm π = some t) : t.stepCount ≤ 2 ^ 30 := by
  unfold extractE at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨hist, -, o, ho, level₀, -, g, -, h⟩ := h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨x, l₁, l₂, hf, hl⟩ := openingRun_layout ho
  obtain ⟨s, hs, hx⟩ := front_layout (retSplit_eq_some_iff.mp hf).2
  have := candidateExecutionIn_stepCount_le h
  rw [hl, hx] at this
  exact this.trans (stepCap_le V.prog hs)

end

end Recursion

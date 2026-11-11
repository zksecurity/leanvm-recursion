/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterLanes
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSponge

/-! Counter hash certificates bind every source coefficient, partial-cell width and actual permutation lane. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterPermutation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The complete original message has full cells followed by exactly one four-byte counter. -/
structure Certificate where
  /-- The number of complete cells before the terminal counter. -/
  count : Nat
  /-- Every original source cell retains its physical operand. -/
  terms : Fin (count + 1) → Term
  /-- All source cells retain independently checked canonical high coefficients. -/
  canonical : Fin (count + 1) → EqualityProof
  /-- The counter's unused twelve bytes are independently proved zero. -/
  width : ByteBound.Evidence
  /-- Each actual block retains all twenty-five exact lane equalities. -/
  lanes : Nat → Fin 25 → EqualityProof

/-- The initial state is zero and every later state is its exact predecessor's physical output. -/
def previous (bindings : Array PermutationTrace.Binding) (block : Fin bindings.size) (lane : Fin 25) : Term :=
  if first : block.val = 0 then .constant 0
  else
    let prior := bindings[block.val - 1]'(by omega)
    SpongeLanes.physical prior.outputOdd (fun i => .local (prior.output * gpow i.val)) lane

/-- Counter absorption combines the original byte stream with the complete previous state. -/
def expected (bindings : Array PermutationTrace.Binding) (certificate : Certificate)
    (block : Fin bindings.size) (lane : Fin 25) : Term :=
  if lane.val < 17 then .add (previous bindings block lane)
    (CounterLanes.message certificate.count certificate.terms (17 * block.val + lane.val))
  else previous bindings block lane

/-- A checked four-byte counter supplies its zero upper word when reconstructing physical lanes. -/
def facts (premises : List Equation) (certificate : Certificate) : List Equation :=
  premises ++ [⟨.limb (certificate.terms (Fin.last certificate.count)) 1, .constant 0⟩]

/-- The additional lane equation follows only from the original independently checked counter width. -/
theorem facts_sound (premises : List Equation) (certificate : Certificate)
    (checked : certificate.width.check premises = some (certificate.terms (Fin.last certificate.count)))
    (read : K → Option E) (fp : K) (valid : ∀ equation ∈ premises, equation.Holds read fp) :
    ∀ equation ∈ facts premises certificate, equation.Holds read fp := by
  obtain ⟨value, accessed, within⟩ := certificate.width.sound premises _ checked read fp valid
  intro equation member
  rcases List.mem_append.mp member with old | fresh
  · exact valid equation old
  · obtain rfl := List.mem_singleton.mp fresh
    refine ⟨0, ?_, rfl⟩
    simp only [Term.eval, accessed, Option.map_some, within.1]
    rfl

/-- Every original cell, unused counter byte and actual permutation lane requires independent evidence. -/
def check (premises : List Equation) (bindings : Array PermutationTrace.Binding) (certificate : Certificate) : Bool :=
  ((List.finRange (certificate.count + 1)).all fun i =>
    checkTermEq premises (.limb (certificate.terms i) 2) (.constant 0) (certificate.canonical i)) &&
  (certificate.width.check premises == some (certificate.terms (Fin.last certificate.count))) &&
  (bindings.size == 2 * certificate.count / 17 + 1) &&
  ((List.finRange bindings.size).all fun b => (List.finRange 25).all fun i =>
    let actual := bindings[b]
    checkTermEq (facts premises certificate) (SpongeLanes.physical actual.inputOdd
      (Duplex.inputTerms actual.message actual.tail actual.boundary actual.capacity) i)
      (expected bindings certificate b i) (certificate.lanes b.val i))

/-- Complete counter-permutation checking reconstructs the exact byte-counted sponge on the same image. -/
theorem sound (premises : List Equation) (bindings : Array PermutationTrace.Binding) (certificate : Certificate)
    (checked : check premises bindings certificate = true) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (permutations : ∀ b ∈ bindings.toList, b.Holds read fp)
    (final : Fin bindings.size) (last : final.val + 1 = bindings.size)
    (even : (bindings[final]).outputOdd = false) :
    ∃ cells outputs,
      (∀ i, (certificate.terms i).eval read fp = some (cells i)) ∧
      (∀ i, IsCanonical128 (cells i)) ∧
      (∀ i : Fin 13, read (fp * ((bindings[final]).output * gpow i.val)) = some (outputs i)) ∧
      outputs = sponge (List.ofFn cells) (some (16 * certificate.count + 4)) (fun _ => 0) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨canonicalChecked, widthChecked⟩, count⟩, laneChecks⟩ := checked
  have canonical : ∀ i, ∃ value, (certificate.terms i).eval read fp = some value ∧ IsCanonical128 value := by
    intro i
    exact SpongeWords.canonical_sound premises _ _
      (List.all_eq_true.mp canonicalChecked i (List.mem_finRange i)) read fp valid
  choose cells accessed canonical using canonical
  obtain ⟨counter, counterRead, within⟩ := certificate.width.sound premises _ widthChecked read fp valid
  have sameCounter := Option.some.inj (counterRead.symm.trans (accessed (Fin.last certificate.count)))
  subst counter
  have witnesses : ∀ b : Fin bindings.size, ∃ inputs outputs,
      (∀ i, (Duplex.inputTerms (bindings[b]).message (bindings[b]).tail (bindings[b]).boundary (bindings[b]).capacity i).eval read fp = some (inputs i)) ∧
      (∀ i, read (fp * ((bindings[b]).output * gpow i.val)) = some (outputs i)) ∧
      KeccakCells (bindings[b]).inputOdd (bindings[b]).outputOdd inputs outputs := by
    intro b
    exact permutations bindings[b] (List.mem_iff_getElem.mpr ⟨b.val, by simpa only [Array.length_toList] using b.isLt, by simp only [Array.getElem_toList]; rfl⟩)
  choose inputs outputs inputReads outputReads relations using witnesses
  have previousEval : ∀ b i, (previous bindings b i).eval read fp =
      some (SpongeLanes.value (SpongeChain.previous bindings.size (fun _ => 0)
        (fun b => (bindings[b]).outputOdd) outputs b i)) := by
    intro b i
    unfold previous SpongeChain.previous
    split
    · rfl
    · let prior : Fin bindings.size := ⟨b.val - 1, by omega⟩
      have priorReads : ∀ j : Fin 13, (Term.local ((bindings[prior]).output * gpow j.val)).eval read fp = some (outputs prior j) := by
        intro j
        exact outputReads prior j
      exact SpongeLanes.physical_sound (bindings[prior]).outputOdd _ (outputs prior) read fp priorReads i
  let front := List.ofFn fun i : Fin certificate.count => cells i.castSucc
  let bytes := CounterStream.bytes front (cells (Fin.last certificate.count))
  have laneFacts := facts_sound premises certificate widthChecked read fp valid
  have absorbed : ∀ b i, cellsToState (bindings[b]).inputOdd (inputs b) i =
      if i.val < 17 then SpongeChain.previous bindings.size (fun _ => 0) (fun b => (bindings[b]).outputOdd) outputs b i ^^^
        messageLane bytes (136 * b.val + 8 * i.val)
      else SpongeChain.previous bindings.size (fun _ => 0) (fun b => (bindings[b]).outputOdd) outputs b i := by
    intro b i
    have accepted := List.all_eq_true.mp (List.all_eq_true.mp laneChecks b (List.mem_finRange b)) i (List.mem_finRange i)
    apply SpongeLanes.equality_sound (facts premises certificate) _ _ (certificate.lanes b.val i) accepted read fp laneFacts
      _ _ (SpongeLanes.physical_sound _ _ _ read fp (inputReads b) i)
    unfold expected
    split
    · rename_i rate
      have messageEval := CounterLanes.message_sound certificate.count certificate.terms cells read fp accessed within
        (17 * b.val + i.val) (by have := b.isLt; omega)
      have offset : 8 * (17 * b.val + i.val) = 136 * b.val + 8 * i.val := by omega
      rw [offset] at messageEval
      change ((previous bindings b i).eval read fp >>= fun a =>
        (CounterLanes.message certificate.count certificate.terms (17 * b.val + i.val)).eval read fp >>= fun c => some (a + c)) = _
      rw [previousEval, messageEval]
      exact congrArg some (SpongeLanes.value_xor _ _).symm
    · exact previousEval b i
  have chain := SpongeChain.sound bytes bindings.size (fun _ => 0)
    (fun b => (bindings[b]).inputOdd) (fun b => (bindings[b]).outputOdd) inputs outputs relations absorbed final
  refine ⟨cells, outputs final, accessed, canonical, outputReads final, ?_⟩
  have source : sponge (List.ofFn cells) (some (16 * certificate.count + 4)) (fun _ => 0) =
      stateToCells false (spongeBlocks bytes (final.val + 1) 0 (fun _ => 0)) := by
    have equation := CounterStream.sponge_eq (List.ofFn fun i : Fin certificate.count => cells i.castSucc)
      (cells (Fin.last certificate.count)) (fun _ => 0)
    simp only [List.length_ofFn] at equation
    rw [List.ofFn_succ_last, equation]
    congr 2
    omega
  rw [source, ← chain, ← even]
  have packed := funext (relations final).2
  conv_lhs => rw [packed]
  rw [packed, cellsToState_stateToCells]

end LeanVmSecurity.Recursion.Translation.Dsl.CounterPermutation

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeLanes
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSuffix
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongeCall

/-! Complete whole-word sponge certificates check every source byte and every actual permutation lane. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.WholeSponge
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every original message word, permutation lane and output address has independently checked evidence. -/
structure Certificate where
  /-- The original complete source message and its exact canonical words. -/
  message : SpongeWords.Certificate
  /-- The complete optional carried state agrees with its source keyword. -/
  initial : SpongeInitial.Certificate
  /-- Each actual block retains all twenty-five exact lane equalities. -/
  lanes : Nat → Fin 25 → EqualityProof
  /-- Every visible source output retains its exact physical result address. -/
  output : Nat → EqualityProof

/-- The state before a block is zero or the exact physical output of its predecessor. -/
def previous (initial : SpongeInitial.Certificate) (bindings : Array PermutationTrace.Binding) (block : Fin bindings.size) (lane : Fin 25) : Term :=
  if first : block.val = 0 then SpongeInitial.lane initial lane
  else
    let prior := bindings[block.val - 1]'(by omega)
    SpongeLanes.physical prior.outputOdd (fun i => .local (prior.output * gpow i.val)) lane

/-- Each rate lane absorbs exactly its source byte stream, while capacity lanes retain the full previous state. -/
def expected (finalize : Bool) (messageInitial : SpongeInitial.Certificate) (bindings : Array PermutationTrace.Binding) (message : SpongeWords.Certificate)
    (block : Fin bindings.size) (lane : Fin 25) : Term :=
  if lane.val < 17 then .add (previous messageInitial bindings block lane)
    (SpongeLanes.message finalize message.count message.terms (17 * block.val + lane.val))
  else previous messageInitial bindings block lane

/-- Complete source hashing checks all actual permutations, every original source word and the full visible output. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (message out : Expr) (state : Option Expr) (finalize : Bool)
    (bindings : Array PermutationTrace.Binding) (certificate : Certificate) : Option Nat := do
  guard (SpongeWords.check ast map premises message certificate.message)
  guard (SpongeInitial.check ast map premises state certificate.initial)
  guard (bindings.size = SpongeStream.blocks finalize certificate.message.count)
  guard ((List.finRange bindings.size).all fun b => (List.finRange 25).all fun i =>
    let actual := bindings[b]
    checkTermEq premises (SpongeLanes.physical actual.inputOdd
      (Duplex.inputTerms actual.message actual.tail actual.boundary actual.capacity) i)
      (expected finalize certificate.initial bindings certificate.message b i) (certificate.lanes b.val i))
  let last ← bindings[bindings.size - 1]?
  guard (!last.outputOdd)
  let outputSize ← SourceWords.size ast map out
  guard (outputSize = 2 ∨ outputSize = 13)
  let actual ← SourceSuffix.check ast map premises out outputSize
    (fun i => .local (last.output * gpow i.val)) (fun i => certificate.output i.val)
  guard (actual = outputSize)
  pure outputSize

/-- Complete checked sponge lowerings reconstruct the original source intrinsic over the same committed image. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (message out : Expr) (state : Option Expr) (finalize : Bool)
    (bindings : Array PermutationTrace.Binding) (certificate : Certificate) (outputSize : Nat)
    (checked : check ast map premises message out state finalize bindings certificate = some outputSize)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (permutations : ∀ b ∈ bindings.toList, b.Holds read fp) :
    ∃ values, Args ast read env (SpongeCall.arguments message out state finalize) values ∧ KeccakCall read "keccak_cells" values := by
  unfold check at checked
  obtain ⟨messageChecked, tailCheck⟩ := guard_some checked
  obtain ⟨initialChecked, tailCheck⟩ := guard_some tailCheck
  obtain ⟨count, tailCheck⟩ := guard_some tailCheck
  obtain ⟨laneChecks, tailCheck⟩ := guard_some tailCheck
  obtain ⟨last, selectedLast, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨evenLast, tailCheck⟩ := guard_some tailCheck
  obtain ⟨n, _, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨width, tailCheck⟩ := guard_some tailCheck
  obtain ⟨actual, outChecked, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨sameSize, same⟩ := guard_some tailCheck
  cases same
  subst actual
  obtain ⟨messageValue, cells, messageEval, messageWords, messageReads, canonical⟩ :=
    SpongeWords.sound ast map premises message certificate.message messageChecked read fp env represented valid
  obtain ⟨initial, initialSource, initialLanes⟩ := SpongeInitial.sound ast map premises state certificate.initial
    initialChecked read fp env represented valid
  have nonempty : 0 < certificate.message.count :=
    ScalarMessage.positive ast map premises message certificate.message.count certificate.message.terms
      certificate.message.words (by
        have shape := messageChecked
        simp only [SpongeWords.check, Bool.and_eq_true] at shape
        exact shape.1)
  have positive : 0 < bindings.size := by
    cases finalize <;> simp only [SpongeStream.blocks, Bool.false_eq_true, ↓reduceIte] at count <;> omega
  let final : Fin bindings.size := ⟨bindings.size - 1, by omega⟩
  have lastSame : last = bindings[final] := by
    rw [Array.getElem?_eq_getElem final.isLt] at selectedLast
    exact Option.some.inj selectedLast.symm
  subst last
  have finalEven : (bindings[final]).outputOdd = false := by
    simpa only [Bool.not_eq_true'] using evenLast
  have witnesses : ∀ b : Fin bindings.size, ∃ inputs outputs,
      (∀ i, (Duplex.inputTerms (bindings[b]).message (bindings[b]).tail (bindings[b]).boundary (bindings[b]).capacity i).eval read fp = some (inputs i)) ∧
      (∀ i, read (fp * ((bindings[b]).output * gpow i.val)) = some (outputs i)) ∧
      KeccakCells (bindings[b]).inputOdd (bindings[b]).outputOdd inputs outputs := by
    intro b
    exact permutations bindings[b] (List.mem_iff_getElem.mpr ⟨b.val, by simpa only [Array.length_toList] using b.isLt, by simp only [Array.getElem_toList]; rfl⟩)
  choose inputs outputs inputReads outputReads relations using witnesses
  have previousEval : ∀ b i, (previous certificate.initial bindings b i).eval read fp =
      some (SpongeLanes.value (SpongeChain.previous bindings.size initial (fun b => (bindings[b]).outputOdd) outputs b i)) := by
    intro b i
    unfold previous SpongeChain.previous
    split
    · exact initialLanes i
    · let prior : Fin bindings.size := ⟨b.val - 1, by omega⟩
      have priorReads : ∀ j : Fin 13, (Term.local ((bindings[prior]).output * gpow j.val)).eval read fp = some (outputs prior j) := by
        intro j
        exact outputReads prior j
      exact SpongeLanes.physical_sound (bindings[prior]).outputOdd _ (outputs prior) read fp priorReads i
  have absorbed : ∀ b i, cellsToState (bindings[b]).inputOdd (inputs b) i =
      if i.val < 17 then SpongeChain.previous bindings.size initial (fun b => (bindings[b]).outputOdd) outputs b i ^^^
        messageLane (SpongeStream.bytes finalize (List.ofFn cells)) (136 * b.val + 8 * i.val)
      else SpongeChain.previous bindings.size initial (fun b => (bindings[b]).outputOdd) outputs b i := by
    intro b i
    have accepted := List.all_eq_true.mp (List.all_eq_true.mp laneChecks b (List.mem_finRange b)) i (List.mem_finRange i)
    apply SpongeLanes.equality_sound premises _ _ (certificate.lanes b.val i) accepted read fp valid
      _ _ (SpongeLanes.physical_sound _ _ _ read fp (inputReads b) i)
    unfold expected
    split
    · rename_i rate
      have messageEval := SpongeLanes.message_sound finalize certificate.message.count certificate.message.terms cells
        read fp messageReads (17 * b.val + i.val) (by have := b.isLt; omega)
      have offset : 8 * (17 * b.val + i.val) = 136 * b.val + 8 * i.val := by omega
      rw [offset] at messageEval
      change ((previous certificate.initial bindings b i).eval read fp >>= fun a =>
        (SpongeLanes.message finalize certificate.message.count certificate.message.terms (17 * b.val + i.val)).eval read fp >>= fun c =>
          some (a + c)) = _
      rw [previousEval, messageEval]
      exact congrArg some (SpongeLanes.value_xor _ _).symm
    · exact previousEval b i
  have chain := SpongeChain.sound (SpongeStream.bytes finalize (List.ofFn cells)) bindings.size initial
    (fun b => (bindings[b]).inputOdd) (fun b => (bindings[b]).outputOdd) inputs outputs relations absorbed final
  have finalState : outputs final = sponge (List.ofFn cells) (SpongeStream.length finalize certificate.message.count) initial := by
    have source : sponge (List.ofFn cells) (SpongeStream.length finalize certificate.message.count) initial =
        stateToCells false (spongeBlocks (SpongeStream.bytes finalize (List.ofFn cells)) (final.val + 1) 0 initial) := by
      have equation := SpongeStream.sponge_eq finalize (List.ofFn cells) initial
      simp only [List.length_ofFn] at equation
      rw [equation]
      congr 2
      dsimp only [final, Fin.val_mk]
      omega
    rw [source, ← chain, ← finalEven]
    have packed := funext (relations final).2
    conv_lhs => rw [packed]
    rw [packed, cellsToState_stateToCells]
  obtain ⟨outValue, outEval, outShape, _, outReads⟩ := SourceSuffix.sound ast map premises out outputSize _ _ _ outChecked
    read fp env represented valid (fun i => outputs final ⟨i.val, by omega⟩) (fun i => outputReads final ⟨i.val, by omega⟩)
  have sourceOutput : Output read outValue (outputs final) := Duplex.output_sound read outValue outputSize _ width outShape (by
    simpa only [Nat.sub_self, Nat.zero_add] using outReads)
  apply SpongeCall.sound ast read env message out state finalize initial initialSource messageValue outValue (List.ofFn cells)
    messageEval outEval messageWords
  · intro empty
    have length := congrArg List.length empty
    simp only [List.length_ofFn, List.length_nil] at length
    omega
  · intro x member
    obtain ⟨i, same⟩ := List.mem_ofFn.mp member
    exact same ▸ canonical i
  · change Output read outValue (sponge (List.ofFn cells) (SpongeStream.length finalize (List.ofFn cells).length) initial)
    rw [List.length_ofFn, ← finalState]
    exact sourceOutput

end LeanVmSecurity.Recursion.Translation.Dsl.WholeSponge

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Execute
public import LeanVmSecurity.Arithmetization.Soundness
public import Mathlib.Data.List.Sort

/-! Executable certificates for generated witnesses, checked against the existing arithmetization relation. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Injective natural-word encoding of a typed bus message. -/
def messageKey {M : TypeMap} [ProvableType M] (message : M K) : List Nat :=
  (toElements message).toList.map fun word => word.toBitVec.toNat

/-- Polynomial-basis word keys retain every message coordinate. -/
theorem messageKey_injective {M : TypeMap} [ProvableType M] :
    Function.Injective (messageKey (M := M)) := by
  intro a b h
  have word_inj : Function.Injective (fun word : K => word.toBitVec.toNat) := by
    intro x y h
    exact BF64.toBitVec_injective (BitVec.eq_of_toNat_eq h)
  have he : toElements a = toElements b := Vector.toList_inj.mp ((List.map_inj_right word_inj).mp h)
  simpa only [ProvableType.fromElements_toElements] using congrArg (fromElements (M := M)) he

/-- Canonical sorted keys preserve natural multiplicities, including duplicate messages. -/
def sortedKeys {M : TypeMap} [ProvableType M] (messages : List (M K)) : List (List Nat) :=
  (messages.map messageKey).mergeSort (fun a b => compare a b != .gt)

/-- Equality of sorted message keys proves exact bus multiset balance. -/
theorem balanced_of_sortedKeys {M : TypeMap} [ProvableType M]
    (messages : ChannelMessages (M K))
    (h : sortedKeys messages.pushes = sortedKeys messages.pulls) : BalancedPair messages := by
  apply (List.map_perm_map_iff messageKey_injective).mp
  have left : (sortedKeys messages.pushes).Perm (messages.pushes.map messageKey) :=
    List.mergeSort_perm _ _
  have right : (sortedKeys messages.pulls).Perm (messages.pulls.map messageKey) :=
    List.mergeSort_perm _ _
  exact left.symm.trans ((List.Perm.of_eq h).trans right)

/-- The six instruction components contain no lookup operations beyond their explicit buses. -/
theorem opcode_lookups_nil (op : Opcode) : (opcodeOperations op).lookups = [] := by
  cases op <;> simp only [opcodeOperations, operationsOf, xorTable, mulTable, setTable,
    derefTable, jumpTable, keccakTable, instructionStep, memRead, bytecodeRead, circuit_norm]

/-- The computable shape and residual check for one generated row. -/
def rowCheck {prog : Program} (w : Witness prog) (op : Opcode) (row : Array K) : Bool :=
  decide (row.size = opcodeWidth op) &&
    (opcodeOperations op).constraints.all (fun e => decide (w.environment op row e = 0))

/-- A successful row check supplies all row-local AIR constraints. -/
theorem rowCheck_sound {prog : Program} (w : Witness prog) (op : Opcode) (row : Array K)
    (h : rowCheck w op row = true) :
    row.size = opcodeWidth op ∧ (opcodeOperations op).ConstraintsHold (w.environment op row) := by
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hs, ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp hc) e he)
  · rw [opcode_lookups_nil]
    exact List.forall_mem_nil _

/-- Finite executable Keccak semantics, with equality checked over the twenty-five lanes. -/
def keccakCheck {prog : Program} (w : Witness prog) (row : Array K) : Bool :=
  let r := valueFromOffset KeccakRow 0 (w.environment .keccak row)
  (List.finRange 25).all (fun i => decide
    (keccakLaneState r.middle i = keccakMiddle (keccakLaneState r.input) i)) &&
  (List.finRange 25).all (fun i => decide
    (keccakLaneState r.output i = keccakState (keccakLaneState r.input) i))

/-- Successful finite Keccak checks imply the specification's two state equalities. -/
theorem keccakCheck_sound {prog : Program} (w : Witness prog) (row : Array K)
    (h : keccakCheck w row = true) :
    KeccakRelation (valueFromOffset KeccakRow 0 (w.environment .keccak row)) := by
  obtain ⟨hm, ho⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · funext i
    exact of_decide_eq_true ((List.all_eq_true.mp hm) i (List.mem_finRange i))
  · funext i
    exact of_decide_eq_true ((List.all_eq_true.mp ho) i (List.mem_finRange i))

/-- A generated witness paired with the exact arithmetization certificate required by extraction. -/
structure Certified (prog : Program) (input : PublicInput) where
  /-- The generated memory, rows and finalization counts. -/
  witness : Witness prog
  /-- All completeness-side obligations of the existing protocol model. -/
  satisfied : SatisfiedBy prog input witness

/-- A certified generated witness supplies the existing execution-recovery theorem's hypotheses. -/
theorem Certified.execution {prog : Program} {input : PublicInput}
    (result : Certified prog input) (wellFormed : WellFormedBytecode prog) :
    ∃ trace : Trace prog, ValidExecution prog input trace ∧ AssignmentRepresents result.witness trace :=
  constraints_to_execution wellFormed result.satisfied

/-- Decode one channel from a shared evaluation of the instruction interactions. -/
def messagesFrom {Message : TypeMap} [ProvableType Message] (interactions : List (Interaction K))
    (channel : Channel K Message) (direction : Channel.Direction) : List (Message K) :=
  (interactions.filter fun i => i.channel.name = channel.name ∧ i.direction = direction).map interactionMessage

/-- Build boundary messages with one shared consecutive-address table instead of per-cell exponentiation. -/
def cachedBus {prog : Program} (w : Witness prog) : Bus :=
  let interactions := w.interactions
  let addresses := powerTable (2 ^ (imageOf w.data).1)
  let memoryMessage := fun i : Fin (2 ^ (imageOf w.data).1) =>
    (⟨addresses[i.val]?.getD 0, 1, #v[((imageOf w.data).2 i).limb 0,
      ((imageOf w.data).2 i).limb 1, ((imageOf w.data).2 i).limb 2]⟩ : MemMsg K)
  { state := ⟨Regs.initial :: messagesFrom interactions StatePush .push,
        Regs.final prog :: messagesFrom interactions StatePull .pull⟩
    memory := ⟨(List.ofFn memoryMessage) ++ messagesFrom interactions MemPush .push,
      messagesFrom interactions MemPull .pull ++ List.ofFn (fun i => {memoryMessage i with count := w.memoryFinalize i})⟩
    bytecode := ⟨(List.ofFn fun i => (⟨gpow i, 1, (entry (prog.code i))[0],
        .ofFn fun j => (entry (prog.code i))[j.val + 1]⟩ : BytecodeMsg K)) ++
      messagesFrom interactions BytecodePush .push,
      messagesFrom interactions BytecodePull .pull ++ (List.ofFn fun i => (⟨gpow i, w.bytecodeFinalize i,
        (entry (prog.code i))[0], .ofFn fun j => (entry (prog.code i))[j.val + 1]⟩ : BytecodeMsg K))⟩ }

/-- Cached boundary messages equal the protocol's exact natural-multiplicity bus. -/
theorem cachedBus_eq {prog : Program} (w : Witness prog) : cachedBus w = w.bus := by
  simp only [cachedBus, messagesFrom, Witness.bus, Witness.messages, powerTable_get]

/-- Check a finite generated witness and return its kernel-checked arithmetization certificate. -/
def certify (prog : Program) (input : PublicInput) (w : Witness prog) :
    Except Error (Certified prog input) := do
  if hsize : minLogMem ≤ (imageOf w.data).1 ∧ (imageOf w.data).1 ≤ maxLogMem then
    if hshape : (memRows w.data).size = 2 ^ (imageOf w.data).1 then
      if hrows : opcodes.all (fun op => (w.rows op).all (rowCheck w op)) = true then
        if hheights : opcodes.all (fun op => decide ((w.rows op).length ≤ 2 ^ maxLogRows)) = true then
          let bus := cachedBus w
          if hstate : sortedKeys bus.state.pushes = sortedKeys bus.state.pulls then
            if hmemory : sortedKeys bus.memory.pushes = sortedKeys bus.memory.pulls then
              if hbytecode : sortedKeys bus.bytecode.pushes = sortedKeys bus.bytecode.pulls then
                if hcounts : (w.messages MemPull .pull).all (fun m => decide (m.count ≠ 0)) &&
                    (w.messages BytecodePull .pull).all (fun m => decide (m.count ≠ 0)) then
                  if hkeccak : (w.rows .keccak).all (keccakCheck w) = true then
                    let i0 : Fin (2 ^ (imageOf w.data).1) := ⟨0, Nat.two_pow_pos _⟩
                    let i1 : Fin (2 ^ (imageOf w.data).1) := ⟨1, by
                      have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hsize.1
                      change 2 ^ 16 ≤ 2 ^ (imageOf w.data).1 at this
                      omega⟩
                    if hboundary : (imageOf w.data).2 i0 = input.word0 ∧
                        (imageOf w.data).2 i1 = input.word1 then
                      have all_ops : ∀ op, op ∈ opcodes := by intro op; cases op <;> simp [opcodes]
                      have heights : ∀ op, (w.rows op).length ≤ 2 ^ maxLogRows := fun op =>
                        of_decide_eq_true ((List.all_eq_true.mp hheights) op (all_ops op))
                      have cap := (instance_read_cap w heights).2
                      return ⟨w, {
                        constraints := fun op row hr => rowCheck_sound w op row
                          ((List.all_eq_true.mp ((List.all_eq_true.mp hrows) op (all_ops op))) row hr)
                        balanced := by
                          rw [← cachedBus_eq w]
                          exact ⟨balanced_of_sortedKeys _ hstate,
                            balanced_of_sortedKeys _ hmemory, balanced_of_sortedKeys _ hbytecode⟩
                        counts := ⟨fun m hm => of_decide_eq_true
                            ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcounts).1) m hm),
                          fun m hm => of_decide_eq_true
                            ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcounts).2) m hm)⟩
                        caps := ⟨hsize, ⟨hshape⟩, heights, cap⟩
                        keccak := fun row hr => keccakCheck_sound w row ((List.all_eq_true.mp hkeccak) row hr)
                        boundary := ⟨hsize.1, hsize.2, by
                          rw [MemImage.read_gpow (by have := hsize.2; change _ ≤ 32 at this; omega) _ i0]
                          exact congrArg some hboundary.1, by
                          rw [MemImage.read_gpow (by have := hsize.2; change _ ≤ 32 at this; omega) _ i1]
                          exact congrArg some hboundary.2⟩ }⟩
                    else throw .certificate
                  else throw .certificate
                else throw .certificate
              else throw .certificate
            else throw .certificate
          else throw .certificate
        else throw .shape
      else throw .certificate
    else throw .shape
  else throw .shape

/-- Execute and construct the six tables, with an explicit certificate on every successful return. -/
def generate (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) :
    Except Error (Certified code.program input) := do
  let machine ← execute code input memoryLog fuel
  certify code.program input (machine.witness code.program)

end LeanVmSecurity.Prover

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.InstructionEffect
public import LeanVmSecurity.Prover.AccessSemantics
public import LeanVmSecurity.Arithmetization.Tables.Keccak

/-! Instruction relations in arbitrary extending assignments of write-once memory. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Three checked operand resolutions expose their scalar left-to-right order. -/
theorem resolveAll_three (memory : Memory) (a b c : K) :
    resolveAll memory #[a, b, c] = (do
      let ia ← memory.resolve a
      let ib ← memory.resolve b
      let ic ← memory.resolve c
      pure #[ia, ib, ic]) := by
  simp only [resolveAll, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, Functor.map, Except.map]
  cases memory.resolve a <;> cases memory.resolve b <;> cases memory.resolve c <;> rfl

/-- Two checked operand reads expose their scalar left-to-right order. -/
theorem readAll_two (memory : Memory) (a b : Nat) :
    readAll memory #[a, b] = (do
      let va ← memory.read a
      let vb ← memory.read b
      pure #[va, vb]) := by
  simp only [readAll, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, Functor.map, Except.map]
  cases memory.read a <;> cases memory.read b <;> rfl

/-- Three checked operand reads expose their scalar left-to-right order. -/
theorem readAll_three (memory : Memory) (a b c : Nat) :
    readAll memory #[a, b, c] = (do
      let va ← memory.read a
      let vb ← memory.read b
      let vc ← memory.read c
      pure #[va, vb, vc]) := by
  simp only [readAll, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, Functor.map, Except.map]
  cases memory.read a <;> cases memory.read b <;> cases memory.read c <;> rfl

/-- Arithmetic's resolved input prefix is exactly its first two cell indices. -/
theorem extract_arithmetic (a b c : Nat) : (#[a, b, c] : Array Nat).extract 0 2 = #[a, b] := rfl

/-- A successful arithmetic instruction satisfies its ISA relation in every final model. -/
theorem performArithmetic_semantics (memory result : Memory) (r next : Regs K) (isXor : Bool)
    (a b c : K) (cells : Array Nat)
    (success : performArithmetic memory r isXor a b c = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r
      (if isXor then .xor a b c else .mulNative a b c) = some next ∧
      cells.map gpow = #[r.fp * a, r.fp * b, r.fp * c] := by
  rw [performArithmetic_preparation, resolveAll_three] at success
  simp only [bind_assoc, pure_bind] at success
  obtain ⟨ia, ra, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨ib, rb, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨ic, rc, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨prepared, preparation, rest⟩ := (except_bind_ok _ _ _).mp rest
  rw [extract_arithmetic, readAll_two] at rest
  simp only [bind_assoc, pure_bind] at rest
  obtain ⟨va, readA, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨vb, readB, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
  change Except.ok (last, #[ia, ib, ic], r.next) = Except.ok (result, cells, next) at rest
  cases rest
  have before := (prepared.write_models result ic _ written _ model).1
  have av : read (r.fp * a) = va := by
    rw [(memory.resolve_sound _ ia ra).1]
    exact prepared.read_models ia va readA _ before
  have bv : read (r.fp * b) = vb := by
    rw [(memory.resolve_sound _ ib rb).1]
    exact prepared.read_models ib vb readB _ before
  have cv := (prepared.write_models result ic _ written _ model).2
  have output : read (r.fp * c) = if isXor then va + vb else va * vb := by
    rw [(memory.resolve_sound _ ic rc).1]
    exact cv
  constructor
  · cases isXor <;> simp only [Bool.false_eq_true, ↓reduceIte, executeWith, av, bv, output,
      Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff, Option.pure_def, and_self]
  · simpa only [List.map_toArray, List.map_cons, List.map_nil] using
      congrArg (fun addresses : List K => addresses.toArray)
        (show [gpow ia, gpow ib, gpow ic] = [r.fp * a, r.fp * b, r.fp * c] from by
          rw [← (memory.resolve_sound _ ia ra).1, ← (memory.resolve_sound _ ib rb).1,
            ← (memory.resolve_sound _ ic rc).1])

/-- A successful SET fixes the named constant in every final assignment. -/
theorem performSet_semantics (memory result : Memory) (r next : Regs K) (o : K) (value : E)
    (cells : Array Nat) (success : perform memory r (.setConstant o value) = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r (.setConstant o value) = some next ∧
      cells.map gpow = #[r.fp * o] := by
  obtain ⟨i, resolved, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
  change Except.ok (last, #[i], r.next) = Except.ok (result, cells, next) at rest
  cases rest
  have valueEq := memory.write_realizes result read model _ i value resolved written
  constructor
  · simp only [executeWith, valueEq, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      Option.pure_def, and_self]
  · simpa only [List.map_toArray, List.map_cons, List.map_nil] using
      congrArg (fun word => #[word]) (memory.resolve_sound _ i resolved).1.symm

/-- A successful DEREF enforces its selected store relation, including deferred and aliased cells. -/
theorem performDeref_semantics (memory result : Memory) (r next : Regs K)
    (o1 o2 o3 : K) (mode : DerefMode) (cells : Array Nat)
    (success : perform memory r (.deref o1 o2 o3 mode) = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r (.deref o1 o2 o3 mode) = some next ∧
      cells.map gpow = #[r.fp * o1, (read (r.fp * o1)).limb 0 * o2, r.fp * o3] := by
  have before := (perform_effect memory result r next (.deref o1 o2 o3 mode) cells success).models _ model
  obtain ⟨a1, ra, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨word, readA, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨pointer, admitted, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨a2, rb, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨a3, rc, rest⟩ := (except_bind_ok _ _ _).mp rest
  have pointerEq := memory.read_realizes read before _ a1 word ra readA
  obtain ⟨base, low⟩ := requireK_sound word pointer admitted
  have finish : ∃ written,
      (match mode with
      | .cell => memory.equate a2 a3
      | .pc => memory.write a2 (ofK (g ^ 2 * r.pc))
      | .fp => memory.write a2 (ofK r.fp)) = .ok written ∧
      (written, #[a1, a2, a3], r.next) = (result, cells, next) := by
    cases mode <;> dsimp only at rest ⊢
    all_goals obtain ⟨written, hw, rest⟩ := (except_bind_ok _ _ _).mp rest
    all_goals exact ⟨written, hw, Except.ok.inj rest⟩
  obtain ⟨written, hw, output⟩ := finish
  have wm : written = result := congrArg Prod.fst output
  subst written
  have indices : #[a1, a2, a3] = cells := congrArg (fun x => x.2.1) output
  have registers : r.next = next := congrArg (fun x => x.2.2) output
  have stored : read (pointer * o2) = derefSource mode r (read (r.fp * o3)) := by
    rw [(memory.resolve_sound _ a2 rb).1]
    cases mode with
    | cell =>
      rw [(memory.resolve_sound _ a3 rc).1]
      exact (memory.equate_models result a2 a3 hw _ model).2
    | pc => exact (memory.write_models result a2 _ hw _ model).2
    | fp => exact (memory.write_models result a2 _ hw _ model).2
  constructor
  · rw [← registers]
    simp only [executeWith, pointerEq, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      base, ← low, stored, Option.pure_def, and_self]
  · rw [← indices]
    simp only [List.map_toArray, List.map_cons, List.map_nil, pointerEq, ← low,
      ← (memory.resolve_sound _ a1 ra).1, ← (memory.resolve_sound _ a2 rb).1,
      ← (memory.resolve_sound _ a3 rc).1]

/-- Three base-word admissions expose their scalar left-to-right order. -/
theorem requireK_three (a b c : E) :
    (#[a, b, c].mapM requireK) = (do
      let va ← requireK a
      let vb ← requireK b
      let vc ← requireK c
      pure #[va, vb, vc]) := by
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, Functor.map, Except.map]
  cases requireK a <;> cases requireK b <;> cases requireK c <;> rfl

/-- A base-field word is zero exactly when its low limb is zero. -/
theorem base_zero_iff (value : E) (base : IsInK value) : value = 0 ↔ value.limb 0 = 0 := by
  have equal := ofLimbs_of_isInK base
  have zero : E.ofLimbs (value.limb 0) 0 0 = 0 ↔ value.limb 0 = 0 := by
    rw [ofLimbs_eq_zero_iff]
  exact (congrArg (fun word => word = 0) equal).symm ▸ zero

/-- A successful JUMP checks all three base words and computes its exact branch in every final assignment. -/
theorem performJump_semantics (memory result : Memory) (r next : Regs K)
    (oc od of : K) (cells : Array Nat)
    (success : perform memory r (.jump oc od of) = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r (.jump oc od of) = some next ∧
      cells.map gpow = #[r.fp * oc, r.fp * od, r.fp * of] := by
  simp only [perform] at success
  rw [resolveAll_three] at success
  simp only [bind_assoc, pure_bind] at success
  obtain ⟨ia, ra, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨ib, rb, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨ic, rc, rest⟩ := (except_bind_ok _ _ _).mp rest
  rw [readAll_three] at rest
  simp only [bind_assoc, pure_bind] at rest
  obtain ⟨va, readA, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨vb, readB, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨vc, readC, rest⟩ := (except_bind_ok _ _ _).mp rest
  rw [requireK_three] at rest
  simp only [bind_assoc, pure_bind] at rest
  obtain ⟨wa, admitA, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨wb, admitB, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨wc, admitC, rest⟩ := (except_bind_ok _ _ _).mp rest
  change Except.ok (memory, #[ia, ib, ic], if wa = 0 then r.next else ⟨wb, wc⟩) =
    Except.ok (result, cells, next) at rest
  cases rest
  obtain ⟨baseA, lowA⟩ := requireK_sound va wa admitA
  obtain ⟨baseB, lowB⟩ := requireK_sound vb wb admitB
  obtain ⟨baseC, lowC⟩ := requireK_sound vc wc admitC
  have av := memory.read_realizes read model _ ia va ra readA
  have bv := memory.read_realizes read model _ ib vb rb readB
  have cv := memory.read_realizes read model _ ic vc rc readC
  constructor
  · simp only [executeWith, av, bv, cv, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, baseA, baseB, baseC, and_self, Option.pure_def,
      base_zero_iff va baseA, lowA, lowB, lowC]
  · simp only [List.map_toArray, List.map_cons, List.map_nil,
      ← (memory.resolve_sound _ ia ra).1, ← (memory.resolve_sound _ ib rb).1,
      ← (memory.resolve_sound _ ic rc).1]

/-- The thirteen Keccak input addresses in logical cell order. -/
def keccakAddresses (fp : K) (om : Fin 4 → K) (tail b8 cap : K) : Array K :=
  Array.ofFn fun c : Fin 13 =>
    if h : c.val < 4 then fp * om ⟨c.val, h⟩
    else if c.val < 8 then gpow (c.val - 4) * fp * tail
    else if c.val = 8 then fp * b8
    else gpow (c.val - 9) * fp * cap

/-- Total Keccak input reads select exactly the thirteen ordered input addresses. -/
theorem keccakAddresses_read (read : K → E) (fp : K) (om : Fin 4 → K) (tail b8 cap : K) :
    readKeccakInputs (fun address => some (read address)) fp om tail b8 cap =
      some (fun c : Fin 13 => read ((keccakAddresses fp om tail b8 cap)[c.val]'(by simp [keccakAddresses]))) := by
  let row : KeccakRow K := ⟨0, fp, Vector.ofFn om, tail, b8, cap, 0, 0, 0, 0,
    default, default, default, default⟩
  have reads := (readKeccakInputs_eq_some_iff (fun address => some (read address)) row
    (fun c => read ((keccakAddresses fp om tail b8 cap)[c.val]'(by simp [keccakAddresses])))).mpr
    (fun c => by simp only [row, keccakInputAddress, keccakAddresses,
      Array.getElem_ofFn, Vector.getElem_ofFn])
  simpa only [row, Vector.getElem_ofFn] using reads

set_option maxHeartbeats 1200000 in
/-- A successful Keccak instruction checks its input cells and enforces all thirteen output cells. -/
theorem performKeccak_semantics (memory result : Memory) (r next : Regs K)
    (om : Fin 4 → K) (tail b8 cap out : K) (oddIn oddOut : Bool) (cells : Array Nat)
    (success : perform memory r (.keccak om tail b8 cap out oddIn oddOut) = .ok (result, cells, next))
    (read : K → E) (model : result.Models (fun i => read (gpow i))) :
    executeWith (fun address => some (read address)) r (.keccak om tail b8 cap out oddIn oddOut) = some next ∧
      cells.map gpow = keccakAddresses r.fp om tail b8 cap ++
        Array.ofFn (fun c : Fin 13 => gpow c.val * r.fp * out) := by
  simp only [perform] at success
  obtain ⟨inputs, resolvedInputs, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨words, readInputs, rest⟩ := (except_bind_ok _ _ _).mp rest
  split at rest
  · cases rest
  · next accepted =>
    obtain ⟨outputs, resolvedOutputs, rest⟩ := (except_bind_ok _ _ _).mp rest
    obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
    change Except.ok (last, inputs ++ outputs, r.next) = Except.ok (result, cells, next) at rest
    cases rest
    let input : Fin 13 → E := fun c => words[c.val]!
    let output := stateToCells oddOut (keccakState (cellsToState oddIn input))
    obtain ⟨before, stores⟩ := writesForIn_models (List.finRange 13)
      (fun c => outputs[c.val]!) output memory result written _ model
    have wordsEq : words = (keccakAddresses r.fp om tail b8 cap).map read :=
      readAll_resolved memory _ inputs words resolvedInputs readInputs read before
    have inputReads : readKeccakInputs (fun address => some (read address)) r.fp om tail b8 cap = some input := by
      rw [keccakAddresses_read]
      congr 1
      funext c
      have inside : c.val < ((keccakAddresses r.fp om tail b8 cap).map read).size := by
        simp only [Array.size_map, keccakAddresses, Array.size_ofFn]
        exact c.isLt
      simp only [input, wordsEq, getElem!_pos ((keccakAddresses r.fp om tail b8 cap).map read) c.val inside, Array.getElem_map]

    have outputAddresses := (resolveAll_sound memory _ outputs resolvedOutputs).1
    have outputSize : outputs.size = 13 := by
      have sizes := congrArg Array.size outputAddresses
      simpa only [Array.size_map, Array.size_ofFn] using sizes
    have outputReads : readCells (fun address => some (read address)) r.fp out 13 = some output := by
      apply (readCells_eq_some_iff _ _ _ _ _).mpr
      intro c
      have equal := congrArg (fun addresses : Array K => addresses[c.val]!) outputAddresses
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem (show c.val < outputs.size by rw [outputSize]; exact c.isLt),
        Array.getElem?_ofFn, c.isLt, ↓reduceDIte, Option.map_some, Option.getD_some] at equal
      have store := stores c (List.mem_finRange c)
      rw [← equal]
      exact congrArg some (by simpa only [getElem!_pos outputs c.val (by rw [outputSize]; exact c.isLt)] using store)
    have canonical : ∀ c, IsCanonical128 (input c) := by
      have all : words.all (fun value => decide (IsCanonical128 value)) = true := by
        simpa only [Bool.not_eq_true, Bool.not_eq_false'] using accepted
      intro c
      have size : words.size = 13 := by rw [wordsEq]; simp only [keccakAddresses, Array.size_map, Array.size_ofFn]
      have inside : c.val < words.size := by rw [size]; exact c.isLt
      have checked := (Array.all_eq_true.mp all) c.val inside
      simpa only [input, getElem!_pos words c.val inside] using of_decide_eq_true checked

    constructor
    · simp only [executeWith, inputReads, outputReads, Option.bind_eq_bind, Option.bind_some,
        guard_bind_eq_some_iff, Option.pure_def]
      exact ⟨⟨canonical, fun _ => rfl⟩, trivial⟩
    · rw [Array.map_append, (resolveAll_sound memory _ inputs resolvedInputs).1, outputAddresses]
      rfl

end LeanVmSecurity.Prover

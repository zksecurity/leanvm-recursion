/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Preconditions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBoundSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SyntaxEquality
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteTable

/-! Untrusted contract assumptions are explicit exact equations and require complete caller derivations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PreconditionSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A readable product retains each exact pointer factor when its complementary factor has checked group order. -/
def groupFactor (premises : List Equation) (index : DerivationIndex) (target : Term) :
    Nat → Term → EqualityProof → EqualityProof → Option EqualityProof
  | 0, _, _, _ => none
  | fuel + 1, value, defined, power => do
    if value == target then return power
    if let some same := Derive.equalityIndexed premises index target value then
      return .trans (.pow same (2 ^ 64 - 1)) power
    let .mul a b := value | none
    let first := EqualityProof.operand 0 defined
    let second := EqualityProof.operand 1 defined
    let exponent := 2 ^ 64 - 1
    let expanded := EqualityProof.trans (.symm (.mulPow first second exponent)) power
    if let some complement := Derive.equalityIndexed premises index (.pow b exponent) (.constant 1) then
      let only := EqualityProof.pow first exponent
      let recovered := EqualityProof.trans (.symm (.mulOne only))
        (.trans (.mul only (.symm complement)) expanded)
      if let some found := groupFactor premises index target fuel a first recovered then return found
    if let some complement := Derive.equalityIndexed premises index (.pow a exponent) (.constant 1) then
      let only := EqualityProof.pow second exponent
      let recovered := EqualityProof.trans (.symm (.mulOne only))
        (.trans (.mul only (.symm complement))
          (.trans (.mulComm only (.pow first exponent)) expanded))
      groupFactor premises index target fuel b second recovered
    else none

/-- Pointer-group recovery expands only established group equations and independently checks the original endpoints. -/
def group (premises : List Equation) (index : DerivationIndex) (pointer : Term) : Option EqualityProof := do
  if let some direct := Derive.equalityIndexed premises index (.pow pointer (2 ^ 64 - 1)) (.constant 1) then return direct
  [{index with refinedReads := false}, {index with refinedReads := true}].findSome? fun index => do
    let exponent := 2 ^ 64 - 1
    let normalized ← Derive.normalizeClosed {index with aliases := false} 32 8 pointer
    premises.zipIdx.findSome? fun (equation, position) => do
      let .pow source actual := equation.left | none
      guard (actual == exponent && equation.right == .constant 1)
      let value ← Derive.normalizeClosed {index with aliases := false} 32 8 source
      guard ((Derive.subterms value.1).contains normalized.1 ||
        match value.1 with | .mul _ (.constant _) | .mul (.constant _) _ => false | .mul .. => true | _ => false)
      let pointerKey := index.nextReference
      let sourceKey := pointerKey + 1
      let pointerRef := EqualityProof.reference pointerKey
      let sourceRef := EqualityProof.reference sourceKey
      let index := Derive.retainNormal
        (Derive.retainNormal { index with nextReference := sourceKey + 1 } (normalized.1, pointerRef))
        (value.1, sourceRef)
      let established := EqualityProof.trans (.pow (.symm sourceRef) exponent) (.premise position)
      let recovered ← groupFactor premises index normalized.1 16 value.1 (.right sourceRef) established
      let proof := EqualityProof.share pointerKey normalized.2
        (.share sourceKey value.2 (.trans (.pow pointerRef exponent) recovered))
      guard (checkTermEq premises (.pow pointer exponent) (.constant 1) proof)
      pure proof

/-- An exact caller equality or finite exponent certificate must independently prove the complete rebased assumption. -/
def establishedIndexed (premises : List Equation) (index : DerivationIndex) (equation : Equation) : Option Preconditions.Evidence := do
  let left := equation.left
  let right := equation.right
  if right == .constant 0 then
    if let .mul condition (.add (.pow pointer 18446744073709551615) (.constant 1)) := left then
      if let some zero := Derive.equalityIndexed premises index condition (.constant 0) then
        let rest ← index.reflexive (.add (.pow pointer (2 ^ 64 - 1)) (.constant 1))
        let proof := EqualityProof.trans (.mul zero rest) (.zeroMul rest)
        guard (checkTermEq premises left right proof)
        return .equality proof
      if let some membership := group premises index pointer then
        let defined ← index.reflexive condition
        let zero := EqualityProof.trans (.add membership (.constant 1)) (.constantAdd 1 1)
        let proof := EqualityProof.trans (.mul defined zero) (.mulZero defined)
        guard (checkTermEq premises left right proof)
        return .equality proof
  if right == .constant 0 then
    if let some (value, bound) := FiniteRoots.decode left then
      let evidence := Preconditions.Evidence.range value bound (← ExponentBoundSynthesis.candidateIndexed premises index value bound)
      let established ← evidence.check premises
      guard (established.left = left ∧ established.right = right)
      return evidence
  if let .limb value limb := left then
    if let some proof := Derive.equalityIndexed premises index left right then return .equality proof
    if let some proof := premises.zipIdx.findSome? (fun (original, position) => do
        let .limb source coefficient := original.left | none
        guard (coefficient == limb ∧ original.right == right)
        let equality ← Derive.equalityIndexed premises index value source
        pure (EqualityProof.trans (.limb equality limb) (.premise position))) then
      return .equality proof
    let facts := CoefficientFacts.facts premises
    return .coefficients (.equality (← Derive.equality facts left right))
  if let some proof := Derive.equalityIndexed premises index left right then return .equality proof
  let sum ← Derive.equalityIndexed premises index (.add left right) (.constant 0)
  let a ← index.reflexive left
  let b ← index.reflexive right
  let proof := EqualityProof.trans (.symm (.addZero a))
    (.trans (.add a (.symm (.addSelf b)))
      (.trans (.symm (.addAssoc a b b)) (.trans (.add sum b) (.zeroAdd b))))
  guard (checkTermEq premises left right proof)
  pure (.equality proof)

/-- A standalone requirement builds its search index from the complete exact caller premise list. -/
def established (premises : List Equation) (equation : Equation) : Option Preconditions.Evidence :=
  establishedIndexed premises (Derive.searchIndex premises (Derive.defined premises)) equation

/-- Callee assumptions retain the exact rebasing through their independently checked frame. -/
def derive (premises : List Equation) (frame : Term) (equation : Equation) : Option Preconditions.Evidence :=
  established premises ⟨equation.left.inFrame frame, equation.right.inFrame frame⟩

/-- A scalar formal retains its complete original physical expression. -/
def scalar (ast : Ast) (map : FrameMap) (name : String) : Option Term := do
  let .scalar term ← map.encode ast (.var name) | none
  pure term

/-- Column selection bounds retain each structural kappa source and its exact generator adjustment. -/
def columnBounds (ast : Ast) (map : FrameMap) (capacity : Nat) : List Equation := Id.run do
  let some pointer := scalar ast map "kappa_base" | return []
  let some sources := ast.arrays.find? (fun array => array.name == "COL_KAPPA_SRC") | return []
  let some adjustments := ast.arrays.find? (fun array => array.name == "COL_KAPPA_ADJ") | return []
  return (sources.values.zip adjustments.values).eraseDups.map fun (source, adjustment) =>
    let value := Term.mul (.load pointer (gpow source.1)) (.constant (ofK (gpow adjustment.1)))
    ⟨FiniteRoots.term value 0 capacity, .constant 0⟩

/-- Function requirements retain the exact denominator, carried-state canonicality and dispatch-window equations established by callers. -/
def required (ast : Ast) (map : FrameMap) (name : String) : List Equation := Id.run do
  let mut equations := []
  if name == "verify_sig_lean_sphincs" then
    if let some pointer := scalar ast map "byte_bits" then equations := equations ++ ByteTable.equations pointer
  if name == "verify_tables" then
    if let some value := scalar ast map "g_bus_mu" then
      equations := equations ++ [⟨FiniteRoots.term value 0 34, .constant 0⟩]
    if let some pointer := scalar ast map "dims_g" then
      equations := equations ++ [⟨FiniteRoots.term (.load pointer (gpow 0)) 0 33, .constant 0⟩]
  if name == "check_opening_terminal" then equations := equations ++ columnBounds ast map 29
  if name ∈ ["certify_placement", "verify_sub", "verify_tables"] then
    if let some pointer := scalar ast map "g_squares" then equations := equations ++ RankTable.equations pointer
  if name == "log2_ceil_in_the_exponent" then
    if let some pointer := scalar ast map "g_squares" then equations := equations ++ RankTable.squares pointer
  if name ∈ ["child_claim_list_mono_last", "child_claim_list_mono"] then
    if let some term := scalar ast map "region" then equations := equations ++ [AddressPowers.equation term]
  if name == "child_claim_list_digest" then
    if let some pointer := scalar ast map "region" then
      if let some count := scalar ast map "n_g" then
        equations := equations ++ [AddressPowers.whenNonempty pointer count]
  if name ∈ ["claim_list_last", "child_claim_list_last", "child_claim_list_mono_last"] then
    let stateName := if name ∈ ["child_claim_list_mono_last", "child_claim_list_mono", "child_claim_list_digest"] then "rec" else "state"
    if let some pointer := scalar ast map stateName then
      for i in List.range 13 do
        equations := equations ++ [⟨.limb (.load pointer (gpow i)) 2, .constant 0⟩]
  if name ∈ ["child_claim_list_any", "child_claim_list_mono"] then
    if let some rest := scalar ast map "rest" then
      equations := equations ++ [⟨FiniteRoots.term rest 0 17, .constant 0⟩]
  if name == "walk_path" then
    if let some depth := map.integer ast (.var "path_depth") then
      if let some wins := scalar ast map "wins" then
        for i in List.range ((depth + 5) / 6) do
          let width := min 6 (depth - 6 * i)
          equations := equations ++ [⟨FiniteRoots.term (.load wins (gpow i)) 0 (2 ^ width), .constant 0⟩]
  return equations

/-- Decoder postconditions preserve every occurrence's checked windows at the exact published pointer cells. -/
def exported (ast : Ast) (map : FrameMap) (name : String) : List Equation := Id.run do
  let mut equations := []
  if name == "verify_tables" then
    if let some pointer := scalar ast map "dims_g" then
      for i in List.range 6 do
        equations := equations ++ [⟨FiniteRoots.term (.load pointer (gpow (i + 1))) 0 29, .constant 0⟩]
  if name == "list_split" then
    let bigs := Term.local (gpow 3)
    let groups := Term.local (gpow 4)
    let rest := Term.local (gpow 5)
    equations := equations ++ [⟨FiniteRoots.term bigs 0 65536, .constant 0⟩,
      ⟨FiniteRoots.term groups 0 8, .constant 0⟩, ⟨FiniteRoots.term rest 0 17, .constant 0⟩,
      ⟨.mul (.mul (.pow bigs 136) (.pow groups 17)) rest, .local (gpow 2)⟩]
  if name == "certify_placement" then equations := equations ++ columnBounds ast map 34
  if name == "exponent_tables" then
    equations := equations ++ RankTable.equations (.local (gpow 2))
  if name == "assert_canonical" then
    if let some word := scalar ast map "word" then
      equations := [⟨.limb word 2, .constant 0⟩]
  if let some source := ast.function name then
    for statement in source.body do
      if let .assertLt _ expression (.const bound) := statement then
        if let some (.scalar value) := map.encode ast expression then
          equations := equations ++ [⟨FiniteRoots.term value 0 bound, .constant 0⟩]
    if let some (.return_ _ values) := source.body.getLast? then
      let first := source.params.foldl (fun offset parameter => match parameter.kind with
        | .const => offset | .runtime shape => offset + Compiler.shapeCells shape) 2
      if source.returns.all (· == .scalar) then
        for (expression, i) in values.zipIdx do
          for statement in source.body do
            if let .assertLt _ value (.const bound) := statement then
              if SyntaxEquality.expression value expression then
                equations := equations ++ [⟨FiniteRoots.term (.local (gpow (first + i))) 0 bound, .constant 0⟩]
  if name == "decode_query_windows" then
    if let some depth := map.integer ast (.var "depth") then
      if let some capDepth := map.integer ast (.var "cap_depth") then
        if let some output := scalar ast map "win_ptrs_out" then
          let path := depth - capDepth
          let pathWindows := (path + 5) / 6
          for j in List.range (192 / depth) do
            let pointer := Term.load output (gpow j)
            for i in List.range (pathWindows + 2) do
              let width := if i == pathWindows then 1 else
                if i == pathWindows + 1 then capDepth - 1 else min 6 (path - 6 * i)
              equations := equations ++ [⟨FiniteRoots.term (.load pointer (gpow i)) 0 (2 ^ width), .constant 0⟩]
  return equations

end LeanVmSecurity.Recursion.Translation.Dsl.PreconditionSynthesis

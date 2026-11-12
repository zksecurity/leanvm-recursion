module
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis
@[expose] public section
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl
def dispatchRaw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.set 101 8 0 0, .jump 2 3 4, .set 0 0 0 0, .deref 2 0 3 .cell]

/-- Copied scalar selectors retain their original indirect read and exact literal choice. -/
def dispatchFacts : List Equation :=
  [⟨.load (.frame 1) (gpow 2), .constant 1⟩,
   ⟨.load (.frame 1) (gpow 3), .load (.local (gpow 5)) (gpow 100)⟩,
   ⟨.load (.frame 1) (gpow 4), .frame (gpow 10)⟩,
   ⟨.local (gpow 5), .load (.local (gpow 6)) 1⟩,
   ⟨.load (.local (gpow 6)) 1, .constant (ofK g)⟩]


open PathObservationSynthesis
def debugConstruct (ctx : Context) (goals : List Equation) :
    Nat → Nat → Term → List Equation → Option PathObservation.Certificate
  | 0, _, _, _ => none
  | fuel + 1, start, frame, premises => do
    dbg_trace s!"AT {start} fuel={fuel} facts={premises.length}"
    let index := Derive.searchIndex premises (Derive.defined premises)
    if let some evidence := literalConflict premises index then return .impossible evidence
    if let some evidence := premises.zipIdx.findSome? (fun (equation, position) => do
        let .pow _ 6277101735386680763835789423207666416102355444464034512895 := equation.left | none
        let (.constant left, first) ← Derive.normalizeClosed {index with aliases := false} 32 16 equation.left | none
        let (.constant right, second) ← Derive.normalizeClosed {index with aliases := false} 32 16 equation.right | none
        guard (left ≠ right)
        let evidence : Inconsistent.Evidence := ⟨left, right, .trans (.symm first) (.trans (.premise position) second)⟩
        guard (Inconsistent.check premises evidence)
        pure evidence) then
      return .impossible evidence
    if let some proofs := goals.mapM (PreconditionSynthesis.establishedIndexed premises index) then
      dbg_trace "FINISH"
      return .finish proofs
    if let some (selector, capacity, domain) := narrowing goals premises index then
      let branches ← (List.finRange capacity).mapM fun chosen =>
        debugConstruct ctx goals fuel start frame (premises ++ [⟨selector, .constant (ofK (gpow chosen.val))⟩])
      return .cases selector capacity domain (fun i => branches[i.val]?.getD (.finish []))
    if CompilerData.functions.any (fun helper => helper.source.name == "list_split" && helper.entry + helper.size - 1 == start) then
      let bigs := Term.load frame (gpow 6)
      let groups := Term.load frame (gpow 7)
      let rest := Term.load frame (gpow 8)
      let rebuilt : Equation := ⟨.mul (.mul (.pow bigs 136) (.pow groups 17)) rest, .load frame (gpow 2)⟩
      if !premises.any (fun old => old.left == rebuilt.left && old.right == rebuilt.right) then
        if let some proof := PreconditionSynthesis.establishedIndexed premises index rebuilt then
          return .establish proof (← debugConstruct ctx goals fuel start frame (premises ++ [rebuilt]))
      let value := Term.load frame (gpow 8)
      let complement := Term.load frame (gpow 10)
      let equation : Equation := ⟨FiniteRoots.term value 0 17, .constant 0⟩
      if !premises.any (fun old => old.left == equation.left && old.right == equation.right) then
        let first := Derive.equalityIndexed premises index (.load value 1) (.load value 1)
        let second := Derive.equalityIndexed premises index (.load complement 1) (.load complement 1)
        let baseProduct := Derive.equalityIndexed premises index (.mul value complement) (.constant (ofK (gpow 16)))
        let product := baseProduct.map fun proof => EqualityProof.trans (.mul proof (.constant (ofK g)))
          (.constantMul (ofK (gpow 16)) (ofK g))
        if let (some first, some second, some product) := (first, second, product) then
          let proof : Preconditions.Evidence := .range value 17 (.range value 17 ⟨complement, first, second, product⟩)
          if proof.check premises |>.isSome then
            return .establish proof (← debugConstruct ctx goals fuel start frame (premises ++ [equation]))
    if let some (value, proof) := Derive.normalizeClosed index 16 4 frame then
      if value != frame then
        return .frame value proof (← debugConstruct ctx goals fuel start value premises)
    let mut globals : List (Nat × E × Nat) := []
    let mut equations := premises
    for (term, _) in Derive.defined premises do
      if let .load pointer offset := term then
        if let some (value, _) := literalValue index pointer then
          if IsInK value then
            if let some cell@(location, word, _) := ctx.globals[(value.limb 0 * offset).toBitVec.toNat]? then
              let equation := GlobalInitialization.cellEquation location word
              if !(equations.any fun original => original.left == equation.left && original.right == equation.right) then
                globals := globals ++ [cell]
                equations := equations ++ [equation]
    if !globals.isEmpty then
      let rest ← debugConstruct ctx goals fuel start frame equations
      return globals.foldr (fun (location, word, position) rest => .global location word (.premise position) rest) rest
    let code := ((ctx.raw.extract start (start + 64)).toList.takeWhile (fun instruction => instruction.instruction.opcode != .jump)).map (·.instruction)
    if !code.isEmpty then
      let facts := premises ++ (prefixFacts start code).1.map (Postconditions.inFrame frame)
      let closed := AddressPowers.facts (addressClosure facts)
      return .consume code (.closure (← debugConstruct ctx goals fuel (start + code.length) frame closed))
    dbg_trace s!"FETCH {start}"
    let raw ← ctx.raw[start]?
    let instruction := raw.instruction
    let demanded := (Demand.equations instruction).map (Postconditions.inFrame frame)
    if demanded.any (fun fresh => !premises.any (fun old => old.left == fresh.left && old.right == fresh.right)) then
      let facts := premises ++ demanded
      return .demand instruction (.closure (← debugConstruct ctx goals fuel start frame (AddressPowers.facts (addressClosure facts))))
    let .jump c d f := raw | none
    let condition := Term.load frame (gpow c)
    if let some zero := Derive.equalityIndexed premises index condition (.constant 0) then
      if let some (.constant value, literal) := Derive.normalizeClosed {index with refinedReads := true} 32 8 condition then
        if value ≠ 0 then
          return .impossible ⟨0, value, .trans (.symm zero) literal⟩
      return .untaken zero (← debugConstruct ctx goals fuel (start + 1) frame premises)
    dbg_trace s!"COND literal {(literalValue index condition).isSome} nonzero {(Derive.nonzeroIndexed premises index condition).isSome}"
    let literalNonzero : Option NonzeroProof := do
      let (.constant value, proof) ← Derive.normalizeClosed index 32 8 condition | none
      guard (value ≠ 0)
      pure (.equal proof (.constant value))
    if let some nonzero := literalNonzero.orElse (fun _ => Derive.nonzeroIndexed premises index condition) then
      let destination := Term.load frame (gpow d)
      dbg_trace s!"DEST frame={reprStr frame} read={(literalRead index destination).isSome} value={(literalValue index destination).isSome} plain={reprStr ((Derive.normalizeClosed {index with aliases := false} 32 8 destination).map Prod.fst)}"
      if let some (address, proof) := literalValue index destination then
        if let some target := ctx.targets[Term.constant address]? then
          return .taken target nonzero proof (← debugConstruct ctx goals fuel target (.load frame (gpow f)) premises)
      if let some (address, offset, normalized) := literalRead index destination then
        dbg_trace s!"READ at {start}"
        if IsInK address then
          if let some (location, value, position) := ctx.globals[(address.limb 0 * offset).toBitVec.toNat]? then
            let equation := GlobalInitialization.cellEquation location value
            if let some (_, original) := premises.zipIdx.find? (fun (old, _) => old.left == equation.left && old.right == equation.right) then
              let global := EqualityProof.premise original
              let actual := EqualityProof.loadScale (.constant address) offset (.right normalized)
              let actualValue := EqualityProof.load (.constantMul address (ofK offset)) 1 (.right actual)
              let initialized := EqualityProof.loadScale (.constant (ofK 1)) (gpow location) (.left global)
              let initializedValue := EqualityProof.load (.constantMul (ofK 1) (ofK (gpow location))) 1 (.right initialized)
              let proof := EqualityProof.trans normalized (.trans actual (.trans actualValue
                (.trans (.symm initializedValue) (.trans (.symm initialized) global))))
              if let some target := ctx.targets[Term.constant value]? then
                dbg_trace s!"PROOF {checkTermEq premises destination (.constant value) proof} target {ctx.targets[Term.constant value]?}"
                if checkTermEq premises destination (.constant value) proof then
                  return .taken target nonzero proof (← debugConstruct ctx goals fuel target (.load frame (gpow f)) premises)
            else
              return .global location value (.premise position)
                (← debugConstruct ctx goals fuel start frame (premises ++ [equation]))
      let normalized := (Derive.normalizeClosed {index with aliases := false} 16 8 destination).toList.map (·.1)
      let selectors := normalized.filterMap fun term => match term with | .load pointer _ => some pointer | _ => none
      let terms := (selectors ++ NonzeroCasesSynthesis.dependencies index 16 [] (normalized ++ [destination])).eraseDups
      for selector in terms do
        match selector with | .local _ | .load _ _ => pure () | _ => continue
        if (Derive.normalizeClosed index 16 8 selector).any (fun normalized =>
            match normalized.1 with | .constant _ => true | _ => false) then continue
        for bound in [17] do
          let equation : Equation := ⟨FiniteRoots.term selector 0 bound, .constant 0⟩
          if let some evidence := PreconditionSynthesis.establishedIndexed premises index equation then
            let extended := premises ++ [equation]
            let branches ← (List.finRange bound).mapM fun chosen =>
              debugConstruct ctx goals fuel start frame (extended ++ [⟨selector, .constant (ofK (gpow chosen.val))⟩])
            return .establish evidence (.cases selector bound (.premise premises.length)
              (fun i => branches[i.val]?.getD (.finish [])))

      none
    else
      let defined ← index.reflexive condition
      let zeros := premises ++ [⟨condition, .constant 0⟩]
      let zeroIndex := Derive.searchIndex zeros (Derive.defined zeros)
      let alternatives := (index.originalPaths.getD condition []).map (·.1) ++
        (Derive.normalizeClosed {index with aliases := false} 16 8 condition).toList.map (·.1)
      let learned := alternatives.findSome? fun expression => do
        let .add a b := expression | none
        let equation : Equation := ⟨a, b⟩
        let proof ← PreconditionSynthesis.establishedIndexed zeros zeroIndex equation
        pure (equation, proof)
      let zero ← if let some (equation, proof) := learned then
        pure (.establish proof (← debugConstruct ctx goals fuel start frame (zeros ++ [equation])))
      else debugConstruct ctx goals fuel start frame zeros
      let nonzero ← debugConstruct ctx goals fuel start frame (premises ++ [BranchFacts.nonzeroEquation condition])
      pure (.split condition defined zero nonzero)


public def main : IO Unit := do
  let ctx := PathObservationSynthesis.context dispatchRaw
  let index := Derive.searchIndex dispatchFacts (Derive.defined dispatchFacts)
  let destination := Term.load (.frame 1) (gpow 3)
  IO.println s!"LITERAL {((PathObservationSynthesis.literalValue index destination).map (fun (v,_) => v.limb 0 |>.toBitVec.toNat))}"
  IO.println s!"READ {((PathObservationSynthesis.literalRead index destination).map (fun (v,o,_) => (v.limb 0 |>.toBitVec.toNat, o.toBitVec.toNat)))}"
  let actualGoal := AddressPowers.equation (.load (.load (.frame 1) (gpow 4)) (gpow 2))
  let expanded := AddressPowers.facts (addressClosure (dispatchFacts ++ [GlobalInitialization.cellEquation 101 (E.ofLimbs (K.ofBits 8) 0 0)] ++ (Demand.equations (LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction.jump 2 3 4).instruction).map (Postconditions.inFrame (.frame 1))))
  let expandedIndex := Derive.searchIndex expanded (Derive.defined expanded)
  for (other, _) in expandedIndex.originalPaths.getD destination [] do
    IO.println s!"EDGE {reprStr other} -> {reprStr ((Derive.normalizeClosed {expandedIndex with aliases := false} 32 8 other).map Prod.fst)}"
  IO.println s!"AFTER {(PathObservationSynthesis.literalRead (Derive.searchIndex expanded (Derive.defined expanded)) destination).isSome}"
  IO.println s!"CONSTRUCT {(debugConstruct ctx [actualGoal] 64 1 (.frame 1) dispatchFacts).isSome}"
  IO.println s!"CANDIDATE {(PathObservationSynthesis.candidate ctx [actualGoal] 1 dispatchFacts).isSome}"


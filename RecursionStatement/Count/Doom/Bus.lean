/-
  RecursionStatement.Count.Doom.Bus

  The doom of leanVM's bus phase and table sumcheck, counted.
-/

module

public import RecursionStatement.Count.Doom.Rules
public import RecursionStatement.Count.Rel.Table
public import RecursionStatement.Count.Rel.LeanIsa

/-!
# The bus phase and the table sumcheck, counted

Each definition counts the doom of `RecursionStatement/Doom/Bus.lean` and
`RecursionStatement/Doom/Table.lean` of the same name, over counted candidates `cl`. The relations
are asked of each candidate counted (`RecursionStatement/Count/Rel/Bus.lean`,
`RecursionStatement/Count/Rel/Table.lean`), the candidate's stack read through a counted reader
`rd o` (for leanISA, the stack order and `leanIsaCellC`); the tests on the values read (lengths,
equalities) are one step each.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## Reads -/

/-- **`readNB`, counted.** -/
def readNB (P : List Ev → Counted Bool) : ℕ → List Ev → List Ev → Counted Bool
  | 0 => Steps.noneB
  | n + 1 => Steps.bindB CProgram.readScalar (Steps.readB fun _ h ↦ P h) fun _ ↦
      Steps.bindB (CProgram.readScalars n) (readNB P n) fun _ ↦ Steps.noneB

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Counted Bool)

/-- **`wireRoundPolyB`, counted.** -/
def wireRoundPolyB (j : ℕ) (s : SumcheckRound.Stmt X E j) :
    Option E → List Ev → List Ev → Counted Bool
  | none => Steps.bindB CProgram.readScalar
      (Steps.readB fun _ h ↦ Steps.hdoomB cl (rel j) s h) fun _ ↦
        Steps.bindB (CProgram.readScalars (d + 1 - 2))
          (Steps.readNB (Steps.hdoomB cl (rel j) s) (d + 1 - 2)) fun _ ↦ Steps.noneB
  | some _ => Steps.bindB (CProgram.readScalars (d - 1 + 1))
      (Steps.readNB (Steps.hdoomB cl (rel j) s) (d - 1 + 1)) fun _ ↦ Steps.noneB

/-- **`roundChallengeB`, counted.** -/
def roundChallengeB (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    List Ev → List Ev → Counted Bool :=
  Steps.sampleB fun c h ↦
    Steps.hdoomB cl (rel (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h

/-- **`sumcheckPostB`, counted.** -/
def sumcheckPostB (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) :
    Counted Bool :=
  Steps.andThen (lenTest r.1 m + 2) (decide (j + r.1.length = m))
    (Steps.hdoomB cl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h)

/-- **`wireSumcheckB`, counted.** -/
def wireSumcheckB (x : X) (m : ℕ) :
    List (Option E) → (j : ℕ) → Vector E j → E → List Ev → List Ev → Counted Bool
  | [], _, _, _ => Steps.noneB
  | eq :: eqs, j, cv, claim =>
    Steps.bindB (CV.sumcheckRoundPolyC (d + 1) claim eq)
      (Steps.wireRoundPolyB cl d rel j (x, (cv, claim)) eq) fun msg ↦
        Steps.bindB CProgram.sampleChallenge
          (Steps.roundChallengeB cl rel j (x, (cv, claim)) msg) fun c ↦
            Steps.bindB (CV.sumcheckC (polyEval msg c) (d + 1) eqs)
              (wireSumcheckB x m eqs (j + 1) (cv.push c) (polyEval msg c)) fun _ ↦ Steps.noneB

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} {ρ m : ℕ}
  (fr : (j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j → (∀ i, TheOracle I i) →
    Counted Bool)
  (cr : (i : ℕ) → Gkr.InterpStmt X E 3 m ρ i → (∀ i, TheOracle I i) → Counted Bool)

/-- **`interpB`, counted.** -/
def interpB (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    (n i : ℕ) → Vector E i → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, i, pre => Steps.bindB CProgram.sampleChallenge
      (Steps.sampleB fun c h ↦ Steps.hdoomB cl (cr (i + 1)) (base, pre.push c) h) fun c ↦
      Steps.bindB (CProgram.sampleChallenges n) (interpB base n (i + 1) (pre.push c))
        fun _ ↦ Steps.noneB

variable (data : X)

/-- **`stepB`, counted.** -/
def stepB (s : GkrState) : List Ev → List Ev → Counted Bool :=
  Steps.iteD (lenTest s.point m + lenTest s.values 3 + 1) (s.point.length = m ∧ s.values.length = 3)
    (Steps.bindB CProgram.sampleChallenge
      (Steps.sampleB fun c h ↦
        Steps.hdoomB cl (fr 0) (Gkr.lambdaNext 3 m (layerStmtOf data m s) c) h) fun combiner ↦
    Steps.bindB (CV.sumcheckC (polyEval s.values combiner) (2 ^ ρ + 1) (s.point.map some))
      (Steps.wireSumcheckB cl (2 ^ ρ) fr (layerStmtOf data m s, combiner) m
        (s.point.map some) 0 #v[] (polyEval s.values combiner)) fun r ↦
    let P0 := Steps.sumcheckPostB cl fr (layerStmtOf data m s, combiner) m #v[] r
    Steps.bindB (CProgram.readScalars (2 ^ ρ)) (Steps.readNB P0 (2 ^ ρ - 1 + 1))
      fun child0 ↦
    let P1 := fun h ↦ Steps.andThen (lenTest child0 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (P0 h)
    Steps.bindB (CProgram.readScalars (2 ^ ρ)) (Steps.readNB P1 (2 ^ ρ - 1 + 1))
      fun child1 ↦
    let P2 := fun h ↦ Steps.andThen (lenTest child1 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child1.length = 2 ^ ρ - 1 + 1)) (P1 h)
    Steps.bindB (CProgram.readScalars (2 ^ ρ)) (Steps.readNB P2 (2 ^ ρ - 1 + 1))
      fun child2 ↦
    Steps.iteD (lenTest r.1 m + lenTest child0 (2 ^ ρ) + lenTest child1 (2 ^ ρ) +
        lenTest child2 (2 ^ ρ) + ρ + 5)
      (r.1.length = m ∧ child0.length = 2 ^ ρ ∧ child1.length = 2 ^ ρ ∧ child2.length = 2 ^ ρ)
      (let base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ)) :=
        (data, (vecOf m r.1, childrenOf ρ [child0, child1, child2]))
      Steps.bindB (CProgram.require (priced (child0.length + child1.length + child2.length + 12)
          (decide (r.2 = polyEval ([child0, child1, child2].map prodE) combiner))))
        Steps.noneB fun _ ↦
      Steps.bindB (CProgram.sampleChallenges ρ)
        (Steps.interpB cl cr base ρ 0 #v[]) fun _ ↦ Steps.noneB))

end Gkr

section Walk

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type}
  (famR : (n m j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j → (∀ i, TheOracle I i) →
    Counted Bool)
  (childR : (n m i : ℕ) → Gkr.InterpStmt X E 3 m (ρOf n) i → (∀ i, TheOracle I i) →
    Counted Bool)
  (data : X)

/-- **`walkStepB`, counted**, the layer's relations `famR n m` and `childR n m`. -/
def walkStepB (n m : ℕ) (s : GkrState) : List Ev → List Ev → Counted Bool :=
  Steps.stepB cl (ρ := ρOf n) (famR n m) (childR n m) data s

/-- **`gkrLayersB`, counted.** -/
def gkrLayersB : (n m : ℕ) → GkrState → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | 1, m, s => Steps.bindB (CV.gkrStepC (ρOf 1) s) (Steps.walkStepB cl famR childR data 1 m s)
      fun s' ↦ gkrLayersB 0 (m + 1) s'
  | n + 2, m, s =>
    if n % 2 = 1 then
      Steps.bindB (CV.gkrStepC (ρOf (n + 2)) s) (Steps.walkStepB cl famR childR data (n + 2) m s)
        fun s' ↦ gkrLayersB (n + 1) (m + 1) s'
    else
      Steps.bindB (CV.gkrStepC (ρOf (n + 2)) s) (Steps.walkStepB cl famR childR data (n + 2) m s)
        fun s' ↦ gkrLayersB n (m + 2) s'

end Walk

/-! ## The phase -/

section Rels

variable (I : M3Instance) (rd : (∀ i, TheOracle I i) → Counted (CellReader I))

/-- **The relation after the challenges** on a candidate, its stack read by `rd`. -/
def afterR (x : Bus.Data I) (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  afterChallengeC I c x

/-- **The GKR walk's input relation** on a candidate. -/
def relInR (x : Bus.Data I × (Fin 3 → E)) (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  relInC I c x

/-- **The GKR walk's output relation** on a candidate. -/
def relOutR (x : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) (o : ∀ i, TheOracle I i) :
    Counted Bool := do
  let c ← rd o
  relOutC I c x

/-- **A layer's sumcheck relation** on a candidate. -/
def famR (n m j : ℕ) (x : SumcheckRound.Stmt (Gkr.LayerX (Bus.Data I) E 3 m) E j)
    (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  famRelC (leavesC I c) (fun x ↦ ridersC I c x.1) n m j x

/-- **A layer's relation after the descendants' values** on a candidate. -/
def childR (n m i : ℕ) (x : Gkr.InterpStmt (Bus.Data I) E 3 m (ρOf n) i)
    (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  childRelC (leavesC I c) (fun x ↦ ridersC I c x.1) n m i x

/-- **The bus seam** on a candidate. -/
def seamR (x : I.Stmt × BusOut I) (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  seamBusC I c x

/-- **The table sumcheck's stage relation** on a candidate. -/
def tableR (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data I) E j)
    (o : ∀ i, TheOracle I i) : Counted Bool := do
  let c ← rd o
  tableRelC I c j x

end Rels

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  (rd : (∀ i, TheOracle I i) → Counted (CellReader I)) (input : I.Stmt) (layout : Verifier.Layout)

/-- **`abB`, counted.** -/
def abB : List Ev → List Ev → Counted Bool :=
  Steps.noMoveB CV.abProgC fun ab h ↦
    Steps.hdoomB cl (afterR I rd) (input, (toAlpha ab.1, ab.2)) h

/-- **`abB4`, counted.** -/
def abB4 : List Ev → List Ev → Counted Bool :=
  Steps.bindB CV.abProgC (Steps.abB I cl rd input) fun _ ↦ Steps.noneB

/-- **`gkrB`, counted.** -/
def gkrB (data : Bus.Data I) : List Ev → List Ev → Counted Bool :=
  Steps.bindB CProgram.readScalar
    (Steps.readB fun _ h ↦ Steps.hdoomB cl (afterR I rd) data h) fun shared ↦
  Steps.bindB CProgram.readScalar
    (Steps.readB fun count h ↦ Steps.orC (step (decide (count = 0)))
      (Steps.hdoomB cl (relInR I rd) (data, ![shared, shared, count]) h)) fun count ↦
  Steps.iteE 1 (count = 0)
    (Steps.bindB (CV.gkrLayersC I.μBus ⟨[shared, shared, count], []⟩) (fun _ _ ↦ step true)
      fun _ ↦ Steps.noneB)
    (Steps.bindB (CV.gkrLayersC I.μBus ⟨[shared, shared, count], []⟩)
      (Steps.gkrLayersB cl (famR I rd) (childR I rd) data I.μBus 0
        ⟨[shared, shared, count], []⟩) fun _ ↦ Steps.noneB)

/-- **`busAtB`, counted.** -/
def busAtB (w : BusWit) (h : List Ev) : Counted Bool :=
  Steps.andThen (lenTest w.point I.μBus + lenTest w.values 3 + lenTest w.memory 3 + 2)
    (decide (w.point.length = I.μBus) && decide (w.values.length = 3) &&
      decide (w.memory.length = 3))
    (Steps.hdoomB cl (seamR I rd) (input, Bus.busOut hI (w.layer I input) (w.vals I)) h)

/-- **`busTailB4`, counted.** -/
def busTailB4 (dK : BusWit → List Ev → List Ev → Counted Bool) (alphas : List E) (beta : E) :
    E × List E × List E → List Ev → List Ev → Counted Bool
  | (countRoot, point, values) =>
    let P : List Ev → Counted Bool := fun h ↦
      Steps.andThen (lenTest point I.μBus + lenTest values 3 + 1)
        (decide (point.length = I.μBus) && decide (values.length = 3))
        (Steps.hdoomB cl (relOutR I rd)
          (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)
    Steps.bindB (CProgram.require (priced 2 (decide (countRoot ≠ 0)))) Steps.noneB fun _ ↦
    Steps.bindB (CProgram.readScalars (2 + 1)) (Steps.readNB P (2 + 1)) fun memory ↦
    Steps.bindB CProgram.readScalar
      (Steps.readB fun _ h ↦ Steps.andThen (lenTest memory 3) (decide (memory.length = 3)) (P h))
      fun mf ↦
    Steps.bindB CProgram.readScalar
      (Steps.readB fun bf h ↦
        Steps.busAtB I hI cl rd input ⟨alphas, beta, point, values, memory, mf, bf⟩ h)
      fun bf ↦
    dK ⟨alphas, beta, point, values, memory, mf, bf⟩

/-- **`busThenB4`, counted.** -/
def busThenB4 (dK : BusWit → List Ev → List Ev → Counted Bool) : List Ev → List Ev → Counted Bool :=
  Steps.bindB CV.abProgC (Steps.abB4 I cl rd input) fun ab ↦
    Steps.iteD (lenTest ab.1 4) (ab.1.length = 4)
      (Steps.bindB (CV.verifyGkrGrandProductsC
          (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
        (Steps.gkrB I cl rd (input, (toAlpha ab.1, ab.2)))
        (Steps.busTailB4 I hI cl rd input dK ab.1 ab.2))

end Phase

/-! ## The table sumcheck -/

section Table

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  (rd : (∀ i, TheOracle I i) → Counted (CellReader I)) (input : I.Stmt) (layout : Verifier.Layout)

/-- **`tableTermsB`, counted**, keeping the counted property `P`. -/
def tableTermsB (P : List Ev → Counted Bool) :
    List (Table × ℕ × List Form × E) → List Ev → List Ev → Counted Bool
  | [] => Steps.noneB
  | (table, _, _, _) :: rest =>
    Steps.bindB (CProgram.readScalars (table.width - 1 + 1))
      (Steps.readNB P (table.width - 1 + 1)) fun evaluations ↦
        tableTermsB (fun h ↦ Steps.andThen (lenTest evaluations (table.width - 1 + 1) + 2)
          (decide (evaluations.length = table.width - 1 + 1)) (P h)) rest

/-- **`tableSumcheckB`, counted.** -/
def tableSumcheckB (w : BusWit) (ξ : E) : List Ev → List Ev → Counted Bool :=
  let s := busStmt I hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  Steps.bindB (CV.sumcheckC (dot (fpsOf ξ) bus.totals) (3 + 1) (List.replicate n none))
    (Steps.wireSumcheckB cl 3 (tableR I rd) (s, ξ) I.τmax (List.replicate n none) 0 #v[]
      (dot (fpsOf ξ) bus.totals)) fun r ↦
    Steps.bindB
      (CV.tableTermsClaimsC (cpsOf ξ) (fpsOf ξ) r.1.reverse (rowsOf layout bus r.1.reverse) 0 0
        [])
      (Steps.tableTermsB (Steps.sumcheckPostB cl (tableR I rd) (s, ξ) I.τmax #v[] r)
        (rowsOf layout bus r.1.reverse)) fun _ ↦ Steps.noneB

/-- **`tablePhaseB`, counted**, at the bus phase's result `w.result layout`, the value the walk of
the bus phase returns after its reads `w` (`Recursion.Steps.verifyBusBalanceC_retSplit`). -/
def tablePhaseB (w : BusWit) : List Ev → List Ev → Counted Bool :=
  Steps.bindB CProgram.sampleChallenge
    (Steps.sampleB fun ξ h ↦ Steps.hdoomB cl (tableR I rd 0)
      ((busStmt I hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h) fun ξ ↦
  Steps.bindB (CV.tableSumcheckClaimsC layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
      (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
    (Steps.tableSumcheckB I hI cl rd input layout w ξ) fun _ ↦ Steps.noneB

end Table

/-- **The leanISA reader of a candidate**: the stack order, then `leanIsaCellC` on its stack. -/
def leanIsaRd (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    (o : ∀ i, TheOracle (leanIsaWith prog s fl) i) :
    Counted (CellReader (leanIsaWith prog s fl)) := do
  let so ← stackOrderC prog s
  step (leanIsaCellC prog s so (theStack o))

/-- **The leanISA reader's setup**: the stack order, and a step. -/
def leanIsaRdPrice : ℕ := 165 ^ 2 + 2 * 165 + 1 + 1

/-! ### The relations' prices at leanISA's sizes

At sizes whose stack has at most `30` variables: `9` tables of at most `92` columns and `2^30`
rows, at most `2` constraints a table of price at most `Pc`, flush coordinates of price at most
`Pf` and form polynomials of price at most `Pf'`, leaf stacks on at most `36` variables, at most
`753` blocks a side, `3` public lines; forms of at most `17·753` terms, at most `192` boundary
claims and `9·92` sumcheck columns, stages of at most `36` challenges. -/

section Prices

variable (Pc Pf Pf' : ℕ)

/-- The relation after the challenges. -/
def busAfterPrice : ℕ := afterPrice cellPrice (2 ^ 30) 92 36 753 9 2 Pc Pf 3

/-- The GKR walk's input relation. -/
def busRelInPrice : ℕ := relInPrice cellPrice (2 ^ 30) 92 36 753 9 2 Pc Pf 3

/-- The GKR walk's output relation. -/
def busRelOutPrice : ℕ := relOutPrice cellPrice (2 ^ 30) 92 36 753 9 2 Pc Pf 3

/-- A layer's sumcheck relation. -/
def busFamPrice : ℕ := famPrice cellPrice (2 ^ 30) 92 36 753 9 2 Pc Pf 3

/-- A layer's relation after the descendants' values. -/
def busChildPrice : ℕ := childPrice cellPrice (2 ^ 30) 92 36 753 9 2 Pc Pf 3

/-- The bus seam. -/
def busSeamPrice : ℕ := seamPrice cellPrice (2 ^ 30) 92 9 2 Pc (17 * 753) Pf' 192 3

/-- The table sumcheck's stage relation. -/
def busTablePrice : ℕ :=
  tableRelPrice cellPrice (2 ^ 30) 92 36 9 2 Pc (17 * 753) Pf' 192 (9 * 92) 3 36

/-- **A relation of the bus phase or the table sumcheck on a leanISA candidate**, its polynomials
priced at most `Pc`, `Pf` and `Pf'`: the reader's setup, and the largest of the relations'
prices, bounded by their sum. -/
def busRelPriceAt : ℕ :=
  leanIsaRdPrice + (busAfterPrice Pc Pf + busRelInPrice Pc Pf + busRelOutPrice Pc Pf +
    busFamPrice Pc Pf + busChildPrice Pc Pf + busSeamPrice Pc Pf' + busTablePrice Pc Pf')

end Prices

/-- **A relation of the bus phase or the table sumcheck on a leanISA candidate**, at leanISA's
largest polynomial prices. -/
def busRelPrice : ℕ := busRelPriceAt leanIsaConstraintMax leanIsaFlushMax leanIsaFormMax

/-- **`busTableB`, counted.** -/
def busTableB (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    (cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))) (input : PublicInput) :
    List Ev → List Ev → Counted Bool :=
  Steps.busThenB4 (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl
    (leanIsaRd prog s fl) input (verifierLayout prog s) fun w ↦
      Steps.iteD (lenTest w.point (leanIsaWith prog s fl).μBus + lenTest w.values 3 +
          lenTest w.memory 3 + 3) (w.Shaped (leanIsaWith prog s fl))
        (Steps.tablePhaseB (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) cl
          (leanIsaRd prog s fl) input (verifierLayout prog s) w)

end
end Recursion.Steps

/-
  RecursionStatement.Doom.Segments

  leanVM's relations that read Keccak's segments on a candidate's rows, with the two segment
  functions as a parameter: the Keccak predicate of the region, the columns of a candidate with the
  derived output lanes, the relations of the stack's root, the bus phase and the table sumcheck,
  the claims on the output lanes, and the endpoints of the Keccak reduction.
-/

module

public import RecursionStatement.Doom.Relations
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.Keccak.Gkr

/-!
# leanVM's relations at two segment functions

leanVM proves Keccak-f[1600] as two segments of twelve rounds (`keccakSegment 0` and
`keccakSegment 1`) and commits, at every step of its `KECCAK` table, to the input state and to the
state after the first segment. Its relations read a segment's endpoint on the rows of a candidate
stack in three places: the derived output lanes are the second segment of the committed middle
state (`LeanIsa.outColumn`), the Keccak predicate compares the first segment of the input state
with the committed middle state (`KeccakRegion.Holds`, `KeccakRegion.delta`), and the Keccak
reduction starts from the two segments' outputs (`KeccakGkr.startDelta`, and `KeccakGkr.statesAt`
at depth `0`, twelve rounds into each segment).

`Segments` is a pair of functions in their place, segment `0` and segment `1`; `deployedSegments`
is Keccak's. The definitions here are leanVM's with every such read taken from `σ : Segments`; the
rounds inside a segment (`KeccakGkr.statesAt` at a depth `d ≥ 1`) and the padding row's public
value stay as they are.

* `regionHolds`, `delta`, `HoldsOn`; `aux`, `auxAt`, `auxStage`: the Keccak predicate of a region
  and of an instance, at `σ`.
* `colAt σ prog s q`: the columns of a candidate `q` of the leanISA instance at sizes `s`, the
  output lanes derived by `σ 1` from the committed middle states (`outColumn`, `derived`).
* `row`, `coordCell`, `tuples`, `ConstraintsVanish`, `Balanced`, `CountsNonzero`,
  `PublicLinesHold`, `virtualTable`, `formEval`, `Holds`, `sideLeaves`, `constraintRiders`,
  `table`: leanVM's definitions of the same names with the columns of a candidate read by a column
  reader `col` in place of `M3Instance.column`.
* `M3Holds`, `leaves`, `riders`, `afterChallenge`, `busSeam`, `tableInv`, `tableSummand`,
  `WireHolds`: the relation of the stack's root, the bus phase's leaves, riders, relation after
  the challenges and seam, the table sumcheck's invariant and summand, and a claim of the program,
  at the leanISA instance with the columns `colAt σ`.
* `startDelta`, `segEnd`, `endStates`: the Keccak reduction's mismatch table and its states twelve
  rounds into each segment.

The instance is leanVM's (`inst`, the leanISA instance with its Keccak region) throughout: `σ`
enters through the candidates' columns and the Keccak predicate, not through the instance.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr CompPoly CPoly CMlPolynomialEval

@[expose] public section

/-- **Two segment functions** in place of Keccak-f[1600]'s two segments of twelve rounds:
segment `0`, applied to a step's input state, and segment `1`, applied to the state after it. -/
abbrev Segments : Type := Fin 2 → KeccakState → KeccakState

/-- **Keccak's segments**: rounds `0` to `11` and `12` to `23` of Keccak-f[1600]. -/
def deployedSegments : Segments := fun m ↦ keccakSegment m.val

namespace Seg

variable (σ : Segments)

/-! ## The Keccak region -/

section Region

variable {S : Shape} (r : KeccakRegion S)

/-- `KeccakRegion.Holds` at `σ`: at every step, the committed middle state is segment `0` of the
input state. -/
def regionHolds (c : Column (r.logSteps + 6)) : Prop :=
  ∀ x, r.state c 25 x = σ 0 (r.state c 0 x)

instance instDecidableRegionHolds (c : Column (r.logSteps + 6)) : Decidable (regionHolds σ r c) :=
  inferInstanceAs (Decidable (∀ y, r.state c 25 y = σ 0 (r.state c 0 y)))

/-- `KeccakRegion.delta` at `σ`: lane `l` of segment `0` of the input state at step `x`, minus the
committed word in slot `25 + l`; zero past the steps. -/
def delta (c : Column (r.logSteps + 6)) (l : Fin 25) (x : ℕ) : E :=
  if hx : x < 2 ^ r.logSteps then
    ofK (stateLanes (σ 0 (r.state c 0 ⟨x, hx⟩)) l) - ofK (r.word c (25 + l) ⟨x, hx⟩)
  else 0

/-- `KeccakRegion.HoldsOn` at `σ`: every lane's difference passes the zero test along the bound
coordinates `acc`. -/
def HoldsOn (c : Column (r.logSteps + 6)) (acc : List E) : Prop :=
  ∀ l : Fin 25, KeccakZero.ZeroOnHi (delta σ r c l) acc r.logSteps

instance instDecidableHoldsOn (c : Column (r.logSteps + 6)) (acc : List E) :
    Decidable (HoldsOn σ r c acc) :=
  Nat.decidableForallFin _

end Region

/-! ## The instance's Keccak predicate -/

section Aux

variable (I : M3Instance)

/-- `M3Instance.aux` at `σ`. -/
def aux (q : Column I.μ) : Prop := ∀ r ∈ I.keccak, regionHolds σ r (I.keccakColumn r q)

instance instDecidableAux (q : Column I.μ) : Decidable (aux σ I q) :=
  inferInstanceAs (Decidable (∀ r ∈ I.keccak, regionHolds σ r (I.keccakColumn r q)))

/-- `M3Instance.auxAt` at `σ`: the Keccak predicate at a point of the table sumcheck. -/
def auxAt (point : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, HoldsOn σ r (I.keccakColumn r q) (point.take (min r.logSteps I.τmax))

instance instDecidableAuxAt (p : List E) (q : Column I.μ) : Decidable (auxAt σ I p q) :=
  decidable_of_iff (I.keccak.all fun r ↦ decide (HoldsOn σ r (I.keccakColumn r q)
      (p.take (min r.logSteps I.τmax)))) (by
    unfold auxAt
    cases I.keccak <;> simp)

/-- `M3Instance.auxStage` at `σ`: the Keccak predicate during the table sumcheck, after the
challenges `ch`. -/
def auxStage (ch : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, HoldsOn σ r (I.keccakColumn r q) ((ch.drop (I.τmax - r.logSteps)).reverse)

instance instDecidableAuxStage (ch : List E) (q : Column I.μ) : Decidable (auxStage σ I ch q) :=
  decidable_of_iff (I.keccak.all fun r ↦ decide (HoldsOn σ r (I.keccakColumn r q)
      ((ch.drop (I.τmax - r.logSteps)).reverse))) (by
    unfold auxStage
    cases I.keccak <;> simp)

end Aux

/-! ## Relations with the columns read by a column reader -/

section Reader

variable (I : M3Instance) (col : (c : I.ColumnId) → Column (I.κ c))

/-- `M3Instance.row`: row `x` of table `j`. -/
def row (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Fin (I.width j) → K :=
  fun i ↦ (col ⟨j, i⟩).values.get x

/-- `M3Instance.coordCell`: the value of a boundary coordinate at row `x` of its block. -/
def coordCell {κ : ℕ} : Coord I.toShape κ → Fin (2 ^ κ) → K
  | .const c, _ => c
  | .known c, x => c.values.get x
  | .committed c h, x => (col c).values.get (Fin.cast (congrArg (2 ^ ·) h.symm) x)

/-- `M3Instance.flushTuples`. -/
def flushTuples (s : Side) : List (Vector K 16) :=
  (List.finRange I.ntab).flatMap fun j ↦
    ((I.flushes j).filter fun f ↦ decide (f.1 = s)).flatMap fun f ↦
      (I.executed j).map fun x ↦ f.2.map fun P ↦ P.eval (row I col j x)

/-- `M3Instance.boundaryTuples`. -/
def boundaryTuples (s : Side) : List (Vector K 16) :=
  (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
    (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ coordCell I col co x

/-- `M3Instance.tuples`. -/
def tuples (s : Side) : List (Vector K 16) := flushTuples I col s ++ boundaryTuples I col s

/-- `M3Instance.ConstraintsVanish`. -/
def ConstraintsVanish : Prop := ∀ j, ∀ C ∈ I.constraints j, ∀ x, C.eval (row I col j x) = 0

/-- `M3Instance.Balanced`. -/
def Balanced : Prop := (tuples I col .push).Perm (tuples I col .pull)

/-- `M3Instance.CountsNonzero`. -/
def CountsNonzero : Prop :=
  ∀ j, ∀ i ∈ I.counts j, ∀ x : Fin (2 ^ I.τ j), x.val < I.rows j → (col ⟨j, i⟩).values.get x ≠ 0

/-- `M3Instance.PublicLinesHold`. -/
def PublicLinesHold (input : I.Stmt) : Prop :=
  ∀ l ∈ (I.publicLines input).toList,
    (col l.col).values.get ⟨0, Nat.two_pow_pos _⟩ = l.cell0 ∧
      (col l.col).values.get ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩ = l.cell1

instance instDecidableConstraintsVanish : Decidable (ConstraintsVanish I col) := by
  unfold ConstraintsVanish
  infer_instance

instance instDecidableBalanced : Decidable (Balanced I col) := by
  unfold Balanced
  infer_instance

instance instDecidableCountsNonzero : Decidable (CountsNonzero I col) := by
  unfold CountsNonzero
  infer_instance

instance instDecidablePublicLinesHold (input : I.Stmt) : Decidable (PublicLinesHold I col input) := by
  unfold PublicLinesHold
  infer_instance

/-- `M3Instance.virtualTable`. -/
def virtualTable (j : Fin I.ntab) (P : CMvPolynomial (I.width j) K) : CMlPolynomialEval E (I.τ j) :=
  Vector.ofFn fun x ↦ ofK (P.eval (row I col j x))

/-- `M3Instance.Form.eval`. -/
def formEval {j : Fin I.ntab} (f : I.Form j) (z : Vector E (I.τ j)) : E :=
  (f.map fun t ↦ t.1 * evalMle (virtualTable I col j t.2.1) z).sum

/-- `ColumnClaim.Holds`. -/
def Holds (c : ColumnClaim I) : Prop :=
  eval₂Mle (col c.col).values (algebraMap K E) c.point = c.value

instance instDecidableHolds (c : ColumnClaim I) : Decidable (Holds I col c) :=
  inferInstanceAs (Decidable (_ = _))

/-- `Bus.Source.tuple`. -/
def sourceTuple : (src : Bus.Source I) → Fin (2 ^ src.κ) → Vector K 16
  | .boundary b, x => b.coords.map fun co ↦ coordCell I col co x
  | .flush j f, x => (Bus.flushPolys j f).map fun P ↦ P.eval (row I col j x)
  | .count j c, x => Vector.ofFn fun i ↦ if i.val = 0 then (col ⟨j, c⟩).values.get x else 0

/-- `Bus.Source.leaf`. -/
def sourceLeaf (α : Fin 4 → E) (β : E) : (src : Bus.Source I) → Fin (2 ^ src.κ) → E
  | .boundary b, x => β - fingerprint α (sourceTuple I col (.boundary b) x)
  | .flush j f, x => β - fingerprint α (sourceTuple I col (.flush j f) x) +
    Bus.padInd j x * (1 - (β - fingerprint α (Bus.padTuple j f)))
  | .count j c, x => ofK ((col ⟨j, c⟩).values.get x) +
    Bus.padInd j x * (1 - ofK (I.padRow j c))

/-- `Bus.tables`. -/
def tables (k : Fin 3) (α : Fin 4 → E) (β : E) : (Bus.blocks I k).Tables E :=
  fun b ↦ Vector.ofFn (sourceLeaf I col α β ((Bus.sorted I k)[b]))

/-- `Bus.sideLeaves`. -/
def sideLeaves (k : Fin 3) (α : Fin 4 → E) (β : E) : CMlPolynomialEval E I.μBus :=
  (Bus.blocks I k).stackAt (tables I col k α β) I.μBus 1

/-- `Bus.constraintRiders`. -/
def constraintRiders : List (Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ) :=
  (List.finRange I.ntab).flatMap fun j ↦
    if hj : I.τ j ≤ I.μBus then
      (I.constraints j).map fun C ↦ ⟨⟨I.τ j, Nat.lt_succ_of_le hj⟩, virtualTable I col j C⟩
    else []

/-- `TableSumcheck.table`. -/
def table (k : Fin I.tableColumns) : CMlPolynomialEval E I.τmax :=
  repeatHigh (CMlPolynomialEval.map (algebraMap K E)
    (col ⟨((TableSumcheck.columnPos I).symm k).1.1, ((TableSumcheck.columnPos I).symm k).2⟩).values)
    (I.τ_le_τmax ((TableSumcheck.columnPos I).symm k).1)

end Reader

/-! ## The leanISA instance's candidates -/

section LeanIsa

variable (prog : LeanIsaProgram) (s : Sizes)

/-- `LeanIsa.outColumn` at `σ`: the output column `c` at row `x` is its lane of segment `1` of the
committed middle state at step `x`. -/
def outColumn (q : Column (leanIsaμ prog s)) (c : Col) (h : IsOut c) : Column (kappa prog s c) :=
  ⟨Vector.ofFn fun x ↦
    stateLanes (σ 1 (midState prog s q
      (Fin.cast (congrArg (2 ^ ·) (kappa_of_isLane prog s ⟨h.1, by have := h.2.1; omega, h.2.2⟩))
        x))) ⟨c.2.val - 40, by have := h.2.2; omega⟩⟩

/-- `LeanIsa.derived` at `σ`: the `KECCAK` output lanes. -/
def derived (c : Col) : Option (Column (leanIsaμ prog s) → Column (kappa prog s c)) :=
  if h : IsOut c then some fun q ↦ outColumn σ prog s q c h else none

/-- The instance the doom's relations are stated at: leanVM's leanISA instance with its Keccak
region. -/
abbrev inst : M3Instance := leanIsaWith prog s (some (keccakRegion prog s))

/-- **The columns of a candidate at `σ`**: `M3Instance.column` of the leanISA instance with the
derived output lanes of `σ 1`. -/
def colAt (q : Column (inst prog s).μ) : (c : (inst prog s).ColumnId) → Column ((inst prog s).κ c) :=
  fun c ↦ (derived σ prog s c).elim ((layout prog s).read q c) fun f ↦ f q

/-- **The relation of the stack's root** at `σ`: `M3Holds` of the candidate's columns at `σ`. -/
def M3Holds (input : PublicInput) (q : Column (leanIsaμ prog s)) : Prop :=
  ConstraintsVanish (inst prog s) (colAt σ prog s q) ∧ Balanced (inst prog s) (colAt σ prog s q) ∧
    CountsNonzero (inst prog s) (colAt σ prog s q) ∧
    PublicLinesHold (inst prog s) (colAt σ prog s q) input ∧ aux σ (inst prog s) q

instance instDecidableM3Holds (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    Decidable (M3Holds σ prog s input q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- `Bus.leaves` at `σ`: the leaves of the three trees, read off the candidate's columns. -/
def leaves (x : Bus.Data (inst prog s)) (o : ∀ i, TheOracle (inst prog s) i) :
    Fin 3 → CMlPolynomialEval E (inst prog s).μBus :=
  fun k ↦ sideLeaves (inst prog s) (colAt σ prog s (theStack o)) k x.2.1 x.2.2

/-- `Bus.linesRider` at `σ`: the public lines and the Keccak predicate as a rider on no
variable. -/
def linesRider (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    Σ τ : Fin ((inst prog s).μBus + 1), CMlPolynomialEval E τ :=
  ⟨⟨0, Nat.succ_pos _⟩, #v[if PublicLinesHold (inst prog s) (colAt σ prog s q) input ∧
    aux σ (inst prog s) q then 0 else 1]⟩

/-- `Bus.riders` at `σ`: the constraints, and the public lines with the Keccak predicate. -/
def riders (x : Bus.Data (inst prog s)) (o : ∀ i, TheOracle (inst prog s) i) :
    List (Σ τ : Fin ((inst prog s).μBus + 1), CMlPolynomialEval E τ) :=
  constraintRiders (inst prog s) (colAt σ prog s (theStack o)) ++
    [linesRider σ prog s x.1 (theStack o)]

/-- `Bus.afterChallenge` at `σ`. -/
def afterChallenge : Set ((Bus.Data (inst prog s) × ∀ i, TheOracle (inst prog s) i) × Unit) :=
  {p | (∏ x : Fin (2 ^ (inst prog s).μBus), (leaves σ prog s p.1.1 p.1.2 0)[x]) =
      ∏ x : Fin (2 ^ (inst prog s).μBus), (leaves σ prog s p.1.1 p.1.2 1)[x] ∧
    (∏ x : Fin (2 ^ (inst prog s).μBus), (leaves σ prog s p.1.1 p.1.2 2)[x]) ≠ 0 ∧
    ConstraintsVanish (inst prog s) (colAt σ prog s (theStack p.1.2)) ∧
    PublicLinesHold (inst prog s) (colAt σ prog s (theStack p.1.2)) p.1.1.1 ∧
    aux σ (inst prog s) (theStack p.1.2)}

instance instDecidableMemAfterChallenge : DecidablePred (· ∈ afterChallenge σ prog s) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- `Seam.bus` at `σ`: after the bus phase. -/
def busSeam : Set ((((inst prog s).Stmt × BusOut (inst prog s)) × ∀ i, TheOracle (inst prog s) i) ×
    Unit) :=
  {p | (∀ j : (inst prog s).SumcheckTables, ∀ C ∈ (inst prog s).constraints j.1,
      evalMle (virtualTable (inst prog s) (colAt σ prog s (theStack p.1.2)) j.1 C)
        ((inst prog s).lowPoint p.1.1.2.point j) = 0) ∧
    (∀ side, ∑ j : (inst prog s).SumcheckTables,
      formEval (inst prog s) (colAt σ prog s (theStack p.1.2)) (p.1.1.2.forms side j)
        ((inst prog s).lowPoint p.1.1.2.point j) = p.1.1.2.totals side) ∧
    (∀ c ∈ p.1.1.2.columns.toList, Holds (inst prog s) (colAt σ prog s (theStack p.1.2)) c) ∧
    PublicLinesHold (inst prog s) (colAt σ prog s (theStack p.1.2)) p.1.1.1 ∧
    aux σ (inst prog s) (theStack p.1.2)}

instance instDecidableMemBusSeam : DecidablePred (· ∈ busSeam σ prog s) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- `TableSumcheck.inv` at `σ`: the bus phase's column claims and the public lines, and the Keccak
predicate along the challenges drawn so far. -/
def tableInv (ctx : SumcheckRound.Ctx (TableSumcheck.Data (inst prog s)) (TheOracle (inst prog s))
    Unit) (j : ℕ) (c : Vector E j) : Prop :=
  ((∀ cl ∈ ctx.1.1.1.2.columns.toList, Holds (inst prog s) (colAt σ prog s (theStack ctx.1.2)) cl) ∧
    PublicLinesHold (inst prog s) (colAt σ prog s (theStack ctx.1.2)) ctx.1.1.1.1) ∧
    auxStage σ (inst prog s) c.toList (theStack ctx.1.2)

instance instDecidableTableInv (ctx : SumcheckRound.Ctx (TableSumcheck.Data (inst prog s))
    (TheOracle (inst prog s)) Unit) (j : ℕ) (c : Vector E j) : Decidable (tableInv σ prog s ctx j c) :=
  @instDecidableAnd _ _ (@instDecidableAnd _ _ (List.decidableBAll _ _) inferInstance) inferInstance

/-- `TableSumcheck.tableSummand` at `σ`: the sumcheck tables' columns of the candidate at `σ`, and
the formula. -/
def tableSummand : Sumcheck.Virtual E (TableSumcheck.Data (inst prog s)) (TheOracle (inst prog s))
    Unit (inst prog s).τmax (inst prog s).tableColumns where
  tables := fun ctx ↦ table (inst prog s) (colAt σ prog s (theStack ctx.1.2))
  formula := TableSumcheck.formula (inst prog s)

/-- `WireHolds` at `σ`: a claim on an output lane is read on the candidate's derived column at
`σ`. -/
def WireHolds (c : Verifier.ColumnClaim) (q : Column (verifierLayout prog s).stackLog) : Prop :=
  if c.column ∈ keccakOutputColumns then
    ∃ hl : c.point.length = s.τ 5,
      eval₂Mle (colAt σ prog s (toI prog s q)
          (outCol ⟨(c.column - 113) % 25, Nat.mod_lt _ (by norm_num)⟩)).values (algebraMap K E)
        (⟨c.point.toArray, by simpa using hl⟩ : Vector E (s.τ 5)) = c.value
  else StackClaim.Holds (verifierLayout prog s).stackLog (c.stackClaim (verifierLayout prog s)) q

instance instDecidableStackClaimHolds (μ : ℕ) (c : StackClaim) (q : Column μ) :
    Decidable (StackClaim.Holds μ c q) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableWireHolds (c : Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) : Decidable (WireHolds σ prog s c q) := by
  unfold WireHolds
  split
  · exact inferInstanceAs (Decidable (∃ _ : c.point.length = s.τ 5, _))
  · exact inferInstance

end LeanIsa

/-! ## The Keccak reduction -/

section Reduction

variable (h : ℕ)

/-- `KeccakGkr.startDelta` at `σ`, index `m + 2ℓ`: segment `0` of the input state against the
committed middle state, segment `1` of the committed middle state against the claimed `output`. -/
def startDelta (col : ℕ → K) (inst output : List E) (u : ℕ) : E :=
  if u / 2 < 25 then
    (if u % 2 = 0 then stepMle h inst (fun x ↦ laneWord (σ 0 (inState h col 0 x)) (u / 2)) +
        midMle h col inst (u / 2)
      else stepMle h inst (fun x ↦ laneWord (σ 1 (inState h col 1 x)) (u / 2)) +
        output.getD (u / 2) 0)
  else 0

/-- The state twelve rounds into segment `m` at step `x`: segment `m` at `σ` of its committed
input, for `m < 2`. -/
def segEnd (col : ℕ → K) (m x : ℕ) : KeccakState :=
  if hm : m < 2 then σ ⟨m, hm⟩ (inState h col m x) else segState h col m 12 x

/-- `KeccakGkr.statesAt` at depth `0` at `σ`: the states twelve rounds into each segment, as
bits. -/
def endStates (col : ℕ → K) : States := fun m x j ↦ sbit (segEnd σ h col m x) j

end Reduction

end Seg

end
end Recursion

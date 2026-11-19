/-
  RecursionStatement.RefereeCost

  The witness-CI referee's running time, in a counting model: the counted referee, its budget,
  and the statement that it computes the referee within the budget.
-/

module

public import RecursionStatement.Games
public import RecursionStatement.Cost
public import RecursionStatement.Count.Doom.Cert

/-!
# The referee's running time

The referee (`witnessCIReferee`, `RecursionStatement/Games.lean`) is stated as a Lean function.
Its running time is bounded in a counting model: a counted computation (`Counted`,
`RecursionStatement/Count.lean`) carries its value and its number of steps, and
`witnessCIRefereeCounted` is a hand-written counted copy of the referee, every part of it next to
the function it counts, whose value is proved equal to the referee's.

**The model.** One step is one tick of the counted copy: a cell of a list or of a history visited,
built or copied, an event of the verifier's run, a test, a field operation in `E`. The parts taken
from leanVM's compiled programs are priced at their proved budgets, which are in the cost machine's
word operations. The budget is a sum of the two kinds of step; it is not the running time of a
program of leanVM's cost machine. The parts at proved budgets of compiled programs:

* the tree: `treeExtractorBudget L d s`, the budget within which `treeExtractorProgram` outputs it
  (`Recursion.treeExtractorRunningTime`); the guest's seed once (`seedBudget`), and at each node
  its statement's digest (`statementDigestBudget`, as the tree program prices it);
* Keccak-256 of `n` bytes: `⌊n/136⌋ + 1` blocks at `keccakBlockBudget`, the tree program's block
  price; Keccak-f[1600] (an absorption or a squeeze of the verifier's sponge): `keccakFPrice`,
  leanVM's compiled permutation's price;
* the stack's list decoder: `decodePrice μ Lw`, the worst-case price proved for leanVM's compiled
  decoder on `pmSolver` (`decodeStacksPMC_cost_worst`) at a word read in `64` steps a column with
  rows of at most `Lw` words (`Recursion.decodePrice_compiled`), which computes
  `decodeStacks` at admissible shapes;
* a WHIR level's interleaved list decoding: the level's oracle tabulated at its code's columns
  (counted: each lane of a committed word read, its folds four field operations each), and
  leanVM's compiled pruning on the table at `whirPrunePrice c U`, the bound leanVM proves for it
  (`pruneUpToPMC_cost`) on `U ≤ 192` lanes read in `64` steps a column, at every level of every
  admissible ladder (`Recursion.Steps.whirPrune_compiled`, the per-level conditions decided in
  `Recursion/Count/WhirShapes.lean`), at most `whirPruneMax = 2^99`; the decoded list has at most
  the level's Johnson list bound, at most `whirListMax = 2^25` messages;
* the verifier's openings (`openPrice`: the leaves' bytes and their hashes, a hash per sibling),
  the committed words tabulated once (`wordPrice`: the descent at every position), the program's
  bytecode (`bytecodePrice`).

**Priced relations.** Every operation of the relations doom asks of a candidate is priced:
`M3Holds` (`Steps.m3HoldsLeanIsaC`, `RecursionStatement/Count/Rel/LeanIsa.lean`: the stack read
cell by cell, the constraints and flush coordinates evaluated term by term, the permutation test of
the bus quadratic in its tuples, twelve Keccak-f[1600] rounds per step of the Keccak region at
`keccakRoundPrice` each), within `m3LeanIsaPrice` at leanISA's largest polynomial prices
(`leanIsaConstraintMax`, `leanIsaFlushMax`); the bus phase's and the table sumcheck's relations
(`RecursionStatement/Count/Rel/{Bus,Table}.lean`: the leaves' products, the GKR layers with their
riders, the seam, the table's summand), within `busRelPrice`; the public input phase's
(`RecursionStatement/Count/Rel/Pub.lean`), within `pubCandPrice`; the Keccak reduction's column
claims and ring switching's alive condition (`RecursionStatement/Count/Rel/Ring.lean`), within
`keccakRelPrice`, and its families and alive predicates
(`RecursionStatement/Count/Rel/KeccakFam.lean`: the states after each round, the start's deltas,
the claims, the openings), within
`keccakFamPrice`; a decoded stack's agreement with the committed word, its encoding in the novel
basis (`RecursionStatement/Count/Rel/Encode.lean`). At each WHIR level the decoded messages'
closeness to the oracle on the listed columns, their claims and their out-of-domain values are
counted (`RecursionStatement/Count/Doom/WhirList.lean`), and the weights are counted from
first-order descriptions (`RecursionStatement/Count/Doom/WhirWeight.lean`): the stacked opening's
claims, and with every state the glued weights, an out-of-domain point's equality weight or a
level's induced query weight; the running weight at a point is within `whirWPrice`. A test before
a doom is priced by its operation count, a length test against `k` at most `k + 1` cells visited.

**Prices set in this repository.** These prices are set by a constant or a formula in this
repository and are not derived from a counted computation:

* Keccak: a Keccak-f[1600] round at `keccakRoundPrice = 1000` and a segment at `segmentPrice`
  (`Count/Rel/M3.lean`); the bit-level helpers of `Count/Rel/KeccakFam.lean` (the bit tests at
  `10` and `30`, a lane word at `30`, `embEvalC` at `120`, the slot weight at `1700`);
* the bus: `fingerprintC` at `200`, the expressions with the padding indicator `padInd`,
  `layerTableC`, `childPointC`, `lowPointC` (`Count/Rel/Bus.lean`), a bus entry at
  `busEntryPrice = 40` and the column sort at `sortPrice`;
* the table sumcheck: the weights and positions of `Count/Rel/Table.lean`;
* the public input and the Keccak reduction: `outLanesPrice`, a placement at `167`
  (`Count/Rel/Pub.lean`, `Count/Rel/Ring.lean`, `Count/Rel/KeccakFam.lean`), membership in
  `keccakOutputColumns` at `26`, `vecOf` (`Count/Doom/Pub.lean`);
* the stack's root: `stackShapeB`, the Johnson threshold test (`Count/Doom/Pub.lean`), the stack
  claims at `240` per claim and `200` (`stackClaims`);
* the WHIR levels: `quadOKB` at `20`, `shapeOKB`, `gluePriced`, the commitments of a history at a
  step per event (`commits h`, `Count/Doom/Whir.lean`), and the leaf of leanVM's interpolation
  model raised to `13000·r³` and `40000·r²` (`whirPrices`);
* the counted verifier's computation between events: the field helpers of
  `Count/Verifier/Basic.lean` and the prices of `Count/Verifier/` (the layout at the bytecode's
  length and `2^24`, the ladder at `1000`, `busLayoutPrice`, `accPrice`, `termsPrice`,
  `weightsPrice`, `enforcedPrice`, `gluePrice`, `finalPrice`, `basisPrice`, `keccakOpenPrice`,
  `firstPrice`);
* the checker: `descendPrice`, `pairsPrice`, `keccak256Price` and `sameDigestB`
  (`Count/Check.lean`);
* the constants of `doomBound`: `474204`, `3000`, `100 + 10`, `20·2^12`.

**The verifier's computation.** The checker's runs of the verifier and the doom's walks are on a
counted copy of leanVM's verifier program (`CProgram`, `RecursionStatement/Count/Verifier/`) whose
erasure is leanVM's program (`Recursion.CV.erase_leanVmVerifierProgramC`): its computation between
two of its events is counted at its operation count. It spends at most `verifierLead` steps before
its first event and `gapMax = 2^40` more per event (`Recursion.CV.pays_leanVmVerifierProgramC`),
and each sub-program the doom walks at most `gapMax` before its first event and per event.

**The walk's values.** Three values the doom writes by their definitions are the values the walk
of the verifier returns, which the counted programs computing them charge: the layout at the
announced sizes `s`, `verifierLayout prog s` (`Recursion.Steps.readAnnouncedSizesC_layout`), the
bus phase's result `w.result layout` after its reads `w`
(`Recursion.Steps.verifyBusBalanceC_retSplit`), and the public input's claims
`pubClaims layout publicInput r` at its challenge `r` (`Recursion.Steps.publicInputPhaseC_retSplit`).
The arguments the doom computes between the parts of the verifier it walks (a sumcheck round's
next claim, the Keccak reduction's first claim, a WHIR level's ladder, enforced sum and next
state) are not charged in the doom.

**The budget.** At a node with proof `π`, a history has at most `eventsBound π` events (the
verifier's run costs at most `leanVmCost` quarters, and reads one phase per opening), and the
committed words' rows at most `bytesSize` of the listed inputs. leanVM's doom at a prefix is within
`doomBound prog N Lw` at `N = histBound π`, the events weighted by `gapMax + 1` for the
computation between them (`Recursion.Steps.leanVmDoom_le`): the walk and the extensions of the
history per event, `doomK N`, and the phases' constant: three times the stack's candidates
(`stackCandPrice Lw`: leanVM's compiled decoder at `decodePrice 30 Lw`, and per candidate its
agreement with the committed word), three WHIR list tests (`whirListPrice N Lw whirWPrice`: the
listed columns, leanVM's compiled pruning at `whirPruneMax`, and per decoded message, of at most
`whirListMax`, its closeness, its claim against the running weight and its out-of-domain values),
the WHIR weights (`whirWeightPrice`: the stack claims on at most `2^12` candidates, the sums of the
last level and of the tail), and per candidate of at most `2^12` the relations above
(`m3LeanIsaPrice`, `busRelPrice`, `pubCandPrice 548`, `keccakRelPrice + 2·keccakFamPrice`). The
escape checker at the node is within `checkerBudget` at that bound
(`Recursion.Steps.escapeCheck_steps_le`), its runs of the verifier and the programs after a
history within the verifier's lead and `gapMax` per event. The referee's budget
(`refereeBudget d o`) is the tree's, the seed, and the sum over the tree's nodes of the node's
budget (`nodeRefereeBudget`). It is not a closed form in the sizes of the adversary's output: it is
a sum over the extracted tree, and a node's term depends on the decoded child proof, through its
number of openings, and on the decoded statement's size. Its dominant term is the three WHIR list tests of `doomBound`: per pair of the at most
`whirListMax = 2^25` decoded messages of a level, the closeness of each on the listed columns, about
`2^99.4` steps (`whirClosePrice`), so about `2^150.4` a test and `2^152` a doom; the checker
evaluates the doom twice at each of at most `eventsBound π + 1` prefixes, `leanVmCost + 1 = 50690` and
one per phase of the proof's openings, about `2^168.6` at a node. The referee decides the witness
game, and its proved budget is too large for it to count as an efficient test of the assumption.

**`WitnessCIRefereeRunningTime`**: for every depth and output, the counted referee's value is
`witnessCIReferee compiledGuestWitnessDecoder d o` and it takes at most `refereeBudget d o` steps.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion.Counted

@[expose] public section

/-- **leanVM's doom at a prefix**, on histories of at most `N` events with rows of at most `Lw`
words: the walk and extensions per event, and the phases' constant. -/
def doomBound (prog : LeanIsaProgram) (N Lw : ℕ) : ℕ :=
  (N + 1) * Steps.doomK N + Steps.bytecodePrice prog + 9 * N + 3 * Steps.stackCandPrice Lw +
    3 * Steps.whirListPrice N Lw Steps.whirWPrice + Steps.whirWeightPrice + 2 ^ 30 + 20 * 2 ^ 12 +
    474204 + 32 * (3 * N + 4) +
    2 ^ 12 * (Steps.m3LeanIsaPrice Steps.leanIsaConstraintMax Steps.leanIsaFlushMax + 1 + 1) +
    2 * (2 ^ 12 * (Steps.pubCandPrice 548 + 1) + Steps.outLanesPrice + (165 ^ 2 + 2 * 165 + 1) +
      3000) + 2 ^ 12 * (Steps.keccakRelPrice + 2 * Steps.keccakFamPrice + 100 + 10) +
    2 ^ 12 * Steps.busRelPrice

/-- **The escape checker's budget at a node**: its statement's digest, and the checker at the
doom's bound, at most `eventsBound π` events weighted by `gapMax + 1` (`histBound π`) and rows of
the listed inputs' size. -/
def nodeRefereeBudget (L : List Bytes) (n : TreeNode) : ℕ :=
  statementDigestBudget (n.statement.claims.xmss.length + n.statement.claims.sphincs.length)
      n.statement.deferredClaim.cells.length +
    Steps.checkerBudget Guest.guestProgram L n.proof
      (doomBound Guest.guestProgram (Steps.histBound n.proof)
        (Steps.bytesSize (Steps.keysOf Guest.guestProgram L)))

/-- **The escape game at a node, counted**: the node's public input, then the escape checker at
leanVM's doom. -/
def nodeEscapeCounted (L : List Bytes) (n : TreeNode) : Counted Bool := do
  let input ← priced (statementDigestBudget
    (n.statement.claims.xmss.length + n.statement.claims.sphincs.length)
    n.statement.deferredClaim.cells.length) (nodeInput n.statement)
  Steps.escapeCheck Guest.guestProgram input (Steps.leanVmDoom Guest.guestProgram input) L n.proof

/-- **The witness-CI referee, counted**: the tree at the tree program's budget, the guest's seed,
and the escape game at every node. -/
def witnessCIRefereeCounted (d : ℕ) (o : TreeOutput) : Counted Bool := do
  let nodes ← priced (treeExtractorBudget o.list d o.statement)
    (o.tree Cost.compiledGuestWitnessDecoder d)
  tick seedBudget
  Counted.any nodes (nodeEscapeCounted o.list)

/-- **The referee's budget**: the tree's, the seed, and each node's. -/
def refereeBudget (d : ℕ) (o : TreeOutput) : ℕ :=
  treeExtractorBudget o.list d o.statement + seedBudget +
    ((o.tree Cost.compiledGuestWitnessDecoder d).map fun n ↦ nodeRefereeBudget o.list n + 1).sum + 1

/-- **The referee's running time**: the counted referee computes `witnessCIReferee` at leanVM's
compiled guest decoder, within `refereeBudget`. -/
def WitnessCIRefereeRunningTime : Prop :=
  ∀ d o, (witnessCIRefereeCounted d o).val = witnessCIReferee Cost.compiledGuestWitnessDecoder d o ∧
    (witnessCIRefereeCounted d o).steps ≤ refereeBudget d o

end
end Recursion

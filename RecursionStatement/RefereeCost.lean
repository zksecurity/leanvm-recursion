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
Its running time is counted in a model: a counted computation (`Counted`,
`RecursionStatement/Count.lean`) carries its value and its number of steps, and the referee is
written as one (`witnessCIRefereeCounted`), every part of it next to the function it counts.

**The model.** A step is one operation of the counted code: a cell of a list or of a history
visited, built or copied, an event of the verifier's run, a test. The parts priced as a whole are
priced by bounds proved for programs of leanVM's cost machine or by their own costs:

* the tree: `treeExtractorBudget L d s`, the budget within which `treeExtractorProgram` outputs it
  (`Recursion.treeExtractorRunningTime`); the guest's seed once (`seedBudget`), and at each node
  its statement's digest (`statementDigestBudget`, as the tree program prices it);
* Keccak-256 of `n` bytes: `⌊n/136⌋ + 1` blocks at `keccakBlockBudget`, the tree program's block
  price; Keccak-f[1600] (an absorption or a squeeze of the verifier's sponge): `keccakCost`,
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

**Counted relations.** `M3Holds` asked of a candidate is counted (`Steps.m3HoldsLeanIsaC`,
`RecursionStatement/Count/Rel/LeanIsa.lean`): the stack read cell by cell, the constraints and
flush coordinates evaluated term by term, the permutation test of the bus quadratic in its tuples,
twelve Keccak-f[1600] rounds per step of the Keccak region at `keccakRoundPrice` each, within
`m3LeanIsaPrice` at leanISA's largest polynomial prices (`leanIsaConstraintMax`,
`leanIsaFlushMax`). The public-input phase's relations are counted
(`RecursionStatement/Count/Rel/Pub.lean`): per candidate the program's claims on the stack (a
stack claim's equality weight at every position, or a `KECCAK` output lane's column and its
extension), the public lines, and the Keccak predicate along the point (`auxAtC`, every lane's
difference folded on the bound coordinates), within `pubCandPrice`. The Keccak reduction's
column claims on a candidate and ring switching's alive condition are counted
(`RecursionStatement/Count/Rel/Ring.lean`: the claims' stack claims, the `64` slices of `QKECCAK`
extended at the point, their errors under the staged Frobenius map and the twisted sums), within
`keccakRelPrice`.

**Oracle calls**, one step each: the evaluations of leanVM's specification that doom asks of a
candidate or of the values read, its other relations (the bus, GKR and table relations, the
stacked opening's and the WHIR levels' stack claims), the Keccak reduction's families, the
running weights and claim sums of the WHIR levels, a decoded stack's agreement with the committed
word, and per
decoded message of a WHIR level its closeness to the oracle on the listed columns with its claim
(`Viol`) or per pair of messages their out-of-domain values (`OodSep`); and the verifier's
computation between two of its events.

**The budget.** At a node with proof `π`, a history has at most `eventsBound π` events (the
verifier's run costs at most `leanVmCost` quarters, and reads one phase per opening), and the
committed words' rows at most `bytesSize` of the listed inputs. leanVM's doom at a prefix is within
`doomBound prog N Lw` (`Recursion.Steps.leanVmDoom_le`): the walk and the extensions of the history
per event, `doomK N`, and the phases' constant, whose largest term is `3·stackCandPrice Lw`
(`stackCandPrice Lw = decodePrice 30 Lw + 2^12·(2·2^28 + 5) + 2^12 + 3`, `decodePrice 30 Lw =
(64 + 12·Lw)·2^28 + 2^82 − 2^75`), and `3·whirListPrice N Lw`, three WHIR list tests
(`whirListPrice N Lw = 2^28·(192·(N + 3·Lw + 13) + 8) + 2^28 + 2^99 + 2^25 + 4 + 2^25·(2^26 + 2) +
1`), and `M3Holds` on each of at most `2^12` candidates. The escape checker at the node is within `checkerBudget` at
that bound (`Recursion.Steps.escapeCheck_steps_le`). The referee's budget (`refereeBudget d o`) is
the tree's, the seed, and the sum over the tree's nodes of the node's budget
(`nodeRefereeBudget`), in closed form in the node's proof, the list and the statement's sizes.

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
doom's bound, at most `eventsBound π` events and rows of the listed inputs' size. -/
def nodeRefereeBudget (L : List Bytes) (n : TreeNode) : ℕ :=
  statementDigestBudget (n.statement.claims.xmss.length + n.statement.claims.sphincs.length)
      n.statement.deferredClaim.cells.length +
    Steps.checkerBudget Guest.guestProgram L n.proof
      (doomBound Guest.guestProgram (Steps.eventsBound n.proof)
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

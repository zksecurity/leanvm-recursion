/-
  RecursionStatement.Count.Rel.LeanIsa

  The leanISA stack read cell by cell, its boundary blocks built, and `M3Holds` on a candidate,
  counted.
-/

module

public import RecursionStatement.Count.Rel.M3
public import LeanVM.Protocol.LeanIsa

/-!
# The leanISA stack, counted

* `stackOrderC`: the committed columns in stacking order (`stackOrder`), the columns filtered and
  merge-sorted, at most a comparison per pair of columns;
* `offsetC so b`: the offset of block `b` (`Blocks.offset`), the heights of the blocks before it,
  each a lookup in the stack order and a power of two by squaring;
* `leanIsaCellC so q`: a cell of a column of the leanISA instance, read off the stack `q`: a
  committed column at its block's offset, a `KECCAK` input lane or spare column at its slot of
  `QKECCAK`, an output lane as its lane of the second segment of Keccak-f[1600] on the state the
  region's slots `25 … 49` hold (`Recursion.Steps.leanIsaCellC_readsAs`);
* `idxColumnC`, `entryColumnC`, `boundaryC`: the boundary blocks' known tables, the index column
  `g^i` a power by squaring per cell, a bytecode column an instruction's bus entry per cell
  (`busEntryPrice`), and the six blocks assembled (`boundaryPrice`);
* `m3HoldsLeanIsaC prog s input q`: the stack order and the boundary blocks once, then
  `m3HoldsC` on the reader.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa CPoly CompPoly Recursion.Counted

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes)

/-- **The stack order**: the columns filtered, and merge-sorted by height, at most a comparison per
pair of columns. -/
def stackOrderC : Counted (List Col) :=
  priced (columns.length ^ 2 + 2 * columns.length + 1) (stackOrder prog s)

/-- **A column's block** in the stack order `so`: a pass over the order. -/
def blockIdxC (so : List Col) (c : Col) : Counted ℕ := priced (2 * so.length + 1) (so.idxOf c)

/-- **The offset of block `b`** of the stack order `so`: per block before it, its column looked
up and the power of two of its height. -/
def offsetC (so : List Col) (b : ℕ) : Counted ℕ :=
  sumRange b fun c ↦
    if h : c < so.length then do
      tick (c + 1)
      Counted.pow 2 (kappa prog s so[c])
    else step 0

/-- **A cell of the leanISA stack `q`**, counted, the stack order `so` given: the column
classified, its block's offset, and the read; an output lane's state of `25` words and the
segment. -/
def leanIsaCellC (so : List Col) (q : Column (leanIsaμ prog s)) (c : Col)
    (x : Fin (2 ^ kappa prog s c)) : Counted K := do
  tick 4
  if hO : IsOut c then do
    let kb ← blockIdxC so keccakCol
    let off ← offsetC prog s so kb
    let st ← ofFn 25 fun l ↦
      priced 5 (q.values.toArray.getD (x.val + 2 ^ s.τ 5 * (25 + l.val) + off) 0).lane
    let seg ← keccakSegmentC 1 st
    step (stateLanes seg ⟨c.2.val - 40, by have := hO.2.2; omega⟩)
  else if IsVirtual c then do
    let kb ← blockIdxC so keccakCol
    let off ← offsetC prog s so kb
    priced 5 (q.values.toArray.getD (x.val + 2 ^ s.τ 5 * (qSlot c).val + off) 0)
  else do
    let b ← blockIdxC so c
    let off ← offsetC prog s so b
    priced 2 (q.values.toArray.getD (x.val + off) 0)

/-- **The index column** `g^i` on `κ` variables: a power by squaring per cell. -/
def idxColumnC (κ : ℕ) : Counted (Column κ) := do
  let v ← ofFn (2 ^ κ) fun i ↦ Counted.pow g i.val
  step ⟨v⟩

/-- **The steps of an instruction's bus entry** (`busEntry`): the instruction read, its opcode's
code and its thirteen words, its flags. -/
def busEntryPrice : ℕ := 40

/-- **Bytecode column `k`**: per instruction its bus entry. -/
def entryColumnC (k : Fin 13) : Counted (Column prog.logSize) := do
  let v ← ofFn (2 ^ prog.logSize) fun i ↦ priced busEntryPrice (busEntry (prog.instructions i))[k]
  step ⟨v⟩

/-- **The boundary blocks**, at given known tables: `boundary` with its index columns `mem`
and `byc` and its bytecode columns `ent`. -/
def boundaryWith (mem : Column s.logMem) (byc : Column prog.logSize)
    (ent : Fin 13 → Column prog.logSize) : List (BoundaryBlock (shape prog s)) :=
  let entries : List (Coord (shape prog s) prog.logSize) :=
    (List.finRange 13).map fun k ↦ .known (ent k)
  [⟨0, .push, coords [.const (channelSep StatePush.toRaw), .const 1, .const 1]⟩,
    ⟨s.logMem, .push, coords [.const (channelSep MemPush.toRaw), .known mem,
      .const 1, .committed (memCol 0) rfl, .committed (memCol 1) rfl, .committed (memCol 2) rfl]⟩,
    ⟨prog.logSize, .push, coords ([.const (channelSep BytecodePush.toRaw),
      .known byc, .const 1] ++ entries)⟩,
    ⟨0, .pull, coords [.const (channelSep StatePull.toRaw), .const prog.pcFinal, .const 1]⟩,
    ⟨s.logMem, .pull, coords [.const (channelSep MemPull.toRaw), .known mem,
      .committed (memCol 3) rfl, .committed (memCol 0) rfl, .committed (memCol 1) rfl,
      .committed (memCol 2) rfl]⟩,
    ⟨prog.logSize, .pull, coords ([.const (channelSep BytecodePull.toRaw),
      .known byc, .committed bfcntCol rfl] ++ entries)⟩]

/-- **The steps of assembling the boundary blocks** from their tables: the six channel separators,
the final `pc` a power by squaring of at most `31` bits, the `96` coordinates. -/
def boundaryPrice : ℕ := 600

/-- **The boundary blocks**, counted: the two index columns, the thirteen bytecode columns, and
the blocks assembled. -/
def boundaryC : Counted (List (BoundaryBlock (shape prog s))) := do
  let mem ← idxColumnC s.logMem
  let byc ← idxColumnC prog.logSize
  let ent ← ofFn 13 (entryColumnC prog)
  priced boundaryPrice (boundaryWith prog s mem byc ent.get)

/-- **`M3Holds` on a leanISA stack**, counted, at the instance `I` read as leanISA's (its
columns, boundary blocks and public lines are leanISA's): the stack order and the boundary blocks,
then the counted relation on the counted reader. -/
def m3HoldsLeanIsaC (input : PublicInput) (q : Column (leanIsaμ prog s)) : Counted Bool := do
  let so ← stackOrderC prog s
  let bd ← boundaryC prog s
  m3HoldsC (leanIsaInstance prog s) (leanIsaCellC prog s so q) bd input

/-! ## Prices

At sizes whose stack has at most `30` variables: the leanISA instance has `9` tables of at most
`92` columns and `2^30` rows, `165` columns in all, at most `2` constraints, `56` flushes and `27`
count columns per table (`Recursion/Count/Rel/LeanIsaTables.lean`, decided by the kernel), `6`
boundary blocks and `3` public lines; its polynomials' prices are at most `leanIsaConstraintMax`
and `leanIsaFlushMax`, the largest over its tables. -/

/-- **The largest price of a leanISA constraint polynomial** at a point. -/
@[irreducible] def leanIsaConstraintMax : ℕ :=
  ((List.finRange 9).map fun j ↦ ((constraints j).map polyPrice).foldl max 0).foldl max 0

/-- **The largest price of a leanISA flush coordinate** at a point. -/
@[irreducible] def leanIsaFlushMax : ℕ :=
  ((List.finRange 9).map fun j ↦
    ((flushes j).map fun f ↦ (f.2.toList.map polyPrice).foldl max 0).foldl max 0).foldl max 0

/-- **The largest price of a polynomial of a leanISA form** at a point: a flush coordinate, the
constant `1` or a variable of a table. -/
@[irreducible] def leanIsaFormMax : ℕ :=
  ((List.finRange 9).map fun j ↦ max (polyPrice (1 : CMvPolynomial (width j) K))
    (((List.finRange (width j)).map fun c ↦
      polyPrice (CMvPolynomial.X c : CMvPolynomial (width j) K)).foldl max 0)).foldl max
    leanIsaFlushMax

/-- **A cell of the leanISA stack**: the column classified, a pass over the stack order of at
most `165` columns, the offset (per block before it a lookup and a power of two of a height of at
most `30`), and an output lane's `25` words and segment. -/
def cellPrice : ℕ := 4 + (2 * 165 + 1) + (165 * 229 + 1) + (25 * 6 + 1) + segmentPrice + 1

/-- **The boundary blocks built**: two index columns of at most `2^30` powers of `g`, thirteen
bytecode columns of at most `2^30` bus entries, and the assembly. -/
def boundaryBuildPrice : ℕ :=
  2 * (2 ^ 30 * 64 + 1 + 1) + (13 * (2 ^ 30 * (busEntryPrice + 1) + 1 + 1 + 1) + 1) +
    boundaryPrice

/-- **`M3Holds` on a leanISA stack**, its polynomials priced at most `Pc` and `Pf`: the stack
order, the boundary blocks, and `m3Price` at the leanISA instance's sizes. -/
def m3LeanIsaPrice (Pc Pf : ℕ) : ℕ :=
  165 ^ 2 + 2 * 165 + 1 + (boundaryBuildPrice + m3Price cellPrice (2 ^ 30) 92 9 2 Pc 56 Pf 27 6 3)

end
end Recursion.Steps

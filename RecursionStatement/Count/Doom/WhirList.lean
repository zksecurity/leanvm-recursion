/-
  RecursionStatement.Count.Doom.WhirList

  The lists of a WHIR level, counted: the oracle's lanes, the interleaved list decoder, and the
  level's two list tests.
-/

module

public import RecursionStatement.Count
public import RecursionStatement.Doom.WhirInv
public import RecursionStatement.Count.Rel.Encode

/-!
# The WHIR lists, counted

Each definition counts the function of `RecursionStatement/Doom/WhirList.lean`,
`RecursionStatement/Doom/WhirInv.lean` or leanVM's WHIR soundness of the same name, or with `C`
for its counted version:

* `laneOIC`: a lane of a commitment's word at a column (`laneOI`): the commitment found, the
  word's row read (one step: the word is tabulated when it is committed), its lanes built, the
  lane found;
* `foldsNC`: the folds of a lane oracle (`foldsN`), four field operations per fold of two halves;
* `limbColC`: a column of the limbs of an `E`-oracle (`limbWord`, `natOracle`);
* `decodeLanesC`: the interleaved list decoder at a level (`decodeMsgs`): the oracle's limbs
  tabulated at the code's columns, leanVM's compiled pruning on the table at its proved price
  (`whirPrunePrice`, `Recursion.Steps.whirPrune_compiled`), the survivors' lanes, a decoded
  message read off them (`msgC`);
* `listedOC`: the listed columns of a commitment (`listedO`), a row's length read per column;
* `violC`, `oodSepC`: `Viol` and `OodSep` at a level: the decoded list, and per message its
  closeness to the oracle on the listed columns (`closeBC`, its encoding at every listed column,
  `RecursionStatement/Count/Rel/Encode.lean`) and its claim against a counted weight
  (`wClaimSumC`), or per pair of messages their closeness, their equality and their out-of-domain
  values (`oodValC`).

`listedPrice N Lw` bounds the listed columns, and `whirTestPrice N Lw W` either test, the weight
within `W` steps at a point, at every level of every admissible ladder, on at most `N` commitments
with rows of at most `Lw` words (`Recursion.Steps.listedOC_steps_le`,
`Recursion.Steps.violC_level_le`, `Recursion.Steps.oodSepC_level_le`); `whirListPrice N Lw W` is
their sum.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile
open Recursion.Doom
open Recursion.Counted (step priced)

@[expose] public section

/-- **A lane of a commitment's word, counted** (`laneOI i cs j v`): the commitment found, a step
per commitment before it; the word's row read, one step; its lanes, two steps a word; lane `j`
found, a step per lane before it. -/
def laneOIC (i : ℕ) (cs : List (ℕ × ℕ × Word)) (j v : ℕ) : Counted E := do
  let c ← priced (min i cs.length + 1) cs[i]?
  let row ← step ((c.map fun c ↦ c.2.2).getD (fun _ ↦ []) v)
  let lanes ← priced (2 * row.length + 1) (lanesOf i row)
  priced (min j lanes.length + 1) (lanes.getD j 0)

/-- **`foldsN`, counted**: a fold binds the low lane bit, four field operations on the two
halves. -/
def foldsNC : List E → (ℕ → ℕ → Counted E) → ℕ → ℕ → Counted E
  | [], O => O
  | c :: s, O => foldsNC s fun j v ↦ do
      let a ← O (2 * j) v
      let b ← O (2 * j + 1) v
      priced 4 ((1 - c) * a + c * b)

/-- Lane `j` of an `E`-oracle on `n` columns at column `v`, counted: limb `j mod 3` of row
`⌊j / 3⌋`, `0` past the columns. -/
def limbC (n : ℕ) (F : ℕ → ℕ → Counted E) (v j : ℕ) : Counted K :=
  (if v < n then F (j / 3) v else step 0) >>= fun x ↦
    step (x.limb ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩)

/-- **A column of an `E`-oracle's limbs, counted** (`limbWord m (natOracle O) v`, the oracle on
`m` row bits and `n` columns): limb `l` of row `r` is lane `3r + l`, the lanes listed last
first. -/
def limbColC (n m : ℕ) (F : ℕ → ℕ → Counted E) (v : ℕ) : Counted (List K) := do
  let js ← Counted.range (3 * 2 ^ m)
  let col ← Counted.map (limbC n F v) js
  priced (col.length + 1) col.reverse

/-- **The interleaved list decoder at a level, counted** (`decodeMsgs`): the oracle's limbs
tabulated at each of the code's columns, leanVM's compiled pruning on the table at
`whirPrunePrice`, each survivor's lanes. -/
def decodeLanesC (c : Params.Cert) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    Counted (List (List (Array K))) := do
  let vs ← Counted.range (2 ^ (c.κ + c.R))
  let T ← Counted.map (limbColC (2 ^ (c.κ + c.R)) m F) vs
  let st ← priced (whirPrunePrice c (3 * 2 ^ m))
    (Extraction.pruneUpTo c.κ c.R (certThr c) (fun v ↦ T.getD v []) (3 * 2 ^ m))
  priced (st.length + 1) (st.map fun s ↦ s.1)

/-- **A listed column**, counted: its row found, and its length against the width `wd`. -/
def listedColC (i : ℕ) (cs : List (ℕ × ℕ × Word)) (wd : ℕ) {n : ℕ} (v : Fin n) : Counted Bool := do
  let row ← priced (min i cs.length + 2) (wordOf cs i v.val)
  priced (row.length + 1) (decide (row.length = wd))

/-- **The listed columns of a commitment, counted** (`listedO`): the commitment's row width, and
each column's test. -/
def listedOC (i : ℕ) (cs : List (ℕ × ℕ × Word)) (n : ℕ) : Counted (Finset (Fin n)) := do
  let wd ← priced (min i cs.length + 1) ((cs[i]?.map fun c ↦ c.2.1).getD 0)
  let vs ← priced (n + 1) (List.finRange n)
  let ls ← Counted.filter (listedColC i cs wd) vs
  priced (ls.length + 1) ls.toFinset

/-- **A row of the level's oracle at a column**, counted: the row's index, and the entry. -/
def oracleC {m n : ℕ} (F : ℕ → ℕ → Counted E) (u : Fin m → Bool) (x : Fin n) : Counted E := do
  let j ← priced (2 * m + 1) (bitsToNat u)
  F j x.val

/-- **A decoded message close to the oracle**, counted: `closeB` of the oracle and the message's
encoding on the listed columns. -/
def closeMsgC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (cs : List (Array K)) : Counted Bool :=
  closeBC (certThr c) Λ (oracleC F) fun u x ↦ encC c.κ c.R (fun w ↦ msgC m c.κ cs u w) x

/-- **A weight's sum against a message** (`claimSum`), counted: per point of the two cubes its
coordinates, the weight there, the message, and a product. -/
def wClaimSumC {m κ : ℕ} (Φ : List E → Counted E)
    (g : (Fin m → Bool) → (Fin κ → Bool) → Counted E) : Counted E :=
  Counted.sumCube m fun u ↦ Counted.sumCube κ fun x ↦ do
    let p ← priced (m + κ + 1) (bitsL u ++ bitsL x)
    let v ← Φ p
    let a ← g u x
    priced 2 (v * a)

/-- **`Viol` at a level, counted** (`Doom.violC` at the oracle `rowsOf m F`): the decoded list,
and per message its closeness to the oracle on the listed columns, then its claim. -/
def violC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (Φ : List E → Counted E) (σ : E) : Counted Bool := do
  let ls ← decodeLanesC c m F
  Counted.all ls fun cs ↦ orC (notC (closeMsgC c Λ m F cs)) (do
    let v ← wClaimSumC Φ (fun u x ↦ msgC m c.κ cs u x)
    step (decide (v ≠ σ)))

/-- **`OodSep` at a level, counted** (`Doom.oodSepC` at the oracle `rowsOf m F`): the decoded
list, and per pair of messages their closeness, their equality and their out-of-domain values. -/
def oodSepC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (z : List E) : Counted Bool := do
  let ls ← decodeLanesC c m F
  Counted.all ls fun cs ↦ Counted.all ls fun cs' ↦
    orC (orC (orC (notC (closeMsgC c Λ m F cs)) (notC (closeMsgC c Λ m F cs')))
      (msgEqC (fun u x ↦ msgC m c.κ cs u x) (fun u x ↦ msgC m c.κ cs' u x))) (do
      let a ← oodValC z (fun u x ↦ msgC m c.κ cs u x)
      let b ← oodValC z (fun u x ↦ msgC m c.κ cs' u x)
      step (decide (a ≠ b)))

/-- **The decoded list at a level** of an admissible ladder, on at most `N` commitments with rows
of at most `Lw` words: the table's `2^28` columns of at most `192` lanes, each lane folded from
at most `64` lanes of the word, the pruning, the messages. -/
def whirDecodePrice (N Lw : ℕ) : ℕ :=
  2 ^ 28 * (192 * (N + 3 * Lw + 13) + 8) + 2 ^ 28 + whirPruneMax + whirListMax + 4

/-- **A message's closeness** at a level of an admissible ladder: at most `2^28` columns, `2^6`
rows of at most `192·(N + 3·Lw + 13)` steps an entry, messages of `2^28` coefficients. -/
def whirClosePrice (N Lw : ℕ) : ℕ := closePrice 28 6 28 (13 + 192 * (N + 3 * Lw + 13))

/-- **A weight's sum against a message** of `2^m` rows of `2^κ` coefficients, the weight within
`W` steps at a point and the message within `G` steps at an entry. -/
def wClaimPrice (m κ W G : ℕ) : ℕ := 2 ^ m * (2 ^ κ * (m + κ + 1 + W + G + 2 + 1) + 1 + 1) + 1

/-- **A level's list test**, `Viol` or `OodSep`, the weight within `W` steps at a point: the
decoded list, and per message its closeness and claim, per pair of messages their closeness,
equality and out-of-domain values. -/
def whirTestPrice (N Lw W : ℕ) : ℕ :=
  whirDecodePrice N Lw + whirListMax * (whirListMax * (2 * whirClosePrice N Lw + msgEqPrice 6 28 +
    2 * oodPrice 6 28 + 12) + whirClosePrice N Lw + wClaimPrice 6 28 W (msgPrice 6 28) + 12) + 1

/-- **The listed columns of a commitment**, at most `2^28` columns. -/
def listedPrice (N Lw : ℕ) : ℕ :=
  N + 1 + (2 ^ 28 + 1) + (2 ^ 28 * (N + 2 + (Lw + 1) + 1) + 1) + (2 ^ 28 + 1)

/-- **A level's listed columns and list test.** -/
def whirListPrice (N Lw W : ℕ) : ℕ := listedPrice N Lw + whirTestPrice N Lw W

end
end Recursion.Steps

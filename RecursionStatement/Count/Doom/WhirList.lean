/-
  RecursionStatement.Count.Doom.WhirList

  The lists of a WHIR level, counted: the oracle's lanes, the interleaved list decoder, and the
  level's two list tests.
-/

module

public import RecursionStatement.Count
public import RecursionStatement.Doom.WhirInv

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
* `decodeMsgsC`: the interleaved list decoder at a level (`decodeMsgs`): the oracle's limbs
  tabulated at the code's columns, leanVM's compiled pruning on the table at its proved price
  (`whirPrunePrice`, `Recursion.Steps.whirPrune_compiled`), the survivors' messages read back;
* `violC`, `oodSepC`: `Viol` and `OodSep` at a level, the decoded list counted and each
  decoded message's test (its closeness to the oracle on the listed columns and its claim, or a
  pair's out-of-domain values) one oracle call.

`whirListPrice N Lw` bounds either test at every level of every admissible ladder, on at most `N`
commitments with rows of at most `Lw` words (`Recursion.Steps.violC_level_le`,
`Recursion.Steps.oodSepC_level_le`).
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
`whirPrunePrice`, each survivor's message. -/
def decodeMsgsC (c : Params.Cert) (m : ℕ) (F : ℕ → ℕ → Counted E) :
    Counted (List ((Fin m → Bool) → (Fin c.κ → Bool) → E)) := do
  let vs ← Counted.range (2 ^ (c.κ + c.R))
  let T ← Counted.map (limbColC (2 ^ (c.κ + c.R)) m F) vs
  let st ← priced (whirPrunePrice c (3 * 2 ^ m))
    (Extraction.pruneUpTo c.κ c.R (certThr c) (fun v ↦ T.getD v []) (3 * 2 ^ m))
  priced (st.length + 1) (st.map fun s ↦ msgOfLanes m c.κ s.1)

/-- **`Viol` at a level, counted** (`Doom.violC` at the oracle `rowsOf m F`): the decoded list,
and each message's closeness and claim an oracle call. -/
def violC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (Φ : List E → E) (σ : E) : Counted Bool := do
  let gs ← decodeMsgsC c m F
  Counted.all gs fun g ↦ step (!closeB (certThr c) Λ
    (fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Whir.Sound.rowsOf m (fun j v ↦ (F j v).val) u x)
    (fun u ↦ enc c.κ c.R (g u)) || decide (claimSum Φ g ≠ σ))

/-- **`OodSep` at a level, counted** (`Doom.oodSepC` at the oracle `rowsOf m F`): the decoded
list, and each pair's closeness and out-of-domain values an oracle call. -/
def oodSepC (c : Params.Cert) (Λ : Finset (Fin (2 ^ (c.κ + c.R)))) (m : ℕ)
    (F : ℕ → ℕ → Counted E) (z : List E) : Counted Bool := do
  let L ← decodeMsgsC c m F
  let Q' := fun u (x : Fin (2 ^ (c.κ + c.R))) ↦ Whir.Sound.rowsOf m (fun j v ↦ (F j v).val) u x
  Counted.all L fun g ↦ Counted.all L fun g' ↦ step (!closeB (certThr c) Λ Q'
    (fun u ↦ enc c.κ c.R (g u)) || !closeB (certThr c) Λ Q' (fun u ↦ enc c.κ c.R (g' u)) ||
      decide (g = g') || decide (oodVal z g ≠ oodVal z g'))

/-- **The decoded list at a level** of an admissible ladder, on at most `N` commitments with rows
of at most `Lw` words: the table's `2^28` columns of at most `192` lanes, each lane folded from
at most `64` lanes of the word, the pruning, the messages. -/
def whirDecodePrice (N Lw : ℕ) : ℕ :=
  2 ^ 28 * (192 * (N + 3 * Lw + 13) + 8) + 2 ^ 28 + whirPruneMax + whirListMax + 4

/-- **A level's list test**, `Viol` or `OodSep`: the decoded list, and a step per message or per
pair of messages. -/
def whirListPrice (N Lw : ℕ) : ℕ :=
  whirDecodePrice N Lw + whirListMax * (2 * whirListMax + 2) + 1

end
end Recursion.Steps

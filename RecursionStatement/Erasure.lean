/-
  RecursionStatement.Erasure

  The events of the erasure-decoding extractor's statement about one proof: a bad group without an
  opening, an unsupported member that passes a query group; and the statement itself.
-/

module

public import RecursionStatement.BadChallenges
public import RecursionStatement.Extractor

/-!
# The statement about one proof, for the erasure-decoding extractor

The events read the listed history `h` (`listedHistory`) of an accepted run and the values of its
WHIR opening (`openingRun`). Level `i` has the deployed code `P_i` (`deployedCodes` of the announced
shape: `κ_i` message variables, the rate exponent `R_i`, the threshold `A_i = P_i.thr`), the listed
columns `Λ_i` of its committed word `W_i` (`listedO`), and at the end of its fold rounds the running
claim `(Φ_i, σ_i)` (the running weight `runW` of the state, and its target) and the fold `c_i` of
`W_i` with the level's fold challenges (`foldsN` of the lanes `laneO`).

* **R** (`BadGroup`): the run accepts, and a group of the listed history, from a boundary `h₁` to
  its end `h₂`, has challenges bad on `h₁` (`BadChallenges`): it opens no column, and a reachable
  reading of `h₁` with fewer columns is doomed and is not doomed after them.
* **Supported** (`Supported`): a message of level `i` is supported when it satisfies `(Φ_i, σ_i)`
  and its encoding agrees with `c_i` on at least `A_i` columns of `Λ_i`. A member `V` of the list
  of `W_{i+1}` is supported when its joined message (`joinMsg` of its lanes' messages, the lane bits
  low) is (`SupportedMember`).
* **Q** (`QueryPassAt`): the run accepts and, at a level `i` with a next commitment, the members of
  the list of `W_{i+1}` have distinct values at the out-of-domain point (`OodSep`) and an
  unsupported member satisfies the glued claim at the end of the query group (`QueryPassMid`); or,
  at the last level, the residual is unsupported and satisfies the glued claim (`QueryPassLast`).
* **The split of Q**: by whether the list holds the level's own word `W_i` completely
  (`WordComplete`). `Q_i` with `W_i` complete is an event on the hash; with `W_i` incomplete it is a
  break of awareness.

**The statement** (`ErasureCore`): for hash and permutation answers at which the verifier accepts,
if the extractor `extractE` on the list's index returns no valid execution, then an input outside
the list was hashed (`Unlisted`), two listed inputs collide (`Collision`), R holds, or Q holds at
some level. It assumes of the deployed thresholds what the proof needs (`ThresholdsSeparate`):
`A_i ≥ 2^κ_i + 1` and `t_i < A_i` at every level of every announced shape.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## The levels' codes and claims -/

/-- **The code of level `i`** of an opening: the deployed code of the announced shape. -/
noncomputable def OpeningRun.code (o : OpeningRun) (i : ℕ) : LevelCode :=
  Params.deployedCodes o.layout.stackLog o.rate i

/-- **The running weight** of an opening at a state: the batched weight of its claims, with the
state's glued claims. -/
def OpeningRun.weight (o : OpeningRun) (s : WhirStateT) : List E → E :=
  runW (Doom.batchedW o.claims o.batching) laneBits s

/-- **A message `G` of a level is supported**, at the code `P`, the listed columns `Λ`, the folded
word `c` and the running claim `(Φ, σ)`: it satisfies the claim, and its encoding agrees with `c`
on at least `P.thr` listed columns. -/
def Supported (P : LevelCode) (Λ : Finset (Fin P.n)) (c : Fin P.n → E) (Φ : List E → E) (σ : E)
    (G : (Fin P.κ → Bool) → E) : Prop :=
  ∑ x, Φ (bitsL x) * G x = σ ∧ P.thr ≤ (Λ.filter fun v ↦ enc P.κ P.R G v = c v).card

/-- **A member `V` of the next level's list is supported**: its joined message, the `ℓ'` lane bits
low, is supported at the level. -/
def SupportedMember (P P' : LevelCode) (ℓ' : ℕ) (Λ : Finset (Fin P.n)) (c : Fin P.n → E)
    (Φ : List E → E) (σ : E) (V : (Fin ℓ' → Bool) → Fin P'.n → E) : Prop :=
  ∃ hκ : P.κ = ℓ' + P'.κ, Supported P Λ c Φ σ (joinMsg hκ (decode P' V))

/-- **The fold of level `i`'s committed word** with the fold challenges `lf`, at the code `P`. -/
def foldedWord (i : ℕ) (cs : List (ℕ × ℕ × Word)) (P : LevelCode) (lf : List E) : Fin P.n → E :=
  fun v ↦ foldsN lf (laneO i cs P.n) 0 v

/-- **An unsupported member passes the query group of level `i`**, a level with a next commitment,
of the opening `o` over the commitments `cs`: the members of the list of `W_{i+1}` have distinct
values at the out-of-domain point, and a member that is not supported satisfies the glued claim at
the end of the query group. -/
def QueryPassMid (o : OpeningRun) (cs : List (ℕ × ℕ × Word)) (i : ℕ) : Prop :=
  ∃ r m next, o.mids[i]? = some (r, m) ∧ o.levels[i + 1]? = some next ∧
    let P := o.code i
    let P' := o.code (i + 1)
    let nextList := listedO (i + 1) cs P'.n
    let nextWord := rowsOf next.fold (laneO (i + 1) cs P'.n)
    let glued := glueMid o.layout.stackLog i r m.z m.y m.hy m.qs m.lam m.rows []
    OodSep P' nextList nextWord m.z ∧
      ∃ V ∈ iListOn P'.code P'.thr nextList nextWord,
        ¬ SupportedMember P P' next.fold (listedO i cs P.n) (foldedWord i cs P r.2)
          (o.weight r.1) r.1.target V ∧
        claimSum (o.weight glued) (decode P' V) = glued.target

/-- **The unsupported residual passes the last level's query group**, the last level being level
`o.mids.length`: the residual is not supported, and it satisfies the glued claim at the end of the
query group. -/
def QueryPassLast (o : OpeningRun) (cs : List (ℕ × ℕ × Word)) : Prop :=
  let i := o.mids.length
  let P := o.code i
  let glued := glueFin o.layout.stackLog i o.last.1 o.last.2.qs o.last.2.lam o.last.2.rows []
  ¬ Supported P (listedO i cs P.n) (foldedWord i cs P o.last.1.2) (o.weight o.last.1.1)
      o.last.1.1.target (resMsg o.last.2.residual) ∧
    ∑ x : Fin P.κ → Bool, o.weight glued (bitsL x) * resMsg o.last.2.residual x = glued.target

/-! ## The events -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **R, a bad group without an opening**: the run accepts, and a group of the listed history has
challenges that are bad on its boundary. -/
def BadGroup (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  Accepted prog input hash perm π ∧ ∃ h₁ h₂, h₂ <+: listedHistory prog input hash perm L π ∧
    Boundary h₁ ∧ GroupEnd (programOf prog input) h₁ h₂ ∧ BadChallenges prog input h₁ h₂

/-- **Q at level `i`, an unsupported member passes a query group**: the run accepts, and on its
listed history an unsupported member passes the query group of level `i`, or `i` is the last level
and the unsupported residual passes it. -/
def QueryPassAt (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) (i : ℕ) : Prop :=
  Accepted prog input hash perm π ∧
    ∃ o, openingRun prog input (listedHistory prog input hash perm L π) = some o ∧
      let cs := commits (listedHistory prog input hash perm L π)
      (i < o.mids.length ∧ QueryPassMid o cs i) ∨ (i = o.mids.length ∧ QueryPassLast o cs)

/-- **The word of commitment `i` is complete on the list**: its root, the `i`-th of the listed
roots, is complete under the answers the list explains. -/
def WordComplete (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) (i : ℕ) : Prop :=
  ∃ r, (listedRoots prog input hash perm L π)[i]? = some r ∧ Complete (listedTable prog hash L) r

/-- **Q over a complete word**: Q at a level whose committed word the list holds completely. -/
def QueryPassComplete (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  ∃ i, QueryPassAt prog input hash perm L π i ∧ WordComplete prog input hash perm L π i

/-- **Q over an incomplete word**, a break of awareness: Q at a level whose committed word the
list does not hold completely. -/
def QueryPassIncomplete (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState)
    (L : List Bytes) (π : Proof) : Prop :=
  ∃ i, QueryPassAt prog input hash perm L π i ∧ ¬ WordComplete prog input hash perm L π i

/-! ## The statement -/

/-- **The deployed thresholds separate**: at every level `i` of every shape's ladder, the threshold
`A_i` exceeds `2^κ_i` and the number `t_i` of queries. -/
def ThresholdsSeparate : Prop :=
  ∀ (μ R : ℕ) (levels : List Whir.Level), Whir.ladder μ R = some levels →
    ∀ (i : ℕ) (level : Whir.Level), levels[i]? = some level →
      let P := Params.deployedCodes μ R i
      2 ^ P.κ + 1 ≤ P.thr ∧ level.queries < P.thr

/-- **The statement about one proof, for the erasure-decoding extractor** (theorem E): at hash and
permutation answers at which the verifier accepts, if the extractor on the list's index returns no
valid execution, then the run hashed an input outside the list, two listed inputs collide, a group
without an opening has bad challenges, or an unsupported member or residual passes a query
group. -/
def ErasureCore : Prop :=
  ThresholdsSeparate →
    ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
      (π : Proof), Accepted prog input hash perm π →
      (¬ ∃ t, extractE prog input hash (listIndex hash L) perm π = some t ∧
        ValidExecution prog input t) →
      Unlisted prog input hash perm L π ∨ Collision prog hash L ∨
        BadGroup prog input hash perm L π ∨ ∃ i, QueryPassAt prog input hash perm L π i

end
end Recursion

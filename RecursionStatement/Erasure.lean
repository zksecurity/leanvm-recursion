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
some level. Its proof uses two facts of the deployed thresholds, stated as `ThresholdsSeparate`:
`A_i ≥ 2^κ_i + 1` and `t_i < A_i` at every level of every announced shape.

**The bad sets on a larger list** (`BadGroupOnLargerList`): for lists `L ⊆ L'` with no collision
among the inputs of `L'`, a group whose challenges are bad on its boundary read on `L` is such a
group, with the same events up to the words, at a reachable boundary read on `L'`.
`QueryPassOnLargerList`: if the run through `L` accepts and Q holds at a level whose word is
complete on `L`, then on `L'` the opening's values are the same, and Q holds at that level or R.

**The densities.** `QueryPassDensity`: at a level with a next commitment, with the next list
separated at the out-of-domain point, an unsupported member passes the query group with
probability at most `2^-128` after the discount of the proof of work before the group
(`UnsupportedPasses`). `QueryPassDensityLast`: the same for an unsupported residual at the last
level (`UnsupportedResidualPasses`). `QueryGroupNotBad`: a query group opens a column at every end,
so its challenges are never bad on its boundary; with `BadChallengesDensity`, at every group the
discounted probability of R or Q is at most `2^-128`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open scoped ENNReal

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
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L : List Bytes)
    (π : Proof), Accepted prog input hash perm π →
    (¬ ∃ t, extractE prog input hash (listIndex hash L) perm π = some t ∧
      ValidExecution prog input t) →
    Unlisted prog input hash perm L π ∨ Collision prog hash L ∨
      BadGroup prog input hash perm L π ∨ ∃ i, QueryPassAt prog input hash perm L π i

/-! ## The bad sets on a larger list -/

/-- **R on a larger list**: for lists `L ⊆ L'` with no collision among the inputs of `L'` (the IV
input included), a group of the history read on `L` whose challenges are bad on its boundary is,
read on `L'`, a group of the history at a reachable boundary, with the same events up to the
words, whose challenges are bad on that boundary. -/
def BadGroupOnLargerList : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L L' : List Bytes)
    (π : Proof) (h h_e : List Ev), L ⊆ L' → ¬ Collision prog hash L' →
    h_e <+: listedHistory prog input hash perm L π → Boundary h →
    GroupEnd (programOf prog input) h h_e → BadChallenges prog input h h_e →
    ∃ h' h'_e, h'_e <+: listedHistory prog input hash perm L' π ∧ ReadsFewer h_e h'_e ∧
      h'.length = h.length ∧ h' <+: h'_e ∧ Boundary h' ∧
      GroupEnd (programOf prog input) h' h'_e ∧ (programOf prog input).Reachable h'_e ∧
      BadChallenges prog input h' h'_e

/-- **Q over a complete word on a larger list**: for lists `L ⊆ L'` with no collision among the
inputs of `L'` (the IV input included), if the run through `L` accepts and Q holds at level `i`
with the level's word complete on `L`, then the values of the opening are the same read on `L'`,
and on `L'` Q holds at level `i` or a group without an opening has bad challenges. -/
def QueryPassOnLargerList : Prop :=
  ∀ (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (L L' : List Bytes)
    (π : Proof) (i : ℕ), L ⊆ L' → ¬ Collision prog hash L' →
    Accepted prog input (listedTable prog hash L) perm π →
    QueryPassAt prog input hash perm L π i → WordComplete prog input hash perm L π i →
    openingRun prog input (listedHistory prog input hash perm L' π) =
        openingRun prog input (listedHistory prog input hash perm L π) ∧
      (QueryPassAt prog input hash perm L' π i ∨ BadGroup prog input hash perm L' π)

/-! ## The densities -/

/-- **An unsupported member passes a query group** with the values `g` (the positions, `λ`, the
rows): a member of the next list that is not supported satisfies the claim glued from the running
claim `(Φ, σ)`, the out-of-domain claim `(z, y)` and the folded word `C` at the positions. -/
def UnsupportedPasses (P P' : LevelCode) (ℓ' : ℕ) (Λ : Finset (Fin P.n))
    (Λ' : Finset (Fin P'.n)) (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E)
    (Φ : List E → E) (σ : E) (z : List E) (y : E) (g : List ℕ × E × List (List K)) : Prop :=
  let lam := g.2.1
  ∃ V ∈ iListOn P'.code P'.thr Λ' Q', ¬ SupportedMember P P' ℓ' Λ C Φ σ V ∧
    claimSum (fun r ↦ Φ r + 1 * lam * eqEval z r +
      1 * lam * lam * Verifier.inducedWeight P.κ g.1 (powers lam g.1.length) r) (decode P' V) =
    σ + 1 * lam * y + 1 * lam * lam * ∑ k : Fin g.1.length, lam ^ (k : ℕ) * wordAt C g.1[k]

/-- **An unsupported residual passes the last query group** with the values `g`: the residual's
message `G`, not supported, satisfies the glued claim. -/
def UnsupportedResidualPasses (P : LevelCode) (Λ : Finset (Fin P.n)) (C : Fin P.n → E)
    (Φ : List E → E) (σ : E) (G : (Fin P.κ → Bool) → E) (g : List ℕ × E × List (List K)) :
    Prop :=
  let lam := g.2.1
  ¬ Supported P Λ C Φ σ G ∧
    ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ g.1 (powers lam g.1.length)
      (bitsL x)) * G x = σ + 1 * lam * ∑ k : Fin g.1.length, lam ^ (k : ℕ) * wordAt C g.1[k]

/-- **The density of Q at a level with a next commitment**: at every level `i` of every shape's
ladder, from a history whose `i`-th commitment is the level's word `W`, with listed columns
`Λ ⊇` those where `W` has the commitment's width, and with the members of the next list
separated at the out-of-domain point, the probability over the query group's positions and `λ`
that an unsupported member passes, discounted by the proof of work before the group, is at most
`2^-128`. -/
def QueryPassDensity : Prop :=
  ∀ (μ R : ℕ) (levels : List Whir.Level), Whir.ladder μ R = some levels →
    ∀ (i : ℕ) (level next : Whir.Level), levels[i]? = some level → levels[i + 1]? = some next →
    let P := Params.deployedCodes μ R i
    let P' := Params.deployedCodes μ R (i + 1)
    ∀ (h₀ : List Ev) (wd : ℕ) (W : Word), (commits h₀)[i]? = some (P.κ + P.R, wd, W) →
    ∀ Λ : Finset (Fin P.n), (∀ v : Fin P.n, (W v).length = wd → v ∈ Λ) →
    ∀ (Λ' : Finset (Fin P'.n)) (Q' : (Fin next.fold → Bool) → Fin P'.n → E) (C : Fin P.n → E)
      (Φ : List E → E) (σ : E) (z : List E) (y : E), OodSep P' Λ' Q' z →
      (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
          VerifierProgram.escRet
            (fun g _ ↦ ¬ UnsupportedPasses P P' next.fold Λ Λ' Q' C Φ σ z y g) h₀ []
            (queryFrag (P.κ + P.R) level.queries i) ≤ (2 : ℝ≥0∞)⁻¹ ^ 128

/-- **The density of Q at the last level**: at the last level `i` of every shape's ladder, from a
history whose `i`-th commitment is the level's word, for a residual that is not supported, the
probability over the query group's positions and `λ` that it passes, discounted by the proof of
work before the group, is at most `2^-128`. -/
def QueryPassDensityLast : Prop :=
  ∀ (μ R : ℕ) (levels : List Whir.Level), Whir.ladder μ R = some levels →
    ∀ (i : ℕ) (level : Whir.Level), levels[i]? = some level → levels.length = i + 1 →
    let P := Params.deployedCodes μ R i
    ∀ (h₀ : List Ev) (wd : ℕ) (W : Word), (commits h₀)[i]? = some (P.κ + P.R, wd, W) →
    ∀ Λ : Finset (Fin P.n), (∀ v : Fin P.n, (W v).length = wd → v ∈ Λ) →
    ∀ (C : Fin P.n → E) (Φ : List E → E) (σ : E) (G : (Fin P.κ → Bool) → E),
      (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
          VerifierProgram.escRet (fun g _ ↦ ¬ UnsupportedResidualPasses P Λ C Φ σ G g) h₀ []
            (queryFrag (P.κ + P.R) level.queries i) ≤ (2 : ℝ≥0∞)⁻¹ ^ 128

/-- **A query group opens a column at every end**, so its challenges are never bad on its
boundary: R and Q are never charged to the same group. -/
def QueryGroupNotBad : Prop :=
  ∀ (d t i : ℕ) (h₀ l : List Ev) (g : List ℕ × E × List (List K)),
    (queryFrag d t i).after l = some (.ret g) → ¬ BadChallenges prog input h₀ (h₀ ++ l)

end
end Recursion

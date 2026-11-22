/-
  RecursionStatement.Salted.Densities

  The densities of bad challenges in the three challenge games: the largest chance that one try
  draws a bad challenge, over the data committed before it.
-/

module

public import RecursionStatement.Salted.Tree
public import RecursionStatement.Aggregation
public import LeanVM.Guest.Batch.Cube

/-!
# The densities of bad challenges

A **density** is the largest chance that one try draws a bad challenge: over everything committed
before the challenge, the share of the challenge's values that are bad. The densities below are
these quantities, defined; that they are small is a theorem (`Recursion/Densities.lean`), not an
assumption.

## A proof's challenge groups

The game of a proof's challenge groups (`WinsProof`) is won by a proof in which a group of
challenges is bad for what was committed before it, in one of two ways:

* **a bad group** (`BadGroup`): a group without an opening whose challenges are bad on its boundary
  (`BadChallenges`): a reading of the history with fewer listed columns is doomed before them and
  not after them;
* **a passing query group** (`QueryPassComplete`): an unsupported member of the next list
  (`UnsupportedPasses`), or at the last level an unsupported residual
  (`UnsupportedResidualPasses`), passes a level's query group.

The share of a group's challenges at which one of these happens is discounted by the proof of work
before the group: a group behind `b` bits of grinding is reached once in `2^b` attempts.

* `badGroupDensity G`: the largest discounted share of bad challenges at a reachable boundary of the
  verifier with a second public digest for the guest's program, over every public input of two
  digests (`badShare`);
* `queryPassDensity`: the largest discounted share of query groups at which an unsupported member
  passes, over every level with a next commitment of every shape's ladder;
* `lastQueryPassDensity`: the same for an unsupported residual at the last level;
* **`badProofChallengeDensity G`**: the largest of the three.

leanVM's round-by-round soundness analysis bounds each by `2^-128`
(`secondDigestBadChallengesDensity`, `queryPassDensityAtLevel`, `queryPassDensityAtLast`).

## The batching

A node's batching absorbs its children's claims, squeezes a challenge `λ` whose powers combine the
gaps between the claims and the bytecode, then runs a sumcheck of `log₂ |bytecode|` rounds.

* `badLambdaDensity`: for fewer than `17` children and gaps not all zero, the largest chance over
  `λ` that its powers combine the gaps to zero (`LambdaBad`);
* `badRoundDensity`: for a round of a sumcheck of a function of degree at most two in each
  variable, the largest chance over the round's challenge that the round's polynomial, less the
  cube sum along the round's coordinate, is not zero and vanishes there (`RoundBadAt`);
* **`badBatchingChallengeDensity`**: the larger of the two. leanVM's analysis of its batching
  bounds it by `17 · 2^-191`.

## The membership test

**`badMembershipChallengeDensity`**: over the rows that are not codewords of leanDA's Reed–Solomon
code, the largest share of challenges at which a row passes leanDA's membership test
(`LeanDa.acceptSet`). leanDA's count bounds it by `(2^14 - 1) · 2^-192`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Guest.Batch
open scoped ENNReal

@[expose] public section

/-- **The density of a bad group** for the guest `G`: over every public input of two digests and
every reachable boundary `h` of the verifier with a second public digest for `G`'s program, the
largest share of the group's challenges that are bad on `h` (`badShare`), discounted by the proof of
work before the group (`2^-min(b, 64)` at `b` bits of grinding). -/
noncomputable def badGroupDensity (G : SaltedGuest) : ℝ≥0∞ :=
  ⨆ (input : SecondDigest.PublicInput₂) (h : List Ev) (p : VerifierProgram Bool)
    (_ : (SecondDigest.seededSecondDigest G.program input).program.Reachable h) (_ : Boundary h)
    (_ : (SecondDigest.seededSecondDigest G.program input).program.after h = some p),
    let verifier := SecondDigest.seededSecondDigest G.program input
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare verifier h p

/-- **The density of a passing query group** at a level with a next commitment: over every shape's
ladder, every level `i` with a next level, every history whose `i`-th commitment is the level's
word `W`, listed columns `Λ` containing those where `W` has the commitment's width, and members of
the next list separated at the out-of-domain point, the largest probability over the query group's
positions and `λ` that an unsupported member passes (`UnsupportedPasses`), discounted by the query
group's proof of work. -/
noncomputable def queryPassDensity : ℝ≥0∞ :=
  ⨆ (stackLog : ℕ) (rate : ℕ) (levels : List Whir.Level) (_ : Whir.ladder stackLog rate = some levels) (i : ℕ)
    (level : Whir.Level) (next : Whir.Level) (_ : levels[i]? = some level) (_ : levels[i + 1]? = some next)
    (h₀ : List Ev) (width : ℕ) (W : Word)
    (_ : (commits h₀)[i]? =
      some ((Params.deployedCodes stackLog rate i).κ + (Params.deployedCodes stackLog rate i).R, width, W))
    (Λ : Finset (Fin (Params.deployedCodes stackLog rate i).n))
    (_ : ∀ v : Fin (Params.deployedCodes stackLog rate i).n, (W v).length = width → v ∈ Λ)
    (Λ' : Finset (Fin (Params.deployedCodes stackLog rate (i + 1)).n))
    (Q' : (Fin next.fold → Bool) → Fin (Params.deployedCodes stackLog rate (i + 1)).n → E)
    (C : Fin (Params.deployedCodes stackLog rate i).n → E) (Φ : List E → E) (σ : E) (z : List E) (y : E)
    (_ : OodSep (Params.deployedCodes stackLog rate (i + 1)) Λ' Q' z),
    let code := Params.deployedCodes stackLog rate i
    let nextCode := Params.deployedCodes stackLog rate (i + 1)
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      VerifierProgram.escRet
        (fun g _ ↦ ¬ UnsupportedPasses code nextCode next.fold Λ Λ' Q' C Φ σ z y g) h₀ []
        (queryFrag (code.κ + code.R) level.queries i)

/-- **The density of a passing query group at the last level**: over every shape's ladder, its last
level `i`, every history whose `i`-th commitment is the level's word `W`, listed columns `Λ`
containing those where `W` has the commitment's width, and every residual that is not supported,
the largest probability over the query group's positions and `λ` that it passes
(`UnsupportedResidualPasses`), discounted by the query group's proof of work. -/
noncomputable def lastQueryPassDensity : ℝ≥0∞ :=
  ⨆ (stackLog : ℕ) (rate : ℕ) (levels : List Whir.Level) (_ : Whir.ladder stackLog rate = some levels) (i : ℕ)
    (level : Whir.Level) (_ : levels[i]? = some level) (_ : levels.length = i + 1)
    (h₀ : List Ev) (width : ℕ) (W : Word)
    (_ : (commits h₀)[i]? =
      some ((Params.deployedCodes stackLog rate i).κ + (Params.deployedCodes stackLog rate i).R, width, W))
    (Λ : Finset (Fin (Params.deployedCodes stackLog rate i).n))
    (_ : ∀ v : Fin (Params.deployedCodes stackLog rate i).n, (W v).length = width → v ∈ Λ)
    (C : Fin (Params.deployedCodes stackLog rate i).n → E) (Φ : List E → E) (σ : E)
    (G : (Fin (Params.deployedCodes stackLog rate i).κ → Bool) → E),
    let code := Params.deployedCodes stackLog rate i
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      VerifierProgram.escRet (fun g _ ↦ ¬ UnsupportedResidualPasses code Λ C Φ σ G g) h₀ []
        (queryFrag (code.κ + code.R) level.queries i)

/-- **The density of bad challenges in a proof's challenge groups** for the guest `G`: the largest
of the density of a bad group (`badGroupDensity`), of a passing query group (`queryPassDensity`)
and of a passing query group at the last level (`lastQueryPassDensity`), each a share of
challenges discounted by the proof of work before them. -/
noncomputable def badProofChallengeDensity (G : SaltedGuest) : ℝ≥0∞ :=
  max (badGroupDensity G) (max queryPassDensity lastQueryPassDensity)

/-! ## The batching -/

/-- **A round of a sumcheck is bad**: from `claim` after the challenges `pre`, the round's
polynomial of the values `g` less the cube sum of `f` along the round's coordinate is not zero, and
vanishes at the round's challenge `r`. -/
def RoundBadAt (n : ℕ) (f : List E → E) (claim : E) (pre : List E) (g : E × E) (r : E) : Prop :=
  (∃ x, sumcheckRoundPolynomial claim g x - cubeSum n f (pre ++ [x]) ≠ 0) ∧
    sumcheckRoundPolynomial claim g r - cubeSum n f (pre ++ [r]) = 0

/-- **The density of bad lambdas**: for fewer than `17` children, so `2n` gaps for `n` children,
the largest chance over a uniform challenge `λ` that the gaps are not all zero and `λ`'s powers
combine them to zero (`LambdaBad`). -/
noncomputable def badLambdaDensity : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : n < 17) (gaps : List E) (_ : gaps.length = 2 * n),
    Pr[challenge | LambdaBad gaps (flat2 (lambdaPowers challenge n))]

/-- **The density of a bad round**: for a sumcheck of `n` rounds of a function `f` of degree at most
two in each variable, every claim, round before the last and round values, the largest chance over
a uniform challenge that the round is bad there (`RoundBadAt`). -/
noncomputable def badRoundDensity : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f : List E → E) (_ : QuadraticIn n f) (claim : E) (pre : List E)
    (_ : pre.length < n) (g : E × E),
    Pr[challenge | RoundBadAt n f claim pre g challenge]

/-- **The density of bad challenges in a node's batching**: the larger of the density of bad
lambdas (`badLambdaDensity`) and of a bad round of its sumcheck (`badRoundDensity`). -/
noncomputable def badBatchingChallengeDensity : ℝ≥0∞ := max badLambdaDensity badRoundDensity

/-! ## The membership test -/

/-- **The density of bad challenges in leanDA's membership test**: over the rows that are not
codewords of leanDA's Reed–Solomon code, the largest share of challenges at which the row passes
the test (`LeanDa.acceptSet`). -/
noncomputable def badMembershipChallengeDensity : ℝ≥0∞ :=
  ⨆ (row : LeanDa.Row) (_ : row ∉ LeanDa.rsCode),
    let accepting := (LeanDa.acceptSet row).card
    (accepting : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)

end
end Recursion.Salted

/-
  RecursionStatement.Salted.ProofError

  The error of a proof's challenge groups: the largest share of challenges that are bad for the
  data committed before them, after the proof of work, over the two events of the proof game.
-/

module

public import RecursionStatement.Salted.Tree

/-!
# The error of a proof's challenge groups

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

* `badGroupError G`: the largest discounted share of bad challenges at a reachable boundary of the
  verifier with a second public digest for the guest's program, over every public input of two
  digests (`badShare`);
* `queryPassError`: the largest discounted share of query groups at which an unsupported member
  passes, over every level with a next commitment of every shape's ladder;
* `lastQueryPassError`: the same for an unsupported residual at the last level;
* **`proofChallengeError G`**: the largest of the three.

leanVM's round-by-round soundness analysis bounds each by `2^-128`
(`secondDigestBadChallengesDensity`, `queryPassDensityAtLevel`, `queryPassDensityAtLast`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open scoped ENNReal

@[expose] public section

/-- **The error of a bad group** for the guest `G`: over every public input of two digests and
every reachable boundary `h` of the verifier with a second public digest for `G`'s program, the
largest share of the group's challenges that are bad on `h` (`badShare`), discounted by the proof of
work before the group (`2^-min(b, 64)` at `b` bits of grinding). -/
noncomputable def badGroupError (G : SaltedGuest) : ℝ≥0∞ :=
  ⨆ (input : SecondDigest.PublicInput₂) (h : List Ev) (p : VerifierProgram Bool)
    (_ : (SecondDigest.seededSecondDigest G.program input).program.Reachable h) (_ : Boundary h)
    (_ : (SecondDigest.seededSecondDigest G.program input).program.after h = some p),
    let verifier := SecondDigest.seededSecondDigest G.program input
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * badShare verifier h p

/-- **The error of a passing query group** at a level with a next commitment: over every shape's
ladder, every level `i` with a next level, every history whose `i`-th commitment is the level's
word `W`, listed columns `Λ` containing those where `W` has the commitment's width, and members of
the next list separated at the out-of-domain point, the largest probability over the query group's
positions and `λ` that an unsupported member passes (`UnsupportedPasses`), discounted by the query
group's proof of work. -/
noncomputable def queryPassError : ℝ≥0∞ :=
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

/-- **The error of a passing query group at the last level**: over every shape's ladder, its last
level `i`, every history whose `i`-th commitment is the level's word `W`, listed columns `Λ`
containing those where `W` has the commitment's width, and every residual that is not supported,
the largest probability over the query group's positions and `λ` that it passes
(`UnsupportedResidualPasses`), discounted by the query group's proof of work. -/
noncomputable def lastQueryPassError : ℝ≥0∞ :=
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

/-- **The error of a proof's challenge groups** for the guest `G`: the largest of the error of a bad
group (`badGroupError`), of a passing query group (`queryPassError`) and of a passing query group
at the last level (`lastQueryPassError`), each a share of challenges discounted by the proof of
work before them. -/
noncomputable def proofChallengeError (G : SaltedGuest) : ℝ≥0∞ :=
  max (badGroupError G) (max queryPassError lastQueryPassError)

end
end Recursion.Salted

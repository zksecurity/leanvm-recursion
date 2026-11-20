/-
  RecursionStatement.Advice

  A uniformly random permutation drawn up front, against adversaries that hold advice about it:
  its answers, the permutation uniform among those containing a list of edges, the agreement of
  that permutation with leanVM's lazily sampled one, and the transfer from preset edges to advice
  of Coretti, Dodis and Guo.
-/

module

public import Statement.RandomPermutation
public import Common.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Random permutations with advice

The model is that of Coretti, Dodis and Guo, *Non-uniform bounds in the random-permutation,
ideal-cipher, and generic-group models* (CRYPTO 2018, ePrint 2018/226, pp. 7–8), for one
permutation of a finite type `St`. Computations query coins, `π` and `π⁻¹`
(`PermutationOracles St`, leanVM's oracles with the state type a parameter), and their cost is
their calls of `π` and `π⁻¹`, coins free (`permutationCost`).

**The permutation drawn up front.** `uniformPermutation St` is a uniformly random permutation of
`St`, one object; `uniformContaining L` is uniform among the permutations that contain every edge
`(x, y)` of the list `L` (`π x = y`). A computation is run against a fixed `π` by answering its
coins with coins and its queries with `π` and `π⁻¹` (`permutationAnswers π`).

**The two experiments.**

* *Preset edges* (`presetRun L D`): the bit-fixing model. A first stage fixes a consistent list `L`
  of edges; `π` is uniform among the permutations containing `L`, and `D` runs against it.
* *Advice* (`adviceRun f D`): `π` is uniform; a first stage, any function `f` of all of `π`,
  computes `S` bits (`BitVec S`); `D` runs on them against `π`.

In both, `D` is the second stage merged with the game's challenger (Coretti, Dodis and Guo's
combination, p. 9): its coins are drawn after the first stage, its output is the game's outcome,
computed from its coins and the answers to its queries, and its calls of `π` and `π⁻¹` are those of
the second stage and the challenger together.

**The lazy and the eager permutation agree** (`LazyEagerAgree`): for a consistent list `L` and
every computation, the run against leanVM's lazily sampled permutation started from `L`
(`lazyPermutationOracles`, whose permutation part is `Common.lazyRandomPermutation`) has the law of
the run against a permutation drawn up front, uniform among those containing `L`.

**The transfer** (`AdviceTransfer`; Coretti, Dodis and Guo, Theorem 1, part 2, p. 9, for a random
permutation): for a game given by its second stages `Adv`, the run `game B` of a second stage `B`
with the challenger, and the winning event `win` on the run's outcome, if `game B` makes at most
`q` calls of `π` and `π⁻¹` for every `B`, every second stage wins with probability at most `ε'`
from every consistent list of at most `P` preset edges, `γ > 0` and
`P ≥ 6(S + 2 log₂ γ⁻¹)·q`, then a second stage with `S` bits of advice wins with probability at
most `2ε' + 2γ`. The paper states it for `|St| ≥ 16`; the statement here has no condition on
`|St|`. The second stage of the hypothesis may depend on the list, which makes the hypothesis
stronger than the paper's, where it receives `S` bits.
-/

namespace Recursion.Advice

open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## Oracles, cost, and a fixed permutation's answers -/

/-- **The oracles of a random permutation of `St`**: coins, `π` and `π⁻¹`. At the Keccak state
these are leanVM's `Common.RandomPermutationOracles`. -/
abbrev PermutationOracles (St : Type) := unifSpec + Common.permutationOracleSpec St

/-- **The cost that counts permutation calls**: a call of `π` or `π⁻¹` costs one, a coin nothing.
-/
def permutationCost (St : Type) : (PermutationOracles St).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **A fixed permutation's answers**: a coin is a coin, a forward query `x` is answered by `π x`
and an inverse query `y` by `π⁻¹ y`. -/
def permutationAnswers {St : Type} (π : Equiv.Perm St) : QueryImpl (PermutationOracles St) ProbComp
  | .inl n => (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (π x)
  | .inr (.inverse y) => pure (π.symm y)

/-! ## The permutation drawn up front -/

section Uniform

variable (St : Type) [Fintype St] [DecidableEq St]

/-- **A uniformly random permutation of `St`.** -/
noncomputable def uniformPermutation : ProbComp (Equiv.Perm St) :=
  letI : SampleableType (Equiv.Perm St) := SampleableType.ofFintype (Equiv.Perm St)
  $ᵗ (Equiv.Perm St)

variable {St}

/-- **A permutation uniform among those containing the edges of `L`**: `π x = y` for every edge
`(x, y)` of `L`. For a list that no permutation contains, the identity, which no statement uses:
they take consistent lists (`Common.IsPartialPerm`), which permutations contain
(`Common.exists_perm_extends`). -/
noncomputable def uniformContaining (L : Common.PermutationEdges St) : ProbComp (Equiv.Perm St) :=
  if h : ∃ π : Equiv.Perm St, ∀ e ∈ L, π e.1 = e.2 then
    letI : Nonempty {π : Equiv.Perm St // ∀ e ∈ L, π e.1 = e.2} := ⟨⟨h.choose, h.choose_spec⟩⟩
    letI : SampleableType {π : Equiv.Perm St // ∀ e ∈ L, π e.1 = e.2} :=
      SampleableType.subtype (Equiv.Perm St) fun π ↦ ∀ e ∈ L, π e.1 = e.2
    Subtype.val <$> ($ᵗ {π : Equiv.Perm St // ∀ e ∈ L, π e.1 = e.2})
  else pure (Equiv.refl St)

end Uniform

/-! ## The two experiments -/

section Experiments

variable {St : Type} [Fintype St] [DecidableEq St] {β : Type}

/-- **The run from preset edges**: `π` uniform among the permutations containing the list `L`,
then `D` against `π`. -/
noncomputable def presetRun (L : Common.PermutationEdges St)
    (D : OracleComp (PermutationOracles St) β) : ProbComp β := do
  let π ← uniformContaining L
  simulateQ (permutationAnswers π) D

/-- **The run with advice**: `π` uniform; the advice `f π`, `S` bits computed from all of `π`;
then `D` on the advice against `π`. -/
noncomputable def adviceRun {S : ℕ} (f : Equiv.Perm St → BitVec S)
    (D : BitVec S → OracleComp (PermutationOracles St) β) : ProbComp β := do
  let π ← uniformPermutation St
  simulateQ (permutationAnswers π) (D (f π))

end Experiments

/-! ## The lazy and the eager permutation -/

/-- **leanVM's lazily sampled permutation, with coins**: a coin is a coin, `π` and `π⁻¹` are
`Common.lazyRandomPermutation`, whose state is the list of edges fixed so far. At the Keccak state
these are leanVM's `Common.lazyRandomPermutationOracles`. -/
noncomputable def lazyPermutationOracles {St : Type} [Fintype St] [DecidableEq St]
    [SampleableType St] :
    QueryImpl (PermutationOracles St) (StateT (Common.PermutationEdges St) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => Common.lazyRandomPermutation q

/-- **The lazy and the eager permutation agree**: for every finite state type, consistent list `L`
of edges, computation `D` over coins, `π` and `π⁻¹`, and event `p` of its output, `D` run against
the lazily sampled permutation started from `L` satisfies `p` with the same probability as `D` run
against a permutation drawn up front, uniform among those containing `L`. -/
def LazyEagerAgree : Prop :=
  ∀ (St : Type) [Fintype St] [DecidableEq St] [SampleableType St] (β : Type)
    (L : Common.PermutationEdges St), Common.IsPartialPerm L →
    ∀ (D : OracleComp (PermutationOracles St) β) (p : β → Prop),
      Pr{let z ← (simulateQ lazyPermutationOracles D).run' L}[p z] =
        Pr{let z ← presetRun L D}[p z]

/-! ## The transfer from preset edges to advice -/

/-- **The transfer from preset edges to advice** (Coretti, Dodis and Guo, CRYPTO 2018, Theorem 1,
part 2, for a random permutation). For every finite state type `St`, game given by its second
stages `Adv`, the run `game B` of a second stage `B` with the challenger, and the winning event
`win` on the run's outcome, and every `q`, `P`, `S`, `ε'` and `γ`: if

* `game B` makes at most `q` calls of `π` and `π⁻¹` for every second stage `B`,
* for every consistent list `L` of at most `P` edges and every second stage `B`, `game B` wins
  with probability at most `ε'` against `π` uniform among the permutations containing `L`, and
* `γ > 0` and `6(S + 2 log₂ γ⁻¹)·q ≤ P`,

then for every first stage `f`, a function of the permutation into `S` bits, and every second
stage `A a` on the advice `a`, the game is won with probability at most `2ε' + 2γ` against a
uniform permutation `π` with the advice `f π`. -/
def AdviceTransfer : Prop :=
  ∀ (St : Type) [Fintype St] [DecidableEq St] (Adv β : Type)
    (game : Adv → OracleComp (PermutationOracles St) β) (win : β → Prop) (q P S : ℕ)
    (ε' : ℝ≥0∞) (γ : ℝ),
    (∀ B, Common.QueryCostAtMost (game B) (permutationCost St) q) →
    (∀ L : Common.PermutationEdges St, Common.IsPartialPerm L → L.length ≤ P →
      ∀ B, Pr{let z ← presetRun L (game B)}[win z] ≤ ε') →
    0 < γ → 6 * (S + 2 * Real.logb 2 γ⁻¹) * q ≤ P →
    ∀ (f : Equiv.Perm St → BitVec S) (A : BitVec S → Adv),
      Pr{let z ← adviceRun f fun a ↦ game (A a)}[win z] ≤ 2 * ε' + 2 * ENNReal.ofReal γ

end
end Recursion.Advice

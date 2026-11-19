/-
  RecursionStatement.Aggregation

  The end statement: soundness of aggregation, for a guest witness decoder program.
-/

module

public import RecursionStatement.Games

/-!
# Soundness of aggregation

A tree adversary, a function `A` of coins drawn from `μ`, outputs a root statement, a root proof,
the list of its hash inputs and a DA root. **`AggregationSoundness D`**: the probability that the
outer verifier accepts the root for the DA root while the tree extracted with the decoder program
`D` to depth `d` does not hold the root's signature and DA claims is at most the sum of the five
games' advantages, on the same coins.

The decoder is a parameter, as in leanVM's `Statement.Theorems`, so that this library stays free of
the compiled decoder; the end file proves the statement at leanVM's compiled decoder, where leanVM
proves guest soundness.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-- **Soundness of aggregation**: an accepted root whose signature and DA claims are not held by
the extracted tree is one of the five breaks. -/
def AggregationSoundness (D : Cost.MachineProgram) : Prop :=
  ∀ {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ),
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ (SignaturesHeld d (A ω).statement ((A ω).tree D d) ∧
          DaHeld d (A ω).daRoot (A ω).statement ((A ω).tree D d))} ≤
      Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.membershipCI μ A D d +
        Adv.collision μ A D d

/-- **Knowledge soundness of the recursion**, the main lemma: for a decoder program with leanVM's
guest soundness, an accepted root whose extracted tree is not good is one of the four breaks. -/
def RecursionKnowledgeSoundness : Prop :=
  ∀ (D : Cost.MachineProgram), GuestKnowledgeSoundness D →
    ∀ {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ),
      μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
          ¬ TreeGood ((A ω).tree D d)} ≤
        Adv.aware μ A D d + Adv.witnessCI μ A D d + Adv.batchCI μ A D d + Adv.collision μ A D d

end
end Recursion

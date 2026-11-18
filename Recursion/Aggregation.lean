/-
  Recursion.Aggregation

  Soundness of aggregation, for any decoder program with leanVM's guest soundness.
-/

module

public import RecursionStatement.Aggregation
public import Recursion.Tree

/-!
# Soundness of aggregation, proved

An accepted root whose tree does not hold its claims has an event at some node
(`applicationSoundness`), and a node event is a break of one game (`le_advantages`).
`aggregationSoundness_of` gives `AggregationSoundness D` for every decoder program `D` with leanVM's
guest soundness; the end file instantiates it at leanVM's compiled decoder.
-/

namespace Recursion

open LeanVM LeanVM.Node

@[expose] public section

/-- **Soundness of aggregation** for a decoder program with leanVM's guest soundness. -/
theorem aggregationSoundness_of (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) :
    AggregationSoundness D := fun μ A d ↦
  le_advantages_da μ A D d _ fun ω ⟨hacc, hno⟩ ↦
    (applicationSoundness D hG (A ω).list d (A ω).statement (A ω).proof hacc).resolve_left hno

end
end Recursion

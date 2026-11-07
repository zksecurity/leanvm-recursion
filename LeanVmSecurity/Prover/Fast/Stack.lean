/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Stack
public import LeanVmSecurity.Prover.Fast.Execute

/-! Physical stack construction with cached layout counts and a direct size sum. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance

/-- Compute the six chronological prefix lengths once, retaining constant-time layout lookup. -/
def layout {prog : Program} (w : Witness prog) : Layout :=
  let counts := Array.ofFn fun t : Fin 6 => (w.rows (tableOpcode t)).length
  ⟨fun t => counts[t.val]'(by simpa only [counts, Array.size_ofFn] using t.isLt), (imageOf w.data).1⟩

/-- Cached prefix lengths give exactly the reference public layout. -/
@[simp] theorem layout_eq {prog : Program} (w : Witness prog) : layout w = witnessLayout w := by
  unfold layout witnessLayout
  dsimp only
  congr 1
  funext t
  exact Array.getElem_ofFn _

/-- The stack logarithm from the sum of physical piece lengths in schema order. -/
def stackLog (prog : Program) (layout : Layout) : Nat :=
  Nat.clog 2 (pieceOrder.map fun piece => 2 ^ piece.height prog layout).sum

/-- Direct size summation equals the aligned block model's stack dimension. -/
@[simp] theorem stackLog_eq (prog : Program) (layout : Layout) : stackLog prog layout = stackVars prog layout := by
  unfold stackLog stackVars
  rw [blocks_total]

/-- Construct the exact live stack with constant-time layout counts and one size calculation. -/
def stack {prog : Program} (w : Witness prog) : Array K :=
  let layout := layout w
  let live := ((pieces prog layout).map (pieceWords w)).toArray.flatten
  let block := 2 ^ (stackLog prog layout - 6)
  let length := (live.size + block - 1) / block * block
  live ++ Array.replicate (length - live.size) 0

/-- Layout caching and direct sizing preserve every committed word and tail-padding word. -/
@[simp] theorem stack_eq {prog : Program} (w : Witness prog) : stack w = packedStack w := by
  simp only [stack, layout_eq, stackLog_eq, packedStack, committedLength, liveWords]

/-- Execute-row expansion and physical stacking agree with the complete reference builder. -/
theorem stack_witness_eq (prog : Program) (machine : Machine) :
    stack (witness prog machine) = packedStack (machine.witness prog) := by
  rw [stack_eq, witness_eq]

end LeanVmSecurity.Prover.Fast

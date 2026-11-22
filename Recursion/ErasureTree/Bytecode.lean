/-
  Recursion.ErasureTree.Bytecode

  A guest's bytecode has at most `2^34` words.
-/

module

public import RecursionStatement.Salted.Node
public import LeanVM.Cost.Bounds.Assembly

/-!
# The bytecode's length

`log2_bytecode_le`: a guest program has at most `2^30` instructions of `16` words, so its bytecode
has at most `2^34` words, and a deferred claim's point at most `34` coordinates.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol Recursion.Salted

public section

/-- A guest's bytecode has at most `2^34` words. -/
theorem log2_bytecode_le (G : SaltedGuest) : Nat.log2 G.bytecode.length ≤ 34 := by
  rw [SaltedGuest.bytecode, Bounds.bytecodeWords_length]
  have h := G.program.logSize_le
  unfold maxLogBytecode at h
  have hpos : 16 * 2 ^ G.program.logSize ≠ 0 := by positivity
  rw [← Nat.lt_succ_iff, Nat.log2_lt hpos]
  calc 16 * 2 ^ G.program.logSize ≤ 16 * 2 ^ 30 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by norm_num) h)
    _ < 2 ^ Nat.succ 34 := by norm_num

end

end Recursion.ErasureTree

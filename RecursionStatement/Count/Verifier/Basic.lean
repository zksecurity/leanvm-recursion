/-
  RecursionStatement.Count.Verifier.Basic

  leanVM's verifier helpers, counted: the field and multilinear helpers at their operation
  counts.
-/

module

public import RecursionStatement.Count.Program
public import RecursionStatement.Count.Ops

/-!
# The verifier's helpers, counted

Each definition counts the helper of `Statement/LeanVmVerifier.lean` of the same name (without
the `C`) at its operation count: a step per field operation, comparison or operation on a natural
number of its definition, and per cell of a list it visits or builds. A sum, a product or an inner
product of `n` terms is `n + 1` or `2n + 1` steps; Horner's rule two per coefficient; the equality
kernel of a point of `n` coordinates at most `3·2^n + n + 1` (two products and a sum per entry of
each doubling); a multilinear evaluation four per entry of its table and one per coordinate, its
folds halving the table; a power `g^i` by squaring (`Counted.pow`).

The verifier's constants, the values that depend on neither the program nor the proof (`tables`
and what is derived from them, the RMFE tables, the query table, the Keccak constants), are
tabulated: a read of one is a step per cell visited.
-/

namespace Recursion.CV

open LeanVM.Parameters LeanVM.Protocol.Verifier Recursion.Counted

@[expose] public section

/-- `sumE`. -/
def sumEC (l : List E) : Counted E := priced (l.length + 1) (sumE l)

/-- `prodE`. -/
def prodEC (l : List E) : Counted E := priced (l.length + 1) (prodE l)

/-- `powers`. -/
def powersC (b : E) (n : ℕ) : Counted (List E) := priced (n + 1) (powers b n)

/-- `eqKernel`. -/
def eqKernelC (p : List E) : Counted (List E) :=
  priced (3 * 2 ^ p.length + p.length + 1) (eqKernel p)

/-- `multilinearEval`. -/
def multilinearEvalC (mle point : List E) : Counted E :=
  priced (4 * mle.length + point.length + 2) (multilinearEval mle point)

/-- `eqEval`. -/
def eqEvalC (l r : List E) : Counted E := priced (3 * l.length + 1) (eqEval l r)

/-- `dot`. -/
def dotC (l r : List E) : Counted E := priced (2 * l.length + 1) (dot l r)

/-- `paddingWeight`: per coordinate its bit and five operations. -/
def paddingWeightC (point : List E) (n : ℕ) : Counted E :=
  priced (10 * point.length + 5) (paddingWeight point n)

/-- `indexMle`: per coordinate a squaring and three operations. -/
def indexMleC (point : List E) : Counted E := priced (5 * point.length + 1) (indexMle point)

/-- `polyEval`. -/
def polyEvalC (cs : List E) (x : E) : Counted E := priced (2 * cs.length + 1) (polyEval cs x)

/-- `selectorPoint`. -/
def selectorPointC (sel len : ℕ) : Counted (List E) :=
  priced (3 * len + 1) (selectorPoint sel len)

/-- `gpow`, by squaring. -/
def gpowC (i : ℕ) : Counted E := pow gen i

/-- `extRow`. -/
def extRowC (w : List K) : Counted (List E) := priced (w.length + 1) (extRow w)

/-- `l.map some`. -/
def someMapC (l : List E) : Counted (List (Option E)) := priced (l.length + 1) (l.map some)

/-- `List.replicate n a`. -/
def replicateC {α : Type} (n : ℕ) (a : α) : Counted (List α) := priced (n + 1) (List.replicate n a)

/-- `List.reverse`. -/
def reverseC {α : Type} (l : List α) : Counted (List α) := priced (l.length + 1) l.reverse

/-- `List.zip`. -/
def zipC {α β : Type} (l : List α) (r : List β) : Counted (List (α × β)) :=
  priced (l.length + 1) (l.zip r)

end
end Recursion.CV

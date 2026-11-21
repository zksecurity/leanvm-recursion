/-
  Recursion.NodeExtractor.ArithCost

  The prices of the verifier's arithmetic, compiled.
-/

module

public import Recursion.NodeExtractor.WhirC
public import Recursion.NodeExtractor.MovesCost
public import Recursion.ErasureCost.BackwardCost

/-!
# The prices of the verifier's arithmetic

Loose prices of the verifier's arithmetic on lists of `E` (`Statement/LeanVmVerifier.lean`),
compiled in `Recursion/NodeExtractor/WhirC.lean`, each in the lengths of its arguments: a product
in `E` is about `300` steps of the machine, and every bound below pays at most `1100` per element
and step.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

variable (P : MachineProgram)

/-- **A polynomial evaluated** (`polyEval`): `1100` a coefficient. -/
theorem polyEvalC_cost (hP : Includes P polyEvalC.costDeps) (cs : List E) (x : E) :
    machineCost P polyEvalC.costIdx [encodeValue cs, encodeValue x] ≤ 1100 * cs.length + 20 := by
  rw [polyEvalC.costEq P hP]
  have := foldr_cost P (by includes) (fun c acc : E ↦ acc * x + c)
    (.closure polyEvalC.lam0.costIdx [encodeValue x])
    (fun a b ↦ RunsApp.of_spec (polyEvalC.lam0.costSpec P (by includes) x a b)) 1000 0 cs
    (fun a _ b ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, polyEvalC.lam0.costEq P (by includes)]
      norm_num)
  omega

/-- **An equality weight** (`eqEval`): `1100` a coordinate. -/
theorem eqEvalC_cost (hP : Includes P eqEvalC.costDeps) (l r : List E) :
    machineCost P eqEvalC.costIdx [encodeValue l, encodeValue r] ≤ 1100 * min l.length r.length + 30 := by
  rw [eqEvalC.costEq P hP]
  have h1 := listZipWith_le P (by includes) (fun x z : E ↦ 1 + x + z) (.closure eqEvalC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (eqEvalC.lam1.costSpec P (by includes) a b)) 200 l r
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, eqEvalC.lam1.costEq P (by includes)]
      norm_num)
  have h2 := listFoldl_le P (by includes) (fun a b : E ↦ a * b) (.closure eqEvalC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (eqEvalC.lam0.costSpec P (by includes) a b)) 600 (fun _ ↦ True)
    (List.zipWith (fun x z ↦ 1 + x + z) l r) 1 trivial
    (fun acc _ b _ ↦ ⟨trivial, by
      rw [appCost_fn, List.nil_append, eqEvalC.lam0.costEq P (by includes)]
      norm_num⟩)
  rw [List.length_zipWith] at h2
  omega

/-- **A dot product** (`dot`): `1000` a pair. -/
theorem dotC_cost (hP : Includes P dotC.costDeps) (l r : List E) :
    machineCost P dotC.costIdx [encodeValue l, encodeValue r] ≤ 1000 * min l.length r.length + 30 := by
  rw [dotC.costEq P hP]
  have h1 := listZipWith_le P (by includes) (fun x z : E ↦ x * z) (.closure eqEvalC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (eqEvalC.lam0.costSpec P (by includes) a b)) 600 l r
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, eqEvalC.lam0.costEq P (by includes)]
      norm_num)
  have h2 := listFoldl_le P (by includes) (fun a b : E ↦ a + b) (.closure sumEC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (sumEC.lam0.costSpec P (by includes) a b)) 60 (fun _ ↦ True)
    (List.zipWith (fun x1 x2 ↦ x1 * x2) l r) 0 trivial
    (fun acc _ b _ ↦ ⟨trivial, by
      rw [appCost_fn, List.nil_append, sumEC.lam0.costEq P (by includes)]
      norm_num⟩)
  rw [List.length_zipWith] at h2
  omega

theorem powersFrom_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.powersFrom.c1244.costDeps) :
    ∀ (acc base : E) (n : ℕ), n < 2 ^ 64 →
      machineCost P Auto.LeanVM.Protocol.Verifier.powersFrom.c1244.costIdx
        [encodeValue acc, encodeValue base, encodeValue n] ≤ 320 * n + 5
  | _, _, 0, _ => by rw [Auto.LeanVM.Protocol.Verifier.powersFrom.c1244.costEq_zero P hP]
  | acc, base, n + 1, hn => by
    rw [Auto.LeanVM.Protocol.Verifier.powersFrom.c1244.costEq_succ P hP, limbs_of_lt hn]
    have := powersFrom_cost hP (acc * base) base n (by omega)
    omega

/-- **The first `n` powers** (`powers`): `320` a power. -/
theorem powersC_cost (hP : Includes P powersC.costDeps) (base : E) (n : ℕ) (hn : n < 2 ^ 64) :
    machineCost P powersC.costIdx [encodeValue base, encodeValue n] ≤ 320 * n + 15 := by
  rw [powersC.costEq P hP]
  have := powersFrom_cost P (by includes) 1 base n hn
  omega

theorem length_eqKernel_foldl : ∀ (point out : List E),
    (point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).length =
      out.length * 2 ^ point.length
  | [], out => by simp
  | r :: point, out => by
    rw [List.foldl_cons, length_eqKernel_foldl point, List.length_append, List.length_map,
      List.length_map, List.length_cons, pow_succ]
    ring

theorem length_eqKernel (point : List E) : (eqKernel point).length = 2 ^ point.length := by
  rw [eqKernel, length_eqKernel_foldl]; simp

theorem eqKernel_loop_cost (hP : Includes P eqKernelC.costDeps) :
    ∀ (point out : List E),
      machineCost P listFoldl.costIdx [.closure eqKernelC.lam0.costIdx [], encodeValue out,
        encodeValue point] ≤ point.length * (2100 * (out.length * 2 ^ point.length) + 40) + 3
  | [], out => by
    rw [listFoldl.costEq_nil P (by includes) (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) _
      (fun a b ↦ RunsApp.of_spec (eqKernelC.lam0.costSpec P (by includes) a b))]
    simp
  | r :: point, out => by
    rw [listFoldl.costEq_cons P (by includes) (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) _
      (fun a b ↦ RunsApp.of_spec (eqKernelC.lam0.costSpec P (by includes) a b)), appCost_fn,
      List.nil_append, eqKernelC.lam0.costEq P (by includes)]
    have h1 := map_cost P (by includes) _ (.closure eqKernelC.lam0.lam0.costIdx [encodeValue r])
      (fun x ↦ RunsApp.of_spec (eqKernelC.lam0.lam0.costSpec P (by includes) r x)) 1000 out
      (fun x _ ↦ by
        rw [appCost_fn, List.cons_append, List.nil_append, eqKernelC.lam0.lam0.costEq P (by includes)]
        norm_num)
    have h2 := map_cost P (by includes) _ (.closure eqKernelC.lam0.lam1.costIdx [encodeValue r])
      (fun x ↦ RunsApp.of_spec (eqKernelC.lam0.lam1.costSpec P (by includes) r x)) 1000 out
      (fun x _ ↦ by
        rw [appCost_fn, List.cons_append, List.nil_append, eqKernelC.lam0.lam1.costEq P (by includes)]
        norm_num)
    have h3 := append_cost P (by includes) (out.map (· * (1 + r))) (out.map (· * r))
    have h4 := eqKernel_loop_cost hP point (out.map (· * (1 + r)) ++ out.map (· * r))
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h3 h4 ⊢
    have e : (out.length + out.length) * 2 ^ point.length = out.length * 2 ^ (point.length + 1) := by
      rw [pow_succ]; ring
    rw [e] at h4
    have hp : out.length ≤ out.length * 2 ^ (point.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have e2 : (point.length + 1) * (2100 * (out.length * 2 ^ (point.length + 1)) + 40) =
        point.length * (2100 * (out.length * 2 ^ (point.length + 1)) + 40) +
          (2100 * (out.length * 2 ^ (point.length + 1)) + 40) := by ring
    omega

/-- **The equality kernel** of `m` coordinates (`eqKernel`): `700` an entry and step. -/
theorem eqKernelC_cost (hP : Includes P eqKernelC.costDeps) (point : List E) :
    machineCost P eqKernelC.costIdx [encodeValue point] ≤
      point.length * (2100 * 2 ^ point.length + 40) + 20 := by
  rw [eqKernelC.costEq P hP]
  have := eqKernel_loop_cost P hP point [1]
  simp only [List.length_singleton, Nat.one_mul] at this
  omega

theorem length_foldPairs (r : E) : ∀ l : List E, (foldPairs r l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [foldPairs]
  | a :: b :: l => by simp only [foldPairs, List.length_cons, length_foldPairs r l]; omega

theorem foldPairs_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.foldPairs.c1251.costDeps) (r : E) :
    ∀ l : List E, machineCost P Auto.LeanVM.Protocol.Verifier.foldPairs.c1251.costIdx
      [encodeValue r, encodeValue l] ≤ 1100 * l.length + 10
  | [] => by rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1251.costEq_nil P hP]; omega
  | [_] => by rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1251.costEq_cons P hP]; simp
  | a :: b :: l => by
    rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1251.costEq_cons P hP]
    have := foldPairs_cost hP r l
    simp only [List.length_cons]
    omega

theorem length_foldl_foldPairs_le : ∀ (point mle : List E),
    (point.foldl (fun cur r ↦ foldPairs r cur) mle).length ≤ mle.length
  | [], _ => le_rfl
  | r :: point, mle => by
    rw [List.foldl_cons]
    exact (length_foldl_foldPairs_le point _).trans (by rw [length_foldPairs]; omega)

/-- **A multilinear evaluation** (`multilinearEval`): `1100` an entry and step. -/
theorem multilinearEvalC_cost (hP : Includes P multilinearEvalC.costDeps) (mle point : List E) :
    machineCost P multilinearEvalC.costIdx [encodeValue mle, encodeValue point] ≤
      point.length * (1100 * mle.length + 30) + 20 := by
  rw [multilinearEvalC.costEq P hP]
  have := listFoldl_le P (by includes) (fun cur r ↦ foldPairs r cur)
    (.closure multilinearEvalC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (multilinearEvalC.lam0.costSpec P (by includes) a b))
    (1100 * mle.length + 15) (fun cur : List E ↦ cur.length ≤ mle.length) point mle le_rfl
    (fun acc hacc b _ ↦ ⟨by rw [length_foldPairs]; omega, by
      rw [appCost_fn, List.nil_append, multilinearEvalC.lam0.costEq P (by includes)]
      have := foldPairs_cost P (by includes) b acc
      simp only [List.length_nil]
      omega⟩)
  have e : (1100 * mle.length + 15 + 11) * point.length ≤ point.length * (1100 * mle.length + 30) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  generalize List.foldl (fun cur r ↦ foldPairs r cur) mle point = L
  cases L <;> simp only <;> omega

end

end Recursion.NodeExtractor

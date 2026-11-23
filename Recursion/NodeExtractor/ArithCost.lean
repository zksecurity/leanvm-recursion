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

@[expose] public section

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

theorem powersFrom_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.powersFrom.c1219.costDeps) :
    ∀ (acc base : E) (n : ℕ), n < 2 ^ 64 →
      machineCost P Auto.LeanVM.Protocol.Verifier.powersFrom.c1219.costIdx
        [encodeValue acc, encodeValue base, encodeValue n] ≤ 320 * n + 5
  | _, _, 0, _ => by rw [Auto.LeanVM.Protocol.Verifier.powersFrom.c1219.costEq_zero P hP]
  | acc, base, n + 1, hn => by
    rw [Auto.LeanVM.Protocol.Verifier.powersFrom.c1219.costEq_succ P hP, limbs_of_lt hn]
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

theorem foldPairs_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.foldPairs.c1226.costDeps) (r : E) :
    ∀ l : List E, machineCost P Auto.LeanVM.Protocol.Verifier.foldPairs.c1226.costIdx
      [encodeValue r, encodeValue l] ≤ 1100 * l.length + 10
  | [] => by rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1226.costEq_nil P hP]; omega
  | [_] => by rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1226.costEq_cons P hP]; simp
  | a :: b :: l => by
    rw [Auto.LeanVM.Protocol.Verifier.foldPairs.c1226.costEq_cons P hP]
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

/-! ## The WHIR opening's weights -/

/-- **A level's enforced sum** (`enforcedSum`), `m` fold challenges, `n` queries, rows of at most
`2^m` lanes read. -/
def enforcedSumPrice (m n : ℕ) : ℕ := m * (2100 * 2 ^ m + 40) + (9000 * 2 ^ m + 1400) * n + 70

theorem enforcedSumC_cost (hP : Includes P enforcedSumC.costDeps) (rows : List (List E))
    (folds qws : List E) :
    machineCost P enforcedSumC.costIdx [encodeValue rows, encodeValue folds, encodeValue qws] ≤
      enforcedSumPrice folds.length qws.length := by
  rw [enforcedSumC.costEq P hP]
  have h1 := eqKernelC_cost P (by includes) folds
  have h2 := listZipWith_le P (by includes) (fun (a : E) (b : List E) ↦ (a, b))
    (.closure enforcedSumC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (enforcedSumC.lam1.costSpec P (by includes) a b)) 10 qws rows
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, enforcedSumC.lam1.costEq P (by includes)]
      norm_num)
  have h3 := listFoldl_le P (by includes) (fun total (x : E × List E) ↦ total + x.1 * dot x.2 (eqKernel folds))
    (.closure enforcedSumC.lam0.costIdx [encodeValue (eqKernel folds)])
    (fun a b ↦ RunsApp.of_spec (enforcedSumC.lam0.costSpec P (by includes) _ a b))
    (9000 * 2 ^ folds.length + 1300) (fun _ ↦ True) (qws.zip rows) 0 trivial
    (fun acc _ b _ ↦ ⟨trivial, by
      rw [appCost_fn, List.cons_append, List.nil_append, enforcedSumC.lam0.costEq P (by includes)]
      obtain ⟨w, row⟩ := b
      have := dotC_cost P (by includes) row (eqKernel folds)
      rw [length_eqKernel] at this
      have : min row.length (2 ^ folds.length) ≤ 2 ^ folds.length := min_le_right _ _
      simp only [List.length_cons, List.length_nil]
      omega⟩)
  rw [List.length_zip] at h3
  have hm : min qws.length rows.length ≤ qws.length := min_le_left _ _
  have e1 : (9000 * 2 ^ folds.length + 1300 + 11) * min qws.length rows.length ≤
      (9000 * 2 ^ folds.length + 1300 + 11) * qws.length := Nat.mul_le_mul_left _ hm
  have e2 : (9000 * 2 ^ folds.length + 1400) * qws.length =
      (9000 * 2 ^ folds.length + 1300 + 11) * qws.length + 89 * qws.length := by ring
  unfold enforcedSumPrice
  omega

/-- **A level's enforced sum of its opened rows** (`enfOf`), `m` fold challenges, `n` positions,
rows of at most `64` words. -/
def enfOfPrice (m n : ℕ) : ℕ := enforcedSumPrice m n + 3500 * n + 60

theorem enfOfC_cost (hP : Includes P enfOfC.costDeps) (i : ℕ) (lf : List E) (qs : List ℕ) (lam : E)
    (words : List (List K)) (hi : i < 2 ^ 64) (hq : qs.length < 2 ^ 63)
    (hw : ∀ row ∈ words, row.length ≤ 64) (hn : words.length ≤ qs.length) :
    machineCost P enfOfC.costIdx [encodeValue i, encodeValue lf, encodeValue qs, encodeValue lam,
      encodeValue words] ≤ enfOfPrice lf.length qs.length := by
  rw [enfOfC.costEq P hP, limbs_of_lt hi]
  have h2 := length_cost P (by includes) qs (by omega)
  have h3 := powersC_cost P (by includes) lam qs.length (by omega)
  have hpl : (powers lam qs.length).length = qs.length :=
    LeanVM.Protocol.Whir.Sound.length_powers lam qs.length
  unfold enfOfPrice
  split
  · have h1 := map_cost P (by includes) _ (.closure enfOfC.lam0.costIdx [])
      (fun a ↦ RunsApp.of_spec (enfOfC.lam0.costSpec P (by includes) a)) 2100 words
      (fun row hr ↦ by
        rw [appCost_fn, List.nil_append, enfOfC.lam0.costEq P (by includes), List.length_nil]
        have a1 := reverseAux_cost P (by includes) row []
        have a2 := map_cost P (by includes) _ (.closure ErasureCost.lanesOfC.lam0.costIdx [])
          (fun a ↦ RunsApp.of_spec (ErasureCost.lanesOfC.lam0.costSpec P (by includes) a)) 7 row.reverse
          (fun a _ ↦ by
            rw [appCost_fn, List.nil_append, ErasureCost.lanesOfC.lam0.costEq P (by includes),
              List.length_nil])
        rw [List.length_reverse] at a2
        have := hw row hr
        omega)
    have h4 := enforcedSumC_cost P (by includes) (words.map fun row ↦ row.reverse.map ofK) lf
      (powers lam qs.length)
    rw [hpl] at h4
    have : (2100 + 13) * words.length ≤ 3100 * qs.length := by omega
    omega
  · have h1 := map_cost P (by includes) _ (.closure enfOfC.lam1.costIdx [])
      (fun a ↦ RunsApp.of_spec (enfOfC.lam1.costSpec P (by includes) a)) 600 words
      (fun row hr ↦ by
        rw [appCost_fn, List.nil_append, enfOfC.lam1.costEq P (by includes), List.length_nil]
        have := ErasureCost.extRowC_cost P (by includes) row
        have := hw row hr
        omega)
    have h4 := enforcedSumC_cost P (by includes) (words.map extRow) lf (powers lam qs.length)
    rw [hpl] at h4
    have : (600 + 13) * words.length ≤ 3100 * qs.length := by omega
    omega

/-- **An inverse of an element of `K`** (`invE`). -/
theorem invEC_cost (hP : Includes P invEC.costDeps) (v : E) :
    machineCost P invEC.costIdx [encodeValue v] ≤ 2900 := by
  rw [invEC.costEq P hP]
  have := invK_cost P (by includes) (v.limb 0)
  split_ifs <;> omega

theorem subspaceRootsAuxD_cost (hP : Includes P Auto.Recursion.NodeExtractor.subspaceRootsAuxD.c1239.costDeps) :
    ∀ (n : ℕ) (last : E) (layer : List E), n < 2 ^ 64 →
      machineCost P Auto.Recursion.NodeExtractor.subspaceRootsAuxD.c1239.costIdx
        [encodeValue n, encodeValue last, encodeValue layer] ≤ n * (2100 * layer.length + 40) + 10
  | 0, _, _, _ => by rw [Auto.Recursion.NodeExtractor.subspaceRootsAuxD.c1239.costEq_zero P hP]; omega
  | n + 1, last, layer, hn => by
    rw [Auto.Recursion.NodeExtractor.subspaceRootsAuxD.c1239.costEq_succ P hP, limbs_of_lt hn]
    have h1 := map_cost P (by includes) _ (.closure subspaceRootsAuxDC.lam0.costIdx [encodeValue last])
      (fun x ↦ RunsApp.of_spec (subspaceRootsAuxDC.lam0.costSpec P (by includes) last x)) 2000 layer
      (fun x _ ↦ by
        rw [appCost_fn, List.cons_append, List.nil_append, subspaceRootsAuxDC.lam0.costEq P (by includes)]
        norm_num)
    have e : (n + 1) * (2100 * layer.length + 40) = n * (2100 * layer.length + 40) + (2100 * layer.length + 40) := by
      ring
    rcases hm : layer.map (fun value ↦ value * value + last * value) with _ | ⟨root, rest⟩
    · simp only; omega
    · simp only
      have hl : rest.length + 1 = layer.length := by
        have := congrArg List.length hm; simp at this; omega
      have h2 := subspaceRootsAuxD_cost hP n root rest (by omega)
      have h3 : n * (2100 * rest.length + 40) ≤ n * (2100 * layer.length + 40) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

/-- **The subspace roots** of `m ≤ 62` levels (`subspaceRootsD`). -/
theorem subspaceRootsDC_cost (hP : Includes P subspaceRootsDC.costDeps) (m : ℕ) (hm : m ≤ 62) :
    machineCost P subspaceRootsDC.costIdx [encodeValue m] ≤ m * (2100 * m + 40) + 50 * m + 60 := by
  rw [subspaceRootsDC.costEq P hP]
  have h1 := rangeLoop_cost P (by includes) m [] (by omega)
  have h2 := map_cost P (by includes) _ (.closure subspaceRootsDC.lam0.costIdx [])
    (fun i ↦ RunsApp.of_spec (subspaceRootsDC.lam0.costSpec P (by includes) i)) 20 (List.range m)
    (fun i hi ↦ by
      rw [appCost_fn, List.nil_append, subspaceRootsDC.lam0.costEq P (by includes), List.length_nil]
      have hi' := List.mem_range.1 hi
      have e1 : 2 ^ (i + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e2 : 1 <<< (i + 1) < 2 ^ 64 := by rw [Nat.one_shiftLeft]; exact e1
      rw [limbs_of_lt (by omega : i + 1 < 2 ^ 64), limbs_of_lt (by omega : i < 2 ^ 64), limbs_of_lt e1,
        limbs_of_lt e2]
      norm_num)
  have h3 := subspaceRootsAuxD_cost P (by includes) m 1
    ((List.range m).map fun i ↦ eOfNat (2 ^ (i + 1))) (by omega)
  simp only [List.length_map, List.length_range] at h2 h3
  omega

theorem length_subspaceRootsAuxD : ∀ (n : ℕ) (last : E) (layer : List E),
    (subspaceRootsAuxD n last layer).length ≤ layer.length
  | 0, _, _ => by simp [subspaceRootsAuxD]
  | n + 1, last, layer => by
    unfold subspaceRootsAuxD
    rcases hm : layer.map (fun value ↦ value * value + last * value) with _ | ⟨root, rest⟩
    · simp
    · have hl : rest.length + 1 = layer.length := by
        have := congrArg List.length hm; simp at this; omega
      have := length_subspaceRootsAuxD n root rest
      simp only [List.length_cons]
      omega

theorem length_subspaceRootsD (m : ℕ) : (subspaceRootsD m).length ≤ m + 1 := by
  have := length_subspaceRootsAuxD m 1 ((List.range m).map fun i ↦ eOfNat (2 ^ (i + 1)))
  simp only [subspaceRootsD, List.length_cons, List.length_map, List.length_range] at this ⊢
  omega

/-- **A query's product in the induced weight**, roots and inverses of at most `r` entries, a point
of `p` coordinates. -/
def inducedProductPrice (r p : ℕ) : ℕ := (30 * r + 2900) * p + 60

theorem inducedStepC_cost (hP : Includes P inducedStepC.costDeps) (roots inverses : List E)
    (acc : E × E) (cc : E × ℕ) (hc : cc.2 < 2 ^ 64) :
    machineCost P inducedStepC.costIdx [encodeValue roots, encodeValue inverses, encodeValue acc,
      encodeValue cc] ≤ 15 * (roots.length + inverses.length) + 2810 := by
  rw [inducedStepC.costEq P hP]
  obtain ⟨a, b⟩ := acc
  obtain ⟨c, k⟩ := cc
  simp only at hc ⊢
  have h1 := getD_cost P (by includes) inverses k 0 hc
  have h2 := getD_cost P (by includes) roots k 0 hc
  omega

theorem inducedProductC_cost (hP : Includes P inducedProductC.costDeps) (roots inverses point : List E)
    (weight : E) (query r : ℕ) (hq : query < 2 ^ 64) (hp : point.length < 2 ^ 63) (hr : roots.length ≤ r)
    (hi : inverses.length ≤ r) :
    machineCost P inducedProductC.costIdx [encodeValue roots, encodeValue inverses, encodeValue point,
      encodeValue weight, encodeValue query] ≤ inducedProductPrice r point.length := by
  rw [inducedProductC.costEq P hP, limbs_of_lt hq]
  have h1 := zipIdx_cost P (by includes) point 0 (by omega)
  have h2 := listFoldl_le P (by includes) (inducedStep roots inverses)
    (.closure inducedProductC.lam0.costIdx [encodeValue roots, encodeValue inverses])
    (fun a b ↦ RunsApp.of_spec (inducedProductC.lam0.costSpec P (by includes) roots inverses a b))
    (30 * r + 2830) (fun _ ↦ True) point.zipIdx (weight, eOfNat query) trivial
    (fun acc _ cc hcc ↦ ⟨trivial, by
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        inducedProductC.lam0.costEq P (by includes)]
      have hk := (List.mem_zipIdx hcc).2.1
      have := inducedStepC_cost P (by includes) roots inverses acc cc (by omega)
      simp only [List.length_cons, List.length_nil]
      omega⟩)
  rw [List.length_zipIdx] at h2
  unfold inducedProductPrice
  have e : (30 * r + 2900) * point.length = (30 * r + 2830 + 11) * point.length + 59 * point.length := by
    ring
  omega

/-- **The induced weight** of `m ≤ 62` levels, `n` queries, a point of `p` coordinates. -/
def inducedWeightPrice (m n p : ℕ) : ℕ :=
  m * (2100 * m + 40) + 50 * m + 3000 * (m + 1) + (inducedProductPrice (m + 1) p + 100) * n + 120

theorem inducedWeightDC_cost (hP : Includes P inducedWeightDC.costDeps) (m : ℕ) (qs : List ℕ)
    (qws point : List E) (hm : m ≤ 62) (hq : ∀ q ∈ qs, q < 2 ^ 64) (hp : point.length < 2 ^ 63) :
    machineCost P inducedWeightDC.costIdx [encodeValue m, encodeValue qs, encodeValue qws,
      encodeValue point] ≤ inducedWeightPrice m qs.length point.length := by
  rw [inducedWeightDC.costEq P hP]
  have hr := length_subspaceRootsD m
  have h1 := subspaceRootsDC_cost P (by includes) m hm
  have h2 := map_cost P (by includes) _ (.closure inducedWeightDC.lam1.costIdx [])
    (fun v ↦ RunsApp.of_spec (inducedWeightDC.lam1.costSpec P (by includes) v)) 2910 (subspaceRootsD m)
    (fun v _ ↦ by
      rw [appCost_fn, List.nil_append, inducedWeightDC.lam1.costEq P (by includes), List.length_nil]
      have := invEC_cost P (by includes) v
      omega)
  have h3 := listZipWith_le P (by includes) (fun (a : E) (b : ℕ) ↦ (a, b))
    (.closure inducedWeightDC.lam2.costIdx [])
    (fun a b ↦ RunsApp.of_spec (inducedWeightDC.lam2.costSpec P (by includes) a b)) 10 qws qs
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, inducedWeightDC.lam2.costEq P (by includes)]
      norm_num)
  have h4 := listFoldl_le P (by includes)
    (inducedSum (subspaceRootsD m) ((subspaceRootsD m).map invE) point)
    (.closure inducedWeightDC.lam0.costIdx [encodeValue point, encodeValue ((subspaceRootsD m).map invE),
      encodeValue (subspaceRootsD m)])
    (fun a b ↦ RunsApp.of_spec (inducedWeightDC.lam0.costSpec P (by includes) point _ _ a b))
    (inducedProductPrice (m + 1) point.length + 49) (fun _ ↦ True) (qws.zip qs) 0 trivial
    (fun acc _ wq hwq ↦ ⟨trivial, by
      rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        inducedWeightDC.lam0.costEq P (by includes), inducedSumC.costEq P (by includes)]
      obtain ⟨w, q⟩ := wq
      have hqq := hq q (List.of_mem_zip hwq).2
      have := inducedProductC_cost P (by includes) (subspaceRootsD m) ((subspaceRootsD m).map invE)
        point w q (m + 1) hqq hp hr (by rw [List.length_map]; exact hr)
      simp only [List.length_cons, List.length_nil]
      omega⟩)
  rw [List.length_zip] at h4
  have hmin : min qws.length qs.length ≤ qs.length := min_le_right _ _
  have e1 : (inducedProductPrice (m + 1) point.length + 49 + 11) * min qws.length qs.length ≤
      (inducedProductPrice (m + 1) point.length + 49 + 11) * qs.length := Nat.mul_le_mul_left _ hmin
  have e3 : (inducedProductPrice (m + 1) point.length + 100) * qs.length =
      (inducedProductPrice (m + 1) point.length + 49 + 11) * qs.length + 40 * qs.length := by ring
  have e2 : (2910 + 13) * (subspaceRootsD m).length ≤ 3000 * (m + 1) := by nlinarith
  unfold inducedWeightPrice
  omega

/-- **The ring weight** (`ringWeightD`), `c` coefficients, points of `r` coordinates. -/
theorem ringWeightDC_cost (hP : Includes P ringWeightDC.costDeps) (r rPrime coefficients : List E) :
    machineCost P ringWeightDC.costIdx [encodeValue r, encodeValue rPrime, encodeValue coefficients] ≤
      (2500 * r.length + 100) * coefficients.length + 20 := by
  rw [ringWeightDC.costEq P hP]
  have := listFoldl_le P (by includes)
    (fun (acc : E × List E) c ↦
      ((acc.1 + (List.zip acc.2 rPrime).foldl
        (fun product (vc : E × E) ↦ product * (1 + vc.1 + vc.2)) c), acc.2.map fun v ↦ v * v))
    (.closure ringWeightDC.lam0.costIdx [encodeValue rPrime])
    (fun a b ↦ RunsApp.of_spec (ringWeightDC.lam0.costSpec P (by includes) rPrime a b))
    (2500 * r.length + 80) (fun acc ↦ acc.2.length = r.length) coefficients (0, r) rfl
    (fun acc hacc c _ ↦ ⟨by simp [hacc], by
      rw [appCost_fn, List.cons_append, List.nil_append, ringWeightDC.lam0.costEq P (by includes)]
      have h1 := listZipWith_le P (by includes) (fun (a b : E) ↦ (a, b))
        (.closure ringWeightDC.lam0.lam1.costIdx [])
        (fun a b ↦ RunsApp.of_spec (ringWeightDC.lam0.lam1.costSpec P (by includes) a b)) 10 acc.2 rPrime
        (fun a _ b _ ↦ by
          rw [appCost_fn, List.nil_append, ringWeightDC.lam0.lam1.costEq P (by includes)]
          norm_num)
      have h2 := listFoldl_le P (by includes) (fun product (vc : E × E) ↦ product * (1 + vc.1 + vc.2))
        (.closure ringWeightDC.lam0.lam0.costIdx [])
        (fun a b ↦ RunsApp.of_spec (ringWeightDC.lam0.lam0.costSpec P (by includes) a b)) 700
        (fun _ ↦ True) (acc.2.zip rPrime) c trivial
        (fun p _ vc _ ↦ ⟨trivial, by
          rw [appCost_fn, List.nil_append, ringWeightDC.lam0.lam0.costEq P (by includes)]
          obtain ⟨v, w⟩ := vc
          simp⟩)
      have h3 := map_cost P (by includes) _ (.closure ringWeightDC.lam0.lam2.costIdx [])
        (fun v ↦ RunsApp.of_spec (ringWeightDC.lam0.lam2.costSpec P (by includes) v)) 1000 acc.2
        (fun v _ ↦ by
          rw [appCost_fn, List.nil_append, ringWeightDC.lam0.lam2.costEq P (by includes)]
          norm_num)
      rw [List.length_zip] at h2
      rw [hacc] at h1 h2 h3
      have : min r.length rPrime.length ≤ r.length := min_le_left _ _
      simp only [List.length_cons, List.length_nil]
      nlinarith⟩)
  have e : (2500 * r.length + 80 + 11) * coefficients.length ≤ (2500 * r.length + 100) * coefficients.length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **A selector point** (`selectorPoint`) of a selector below `2^64`. -/
theorem selectorPointC_cost (hP : Includes P selectorPointC.costDeps) (sel len : ℕ) (hs : sel < 2 ^ 64)
    (hl : len < 2 ^ 64) :
    machineCost P selectorPointC.costIdx [encodeValue sel, encodeValue len] ≤ 60 * len + 20 := by
  rw [selectorPointC.costEq P hP]
  have h1 := rangeLoop_cost P (by includes) len [] hl
  have h2 := map_cost P (by includes) _ (.closure selectorPointC.lam0.costIdx [encodeValue sel])
    (fun b ↦ RunsApp.of_spec (selectorPointC.lam0.costSpec P (by includes) sel b)) 20 (List.range len)
    (fun b hb ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, selectorPointC.lam0.costEq P (by includes)]
      have hb' := List.mem_range.1 hb
      rw [limbs_of_lt hs, limbs_of_lt (by omega : b < 2 ^ 64),
        limbs_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hs),
        limbs_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (Nat.shiftRight_le _ _) hs))]
      norm_num)
  rw [List.length_range] at h2
  omega

/-- **A placement's selector weight** (`eqAbove`), a point of at most `p` coordinates. -/
theorem eqAboveC_cost (hP : Includes P eqAboveC.costDeps) (pl : Placement) (point : List E)
    (hi : pl.index < 2 ^ 64) (hv : pl.variableCount ≤ 64) (hp : point.length < 2 ^ 63) :
    machineCost P eqAboveC.costIdx [encodeValue pl, encodeValue point] ≤ 1200 * point.length + 1300 := by
  rw [eqAboveC.costEq P hP, limbs_of_lt hi, limbs_of_lt (by omega : pl.variableCount < 2 ^ 64),
    limbs_of_lt (by omega : point.length < 2 ^ 64)]
  have h1 := length_cost P (by includes) point (by omega)
  have h2 := selectorPointC_cost P (by includes) (pl.index >>> pl.variableCount)
    (point.length - pl.variableCount) (lt_of_le_of_lt (Nat.shiftRight_le _ _) hi) (by omega)
  have h3 := drop_cost P (by includes) pl.variableCount point (by omega)
  have h4 := eqEvalC_cost P (by includes)
    (selectorPoint (pl.index >>> pl.variableCount) (point.length - pl.variableCount))
    (point.drop pl.variableCount)
  have : min (selectorPoint (pl.index >>> pl.variableCount) (point.length - pl.variableCount)).length
      (point.drop pl.variableCount).length ≤ point.length := by
    simp only [List.length_drop]; omega
  simp only [max_self]
  omega

/-! ## The claims of the opening -/

theorem stackValueC_cost' (hP : Includes P stackValueC.costDeps) (c : StackD) :
    machineCost P stackValueC.costIdx [encodeValue c] ≤ 7 := by
  rw [stackValueC.costEq P hP]
  cases c <;> simp

/-- **A glued claim's weight has bounded data**: an out-of-domain point of at most `M` coordinates,
or a query group of a message log at most `62` and at most `Q` positions below `2^64`. -/
def WeightD.Ok (M Q : ℕ) : WeightD → Prop
  | .ood point => point.length ≤ M
  | .induced m qs _ => m ≤ 62 ∧ qs.length ≤ Q ∧ ∀ q ∈ qs, q < 2 ^ 64

/-- **A stacked claim has bounded data**: ring switching's placement of a selector below `2^64` and
at most `64` variables, its point of at most `M` coordinates and at most `64` coefficients; a
column's point of at most `M` coordinates. -/
def StackD.Ok (M : ℕ) : StackD → Prop
  | .ring pl point coefficients _ =>
    pl.index < 2 ^ 64 ∧ pl.variableCount ≤ 64 ∧ point.length ≤ M ∧ coefficients.length ≤ 64
  | .column point _ => point.length ≤ M

/-- **A glued claim's weight**, data within `M` and `Q`, at a point of `X` coordinates. -/
def weightEvalPrice (M Q X : ℕ) : ℕ := 1100 * M + inducedWeightPrice 62 Q X + 60

theorem inducedWeightPrice_mono {m m' n n' p : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    inducedWeightPrice m n p ≤ inducedWeightPrice m' n' p := by
  unfold inducedWeightPrice inducedProductPrice
  have a := Nat.mul_le_mul hm (show 2100 * m + 40 ≤ 2100 * m' + 40 by omega)
  have b := Nat.mul_le_mul (show (30 * (m + 1) + 2900) * p + 60 + 100 ≤ (30 * (m' + 1) + 2900) * p + 60 + 100 by
    have := Nat.mul_le_mul_right p (show 30 * (m + 1) + 2900 ≤ 30 * (m' + 1) + 2900 by omega); omega) hn
  omega

theorem weightEvalC_cost (hP : Includes P weightEvalC.costDeps) (M Q : ℕ) (w : WeightD) (x : List E)
    (hw : w.Ok M Q) (hx : x.length < 2 ^ 63) :
    machineCost P weightEvalC.costIdx [encodeValue w, encodeValue x] ≤ weightEvalPrice M Q x.length := by
  rw [weightEvalC.costEq P hP]
  unfold weightEvalPrice
  cases w with
  | ood point =>
    have := eqEvalC_cost P (by includes) point x
    simp only [WeightD.Ok] at hw
    have : min point.length x.length ≤ M := le_trans (min_le_left _ _) hw
    simp only
    omega
  | induced m qs qws =>
    obtain ⟨hm, hq, hqs⟩ := hw
    have h1 := inducedWeightDC_cost P (by includes) m qs qws x hm hqs hx
    have h2 := inducedWeightPrice_mono (p := x.length) hm hq
    simp only
    omega

/-- **A stacked claim's weight**, data within `M`, at a point of `X` coordinates. -/
def stackWeightPrice (M X : ℕ) : ℕ := 1300 * X + (2500 * M + 100) * 64 + 1100 * M + 2200

theorem stackWeightC_cost (hP : Includes P stackWeightC.costDeps) (M : ℕ) (c : StackD) (x : List E)
    (hc : c.Ok M) (hx : x.length < 2 ^ 63) :
    machineCost P stackWeightC.costIdx [encodeValue c, encodeValue x] ≤ stackWeightPrice M x.length := by
  rw [stackWeightC.costEq P hP]
  unfold stackWeightPrice
  cases c with
  | ring pl point coefficients target =>
    obtain ⟨hi, hv, hp, hco⟩ := hc
    simp only
    have h1 := eqAboveC_cost P (by includes) pl x hi hv hx
    have h2 := take_cost_length P (by includes) pl.variableCount x (by omega)
    have h3 := ringWeightDC_cost P (by includes) point (x.take pl.variableCount) coefficients
    have h4 : (2500 * point.length + 100) * coefficients.length ≤ (2500 * M + 100) * 64 :=
      Nat.mul_le_mul (by omega) hco
    omega
  | column point value =>
    simp only [StackD.Ok] at hc
    simp only
    have := eqEvalC_cost P (by includes) point x
    have : min point.length x.length ≤ M := le_trans (min_le_left _ _) hc
    have := Nat.zero_le ((2500 * M + 100) * 64)
    omega

/-- **The claims batched: the value** (`batchedTD`), `n` claims. -/
theorem batchedTDC_cost (hP : Includes P batchedTDC.costDeps) (cs : List StackD) (ρ : E)
    (hn : cs.length < 2 ^ 63) :
    machineCost P batchedTDC.costIdx [encodeValue cs, encodeValue ρ] ≤ 1400 * cs.length + 70 := by
  rw [batchedTDC.costEq P hP]
  have h1 := length_cost P (by includes) cs (by omega)
  have h2 := powersC_cost P (by includes) ρ cs.length (by omega)
  have h3 := map_cost P (by includes) _ (.closure batchedTDC.lam0.costIdx [])
    (fun c ↦ RunsApp.of_spec (batchedTDC.lam0.costSpec P (by includes) c)) 20 cs
    (fun c _ ↦ by
      rw [appCost_fn, List.nil_append, batchedTDC.lam0.costEq P (by includes), List.length_nil]
      have := stackValueC_cost' P (by includes) c
      omega)
  have h4 := dotC_cost P (by includes) (powers ρ cs.length) (cs.map StackD.value)
  have : min (powers ρ cs.length).length (cs.map StackD.value).length ≤ cs.length := by
    simp
  omega

/-- **The claims batched: the weight** (`batchedWD`), `n` claims of data within `M`, at a point of
`X` coordinates. -/
def batchedWDPrice (n M X : ℕ) : ℕ := (stackWeightPrice M X + 1400) * n + 70

theorem batchedWDC_cost (hP : Includes P batchedWDC.costDeps) (M : ℕ) (cs : List StackD) (ρ : E)
    (x : List E) (hn : cs.length < 2 ^ 63) (hc : ∀ c ∈ cs, c.Ok M) (hx : x.length < 2 ^ 63) :
    machineCost P batchedWDC.costIdx [encodeValue cs, encodeValue ρ, encodeValue x] ≤
      batchedWDPrice cs.length M x.length := by
  rw [batchedWDC.costEq P hP]
  have h1 := length_cost P (by includes) cs (by omega)
  have h2 := powersC_cost P (by includes) ρ cs.length (by omega)
  have h3 := map_cost P (by includes) _ (.closure batchedWDC.lam0.costIdx [encodeValue x])
    (fun c ↦ RunsApp.of_spec (batchedWDC.lam0.costSpec P (by includes) x c)) (stackWeightPrice M x.length + 10) cs
    (fun c hc' ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, batchedWDC.lam0.costEq P (by includes)]
      have := stackWeightC_cost P (by includes) M c x (hc c hc') hx
      simp only [List.length_cons, List.length_nil]
      omega)
  have h4 := dotC_cost P (by includes) (powers ρ cs.length) (cs.map fun c ↦ c.weight x)
  have : min (powers ρ cs.length).length (cs.map fun c ↦ c.weight x).length ≤ cs.length := by
    simp
  unfold batchedWDPrice
  have e : (stackWeightPrice M x.length + 1400) * cs.length =
      (stackWeightPrice M x.length + 10 + 13) * cs.length + 1377 * cs.length := by ring
  omega

/-- **A point rotated** (`rotD`) by at most `64`. -/
theorem rotDC_cost (hP : Includes P rotDC.costDeps) (j : ℕ) (l : List E) (hj : j ≤ 64) :
    machineCost P rotDC.costIdx [encodeValue j, encodeValue l] ≤ 11 * l.length + 2200 := by
  rw [rotDC.costEq P hP]
  have h1 := drop_cost P (by includes) j l (by omega)
  have h2 := take_cost P (by includes) j l (by omega)
  have h3 := append_cost P (by includes) (l.drop j) (l.take j)
  rw [List.length_drop] at h3
  omega

end

end Recursion.NodeExtractor

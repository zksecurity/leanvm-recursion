/-
  Recursion.Split.PairModel

  A pair of permutations as an object that answers half queries: its edges, the preset log of a set
  of edges, and a computation that logs its own half queries.
-/

import Recursion.Advice.Transfer
import Recursion.Split.Preset

/-!
# A pair of permutations as an object

A pair of permutations `T = (U, V)` answers half queries (`PermutationPair.ans`); its edges are
triples of a half, an input and its output (`HalfEdge`, `pairHolds`), and the answer `a` of a half
query `q` is the edge `halfEdge q a`, which holds of `T` exactly when `T` answers `q` by `a`
(`pairHolds_halfEdge`). So the transfer of `Recursion/Advice/Transfer.lean` applies to pairs of
permutations, the cost of a half query one (`halfCost_eq`).

**The preset log of a set of edges** (`presetLogOf L`): each `U` edge as an inverse `U` query and
each `V` edge as a forward `V` query. Its completions are the pairs that contain the edges
(`ext_presetLogOf`), and it has no forward `U` query (`openU_presetLogOf`).

**A computation that logs its half queries** (`logSplit`): run against the pair, it is the
logged run (`simulateQ_logSplit`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open Recursion.Advice
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Edges of a pair of permutations -/

/-- An edge of a pair of permutations: the half (`false` for `U`, `true` for `V`), an input and its
output. -/
abbrev HalfEdge : Type := Bool × KeccakState × KeccakState

/-- **An edge holds of the pair** when its half maps its input to its output. -/
def pairHolds (T : PermutationPair) (e : HalfEdge) : Prop :=
    (if e.1 then T.2 else T.1) e.2.1 = e.2.2

instance (T : PermutationPair) (e : HalfEdge) : Decidable (pairHolds T e) := by
  unfold pairHolds; infer_instance

/-- The edge of the answer `a` of a half query. -/
def halfEdge : HalfQuery → KeccakState → HalfEdge
  | .fwd .u x, a => (false, x, a)
  | .inv .u m, a => (false, a, m)
  | .fwd .v m, a => (true, m, a)
  | .inv .v y, a => (true, a, y)

theorem pairHolds_halfEdge (T : PermutationPair) (q : HalfQuery) (a : KeccakState) :
    pairHolds T (halfEdge q a) ↔ T.ans q = a := by
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩
  · rfl
  · rfl
  · show T.1 a = y ↔ T.1.symm y = a
    exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply], fun h ↦ by rw [← h, Equiv.apply_symm_apply]⟩
  · show T.2 a = y ↔ T.2.symm y = a
    exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply], fun h ↦ by rw [← h, Equiv.apply_symm_apply]⟩

/-- The pair's answers, as an object's answers to half queries. -/
def halvesAns (T : PermutationPair) (q : HalfQuery) : (HalfQuery →ₒ KeccakState) q := T.ans q

theorem halfCost_eq : halfCost = modelCost (spec := (HalfQuery →ₒ KeccakState)) := by
  funext t
  rcases t with n | q <;> rfl

/-! ## The preset log of a set of edges -/

/-- The log entry of an edge: a `U` edge as an inverse `U` query, a `V` edge as a forward `V`
query. -/
def edgeEntry : HalfEdge → HalfQuery × KeccakState
  | (false, x, m) => (.inv .u m, x)
  | (true, m, y) => (.fwd .v m, y)

/-- **The preset log of a set of edges.** -/
noncomputable def presetLogOf (L : Finset HalfEdge) : SplitLog := L.toList.map edgeEntry

theorem ans_edgeEntry (T : PermutationPair) (e : HalfEdge) :
    T.ans (edgeEntry e).1 = (edgeEntry e).2 ↔ pairHolds T e := by
  obtain ⟨_ | _, x, y⟩ := e
  · show T.1.symm y = x ↔ T.1 x = y
    exact ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply], fun h ↦ by rw [← h, Equiv.symm_apply_apply]⟩
  · rfl

theorem ext_presetLogOf (L : Finset HalfEdge) :
    ext (presetLogOf L) = containingIn pairHolds L := by
  ext T
  rw [mem_ext, mem_containingIn]
  simp only [presetLogOf, List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ans_edgeEntry]

theorem length_presetLogOf (L : Finset HalfEdge) : (presetLogOf L).length = L.card := by
  simp [presetLogOf]

theorem openU_presetLogOf (L : Finset HalfEdge) : openU (presetLogOf L) = 0 := by
  have h : fwdUOuts (presetLogOf L) = [] := by
    simp only [fwdUOuts, presetLogOf, List.filterMap_map, List.filterMap_eq_nil_iff]
    intro e _
    obtain ⟨_ | _, x, y⟩ := e <;> rfl
  simp [openU, h]

/-! ## Logging the half queries -/

/-- **Logging the half queries**: a coin is a coin, a half query is asked and recorded with its
answer. -/
def logSplit : QueryImpl SplitOracles (StateT SplitLog (OracleComp SplitOracles))
  | .inl n => liftM (liftM (SplitOracles.query (.inl n)) : OracleComp SplitOracles (Fin (n + 1)))
  | .inr q => StateT.mk fun ℓ ↦ (fun a : KeccakState ↦ (a, ℓ ++ [(q, a)])) <$>
      (liftM (SplitOracles.query (.inr q)) : OracleComp SplitOracles KeccakState)

theorem logSplit_run (T : PermutationPair) (t : SplitOracles.Domain) (ℓ : SplitLog) :
    simulateQ (modelAnswers halvesAns T) ((logSplit t).run ℓ) = (loggedSplit T t).run ℓ := by
  rcases t with n | q
  · simp [logSplit, loggedSplit, modelAnswers]
  · simp [logSplit, loggedSplit, modelAnswers, halvesAns]

/-- **Against the pair, a computation logging its half queries is the logged run.** -/
theorem simulateQ_logSplit (T : PermutationPair) {β : Type} :
    ∀ (X : OracleComp SplitOracles β) (ℓ : SplitLog),
      simulateQ (modelAnswers halvesAns T) ((simulateQ logSplit X).run ℓ) =
        (simulateQ (loggedSplit T) X).run ℓ := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro ℓ; simp
  | query_bind t k ih =>
    intro ℓ
    rw [run_simulateQ_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [logSplit_run]
    exact bind_congr fun us ↦ ih _ _

end Recursion.Split

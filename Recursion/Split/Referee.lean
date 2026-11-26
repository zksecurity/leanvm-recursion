/-
  Recursion.Split.Referee

  The referee: the calls of the IV's string, then a seeded verifier answered by a hash and the
  permutation; its query bound, and its calls on the pair.
-/

import Recursion.Split.Derived
import Recursion.HashReads
import LeanVM.Protocol.Rpm.Duplex

/-!
# The referee

The referee (`refereeP s₀ H Vs`) hashes the string `s₀` over the permutation, then runs the
seeded verifiers `Vs d` at its digest `d` in turn (`refereeRun`), each as an oracle computation
(`verifierComp`) answered by the hash `H d` and the permutation (`refImpl`, `refereeRun_eq`, from
leanVM's `simulateQ_verify`). For at most `k` verifiers of at most `verifierQueries` queries each
it makes at most `s₀.length / 136 + 1 + k · verifierQueries` permutation queries
(`isTotalQueryBound_refereeP`): exactly the blocks of `s₀` (`isTotalQueryBound_keccak256With`), and
at most one per query of a verifier. leanVM's verifier
makes at most `leanVmQueryBound = verifierQueries` (`isTotalQueryBound_verifierComp`).

On the pair its calls (`refereeCalls`) are the block inputs of `s₀` (`absorbCalls`) followed by
the permutation queries the verifiers make under the hash and the permutation (`refereeCalls_eq`,
recursion's `queriesUnder`). Under the duplex discipline (`DuplexVm`, for leanVM's verifier
`duplexVm_verifierComp`, from `duplexVm_verifier`) every one of the latter keeps lanes `16 … 24`
of the zero state or of the answer of an earlier one (`verifyCalls_admissible`,
`verifyCalls_cap8`).

This file is not a `module`: leanVM's duplex discipline (`LeanVM.Protocol.Rpm.Duplex`) is not.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm
open OracleComp OracleSpec

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The referee as a simulation of the verifier -/

/-- The referee's answers to the verifier's queries: the hash `H`, and a permutation query. -/
def refImpl (H : Bytes → Option Digest) : QueryImpl KeccakCalls (OptionT (OracleComp PSpec))
  | .inl x => OptionT.mk (pure (H x))
  | .inr s => OptionT.lift (query (spec := PSpec) s)

/-- **One verification of the referee** is the seeded verifier answered by the hash and the
permutation. -/
theorem refereeRun_eq (H : Bytes → Option Digest) (v : Seed × VerifierProgram Bool × Proof) :
    refereeRun H v =
      ((simulateQ (refImpl H) (verifierComp v.1 v.2.1 v.2.2)).run >>= fun _ ↦ pure ()) := by
  simp only [refereeRun, simulateQ_verify]
  rfl

/-! ## The query bound -/

theorem isTotalQueryBound_absorbWith :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes),
      IsTotalQueryBound (absorbWith (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) n s
        data) (n + 1)
  | 0, s, data => by
    simp only [absorbWith, absorbBlockWith]
    exact (isTotalQueryBound_query_bind_iff (mx := pure)).mpr ⟨by omega, fun _ ↦ trivial⟩
  | n + 1, s, data => by
    simp only [absorbWith, absorbBlockWith]
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact isTotalQueryBound_bind
      ((isTotalQueryBound_query_bind_iff (mx := pure)).mpr ⟨by omega, fun _ ↦ trivial⟩)
      fun s' ↦ isTotalQueryBound_absorbWith n s' _

theorem isTotalQueryBound_keccak256With (data : Bytes) :
    IsTotalQueryBound (keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s)
      data) (data.length / rate + 1) := by
  simp only [keccak256With]
  rw [show data.length / rate + 1 = (data.length / rate + 1) + 0 by omega]
  exact isTotalQueryBound_bind (isTotalQueryBound_absorbWith _ _ _) fun _ ↦ trivial

/-- A computation answered by the referee's answers makes at most one permutation query per
query. -/
theorem isTotalQueryBound_refImpl (H : Bytes → Option Digest) {α : Type} :
    ∀ (oa : OracleComp KeccakCalls α) (n : ℕ), IsTotalQueryBound oa n →
      IsTotalQueryBound (simulateQ (refImpl H) oa).run n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; trivial
  | query_bind t k ih =>
    intro n hn
    rw [isTotalQueryBound_query_bind_iff] at hn
    obtain ⟨hpos, hk⟩ := hn
    rw [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind]
    rw [show n = 1 + (n - 1) by omega]
    refine isTotalQueryBound_bind (n₁ := 1) (n₂ := n - 1) ?_ fun o ↦ ?_
    · rcases t with x | s
      · exact (isTotalQueryBound_zero_iff.mpr ⟨_, rfl⟩).mono (by omega)
      · simp only [refImpl, OptionT.run_lift]
        exact (isTotalQueryBound_query_bind_iff (mx := fun a ↦ pure (some a))).mpr
          ⟨by omega, fun _ ↦ trivial⟩
    · rcases o with _ | u
      · exact (isTotalQueryBound_zero_iff.mpr ⟨_, rfl⟩).mono (Nat.zero_le _)
      · exact ih u (n - 1) (hk u)

theorem isTotalQueryBound_foldr {α : Type} (l : List α) (f : α → OracleComp PSpec Unit) (n : ℕ)
    (hf : ∀ a ∈ l, IsTotalQueryBound (f a) n) :
    IsTotalQueryBound (l.foldr (fun a r ↦ f a >>= fun _ ↦ r) (pure ())) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact isTotalQueryBound_bind (hf a (List.mem_cons_self ..)) fun _ ↦
      ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)

/-- **The referee's query bound**: the blocks of `s₀` and at most `verifierQueries` permutation
queries for each verification, for verifiers of at most `verifierQueries` queries and at most `k`
verifications. -/
theorem isTotalQueryBound_refereeP (s₀ : Bytes) (H : Digest → Bytes → Option Digest)
    (Vs : Digest → List (Seed × VerifierProgram Bool × Proof)) (k : ℕ)
    (hk : ∀ d, (Vs d).length ≤ k)
    (hV : ∀ d, ∀ v ∈ Vs d, IsTotalQueryBound (verifierComp v.1 v.2.1 v.2.2) verifierQueries) :
    IsTotalQueryBound (refereeP s₀ H Vs) (s₀.length / rate + 1 + k * verifierQueries) := by
  unfold refereeP
  refine isTotalQueryBound_bind (isTotalQueryBound_keccak256With _) fun d ↦ ?_
  refine (isTotalQueryBound_foldr (Vs d) _ verifierQueries fun v hv ↦ ?_).mono
    (Nat.mul_le_mul_right _ (hk d))
  rw [refereeRun_eq, show verifierQueries = verifierQueries + 0 from rfl]
  exact isTotalQueryBound_bind (isTotalQueryBound_refImpl _ _ _ (hV d v hv)) fun _ ↦ trivial

/-- **leanVM's verifier makes at most `verifierQueries` queries.** -/
theorem isTotalQueryBound_verifierComp (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) :
    IsTotalQueryBound (verifierComp (seedOf prog input) (programOf prog input) π)
      verifierQueries := by
  have := isTotalQueryBound_leanVm (bytecodeWords prog) (publicInputDigest input) π
  rw [leanVmQueryBound_eq] at this
  exact this

/-! ## The referee's calls on the pair -/

/-- The calls a computation over the permutation makes when `f` answers them. -/
def pcalls (f : KeccakState → KeccakState) {α : Type} : OracleComp PSpec α → List KeccakState
  | PFunctor.FreeM.pure _ => []
  | PFunctor.FreeM.liftBind s k => s :: pcalls f (k (f s))

/-- The value of a computation over the permutation when `f` answers it. -/
def peval (f : KeccakState → KeccakState) {α : Type} : OracleComp PSpec α → α
  | PFunctor.FreeM.pure a => a
  | PFunctor.FreeM.liftBind s k => peval f (k (f s))

theorem pcalls_bind (f : KeccakState → KeccakState) {α β : Type} (k : α → OracleComp PSpec β) :
    ∀ oa : OracleComp PSpec α, pcalls f (oa >>= k) = pcalls f oa ++ pcalls f (k (peval f oa))
  | PFunctor.FreeM.pure a => rfl
  | PFunctor.FreeM.liftBind s k' => by
    change s :: pcalls f (k' (f s) >>= k) = s :: (pcalls f (k' (f s)) ++ _)
    rw [pcalls_bind f k (k' (f s))]
    rfl

theorem peval_bind (f : KeccakState → KeccakState) {α β : Type} (k : α → OracleComp PSpec β) :
    ∀ oa : OracleComp PSpec α, peval f (oa >>= k) = peval f (k (peval f oa))
  | PFunctor.FreeM.pure a => rfl
  | PFunctor.FreeM.liftBind s k' => by
    change peval f (k' (f s) >>= k) = _
    rw [peval_bind f k (k' (f s))]
    rfl

@[simp] theorem pcalls_pure (f : KeccakState → KeccakState) {α : Type} (a : α) :
    pcalls f (pure a : OracleComp PSpec α) = [] := rfl

@[simp] theorem peval_pure (f : KeccakState → KeccakState) {α : Type} (a : α) :
    peval f (pure a : OracleComp PSpec α) = a := rfl

theorem pcalls_query (f : KeccakState → KeccakState) (s : KeccakState) :
    pcalls f (query (spec := PSpec) s : OracleComp PSpec KeccakState) = [s] := rfl

theorem peval_query (f : KeccakState → KeccakState) (s : KeccakState) :
    peval f (query (spec := PSpec) s : OracleComp PSpec KeccakState) = f s := rfl

/-- The recording run of a computation over the permutation, on the pair. -/
theorem run_simulateQ_recordP (T : PermutationPair) {α : Type} :
    ∀ (oa : OracleComp PSpec α) (xs : List KeccakState),
      ((simulateQ (recordP T) oa).run xs).run = (peval T.perm oa, xs ++ pcalls T.perm oa)
  | PFunctor.FreeM.pure a, xs => by simp [simulateQ_pure, pcalls, peval]
  | PFunctor.FreeM.liftBind s k, xs => by
    change ((recordP T s >>= fun u ↦ simulateQ (recordP T) (k u)).run xs).run = _
    change ((simulateQ (recordP T) (k (T.perm s))).run (xs ++ [s])).run = _
    rw [run_simulateQ_recordP T (k (T.perm s)) (xs ++ [s])]
    simp [pcalls, peval]

theorem refereeCalls_def (T : PermutationPair) (r : OracleComp PSpec Unit) :
    refereeCalls T r = pcalls T.perm r := by
  simp [refereeCalls, run_simulateQ_recordP]

/-- The input of the permutation that absorbs `block` into `s`. -/
def blockInput (s : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i

/-- **The calls of an absorption**: the block inputs, each state the permutation's answer at the
previous one. -/
def absorbCalls (f : KeccakState → KeccakState) : ℕ → KeccakState → List UInt8 → List KeccakState
  | 0, s, data => [blockInput s (padBlock data)]
  | n + 1, s, data =>
    blockInput s (data.take rate) :: absorbCalls f n (f (blockInput s (data.take rate)))
      (data.drop rate)

theorem pcalls_absorbWith (f : KeccakState → KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
      pcalls f (absorbWith (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) n s data) =
          absorbCalls f n s data ∧
        peval f (absorbWith (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) n s data) =
          Id.run (absorbWith (m := Id) (fun s ↦ pure (f s)) n s data)
  | 0, s, data => ⟨rfl, rfl⟩
  | n + 1, s, data => by
    obtain ⟨h1, h2⟩ := pcalls_absorbWith f n (f (blockInput s (data.take rate))) (data.drop rate)
    change pcalls f (query (spec := PSpec) (blockInput s (data.take rate)) >>= fun st ↦
        absorbWith (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) n st (data.drop rate)) =
          _ ∧
      peval f (query (spec := PSpec) (blockInput s (data.take rate)) >>= fun st ↦
        absorbWith (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) n st (data.drop rate)) =
          _
    rw [pcalls_bind, peval_bind, pcalls_query, peval_query, h1, h2]
    exact ⟨rfl, rfl⟩

/-- The calls of the referee's verifier: the permutation queries the verifier makes under the
answers. -/
def verifyCalls (H : Bytes → Option Digest) (f : KeccakState → KeccakState) {α : Type}
    (oa : OracleComp KeccakCalls α) : List KeccakState :=
  (queriesUnder (answersImpl H (fun s ↦ some (f s))) oa).filterMap fun t ↦ match t with
    | .inl _ => none
    | .inr s => some s

theorem pcalls_refImpl (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    {α : Type} : ∀ oa : OracleComp KeccakCalls α,
      pcalls f (simulateQ (refImpl H) oa).run = verifyCalls H f oa
  | PFunctor.FreeM.pure a => rfl
  | PFunctor.FreeM.liftBind (.inl x) k => by
    change pcalls f (refImpl H (.inl x) >>= fun u ↦ simulateQ (refImpl H) (k u)).run =
      verifyCalls (H) f (PFunctor.FreeM.liftBind (.inl x) k)
    rw [OptionT.run_bind]
    simp only [verifyCalls, queriesUnder, answersImpl, refImpl, OptionT.run_mk, List.filterMap_cons]
    rcases hx : H x with _ | u
    · simp [Option.elimM]
    · simp only [Option.elimM, pure_bind, Option.elim]
      exact pcalls_refImpl H f (k u)
  | PFunctor.FreeM.liftBind (.inr s) k => by
    change pcalls f (refImpl H (.inr s) >>= fun u ↦ simulateQ (refImpl H) (k u)).run =
      verifyCalls (H) f (PFunctor.FreeM.liftBind (.inr s) k)
    rw [OptionT.run_bind]
    simp only [verifyCalls, queriesUnder, answersImpl, refImpl, OptionT.run_lift, Option.elimM,
      bind_assoc, pure_bind, Option.elim, List.filterMap_cons]
    rw [pcalls_bind, pcalls_query, peval_query, List.singleton_append]
    exact congrArg (s :: ·) (pcalls_refImpl H f (k (f s)))

theorem pcalls_foldr (f : KeccakState → KeccakState) {α : Type} (g : α → OracleComp PSpec Unit) :
    ∀ l : List α, pcalls f (l.foldr (fun a r ↦ g a >>= fun _ ↦ r) (pure ())) =
      l.flatMap fun a ↦ pcalls f (g a)
  | [] => rfl
  | a :: l => by
    rw [List.foldr_cons, pcalls_bind, pcalls_foldr f g l, List.flatMap_cons]

/-- **A verification's calls on the pair** are the verifier's calls under the hash. -/
theorem pcalls_refereeRun (f : KeccakState → KeccakState) (H : Bytes → Option Digest)
    (v : Seed × VerifierProgram Bool × Proof) :
    pcalls f (refereeRun H v) = verifyCalls H f (verifierComp v.1 v.2.1 v.2.2) := by
  rw [refereeRun_eq, pcalls_bind, pcalls_refImpl, pcalls_pure, List.append_nil]

/-- **The referee's calls on the pair**: the block inputs of `s₀`, then, for each verification,
the permutation queries of the verifier under the hash, at the digest of `s₀` over the
permutation. -/
theorem refereeCalls_eq (T : PermutationPair) (s₀ : Bytes) (H : Digest → Bytes → Option Digest)
    (Vs : Digest → List (Seed × VerifierProgram Bool × Proof)) :
    refereeCalls T (refereeP s₀ H Vs) =
      absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ ++
        (Vs (Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀))).flatMap fun v ↦
          verifyCalls (H (Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀))) T.perm
            (verifierComp v.1 v.2.1 v.2.2) := by
  rw [refereeCalls_def]
  unfold refereeP
  rw [pcalls_bind, pcalls_foldr]
  obtain ⟨h1, h2⟩ := pcalls_absorbWith T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀
  have hk : pcalls T.perm (keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s)
      s₀) = absorbCalls T.perm (s₀.length / rate) (Vector.replicate 25 0) s₀ ∧
      peval T.perm (keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) s₀) =
        Id.run (keccak256With (fun s ↦ pure (T.perm s)) s₀) := by
    simp only [keccak256With]
    rw [pcalls_bind, peval_bind, h1, pcalls_pure, List.append_nil, peval_pure, h2]
    exact ⟨rfl, rfl⟩
  rw [hk.1, hk.2]
  congr 1
  exact List.flatMap_congr fun v _ ↦ pcalls_refereeRun _ _ v

/-! ## The verifier's calls keep the capacity -/

/-- **A discipline on the calls**: every permutation query is admissible for `Adm` after the
answers of the earlier ones (`hist`, newest first). -/
def CallsOk (Adm : List KeccakState → KeccakState → Prop) {α : Type} :
    OracleComp KeccakCalls α → List KeccakState → Prop
  | .pure _, _ => True
  | .liftBind (.inr x) k, hist => Adm hist x ∧ ∀ y, CallsOk Adm (k y) (y :: hist)
  | .liftBind _ k, hist => ∀ u, CallsOk Adm (k u) hist

theorem callsOk_of_duplexVm {α : Type} :
    ∀ (oa : OracleComp KeccakCalls α) (hist : List KeccakState), DuplexVm oa hist →
      CallsOk AdmissibleVm oa hist
  | PFunctor.FreeM.pure _, _, _ => trivial
  | PFunctor.FreeM.liftBind (.inl _) k, hist, hd => fun u ↦ callsOk_of_duplexVm (k u) hist (hd u)
  | PFunctor.FreeM.liftBind (.inr _) k, hist, hd =>
    ⟨hd.1, fun y ↦ callsOk_of_duplexVm (k y) (y :: hist) (hd.2 y)⟩

theorem verifyCalls_liftBind_hash (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    {α : Type} (x : Bytes) (k : Digest → OracleComp KeccakCalls α) :
    verifyCalls H f (PFunctor.FreeM.liftBind (.inl x) k) =
      match H x with
      | some u => verifyCalls H f (k u)
      | none => [] := by
  simp only [verifyCalls, queriesUnder, answersImpl, List.filterMap_cons]
  cases H x <;> rfl

theorem verifyCalls_liftBind_perm (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    {α : Type} (s : KeccakState) (k : KeccakState → OracleComp KeccakCalls α) :
    verifyCalls H f (PFunctor.FreeM.liftBind (.inr s) k) = s :: verifyCalls H f (k (f s)) := by
  simp only [verifyCalls, queriesUnder, answersImpl, List.filterMap_cons]

/-- **A discipline on the calls holds of the calls under the answers.** In a computation that
follows the discipline for `Adm` from the answers `hist`, every permutation query it makes under
the answers is admissible after `hist` and the answers of the earlier queries. -/
theorem verifyCalls_callsOk (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    (Adm : List KeccakState → KeccakState → Prop) {α : Type} :
    ∀ (oa : OracleComp KeccakCalls α) (hist : List KeccakState), CallsOk Adm oa hist →
      ∀ (i : ℕ) (hi : i < (verifyCalls H f oa).length),
        Adm ((((verifyCalls H f oa).take i).map f).reverse ++ hist) (verifyCalls H f oa)[i]
  | PFunctor.FreeM.pure a, hist, _ => fun i hi ↦ by simp [verifyCalls, queriesUnder] at hi
  | PFunctor.FreeM.liftBind (.inl x) k, hist, hd => by
    rw [verifyCalls_liftBind_hash]
    split
    · rename_i u hu
      exact verifyCalls_callsOk H f Adm (k u) hist (hd u)
    · intro i hi; simp at hi
  | PFunctor.FreeM.liftBind (.inr s) k, hist, hd => by
    obtain ⟨hs, hk⟩ := hd
    rw [verifyCalls_liftBind_perm]
    intro i hi
    cases i with
    | zero => simpa using hs
    | succ i =>
      have := verifyCalls_callsOk H f Adm (k (f s)) (f s :: hist) (hk (f s)) i (by simpa using hi)
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using this

/-- **The duplex discipline on the calls.** In a computation that follows the duplex discipline
from the answers `hist`, every permutation query it makes under the answers keeps lanes `16 … 24`
of the zero state, of an answer of `hist`, or of the answer of an earlier query. -/
theorem verifyCalls_admissible (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    {α : Type} (oa : OracleComp KeccakCalls α) (hist : List KeccakState) (hd : DuplexVm oa hist)
    (i : ℕ) (hi : i < (verifyCalls H f oa).length) :
    AdmissibleVm ((((verifyCalls H f oa).take i).map f).reverse ++ hist)
      (verifyCalls H f oa)[i] :=
  verifyCalls_callsOk H f AdmissibleVm oa hist (callsOk_of_duplexVm oa hist hd) i hi

theorem cap8_of_admissible {hist : List KeccakState} {x : KeccakState} (h : AdmissibleVm hist x) :
    cap8 x = zero8 ∨ ∃ y ∈ hist, cap8 x = cap8 y := by
  have key : ∀ y : KeccakState, (∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) → cap8 x = cap8 y := by
    intro y hy
    simp only [cap8]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_drop, Vector.getElem_toList]
    have hn : 17 + n < 25 := by simp at h1; omega
    exact hy ⟨17 + n, hn⟩ (by simp only; omega)
  rcases h with h0 | ⟨y, hy, hxy⟩
  · left
    have : cap8 x = cap8 (Vector.replicate 25 0) := key _ fun i hi ↦ by simp [h0 i hi]
    rw [this]; rfl
  · exact Or.inr ⟨y, hy, key y hxy⟩

theorem duplexVm_verifierComp (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) :
    DuplexVm (verifierComp (seedOf prog input) (programOf prog input) π) [] := by
  rw [verifierComp_leanVm]
  exact duplexVm_verifier prog input π

/-- **The calls continue the capacity**: under the duplex discipline from no answer, each call has
zero capacity or the capacity of the answer of an earlier one. -/
theorem verifyCalls_cap8 (H : Bytes → Option Digest) (f : KeccakState → KeccakState) {α : Type}
    {oa : OracleComp KeccakCalls α} (hd : DuplexVm oa []) (i : ℕ)
    (hi : i < (verifyCalls H f oa).length) :
    cap8 (verifyCalls H f oa)[i] = zero8 ∨ ∃ (j : ℕ) (hj : j < i),
      cap8 (verifyCalls H f oa)[i] = cap8 (f ((verifyCalls H f oa)[j]'(lt_trans hj hi))) := by
  rcases cap8_of_admissible (verifyCalls_admissible H f oa [] hd i hi) with h | ⟨y, hy, hc⟩
  · exact Or.inl h
  · right
    rw [List.append_nil, List.mem_reverse, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_take] at hj
    have hj' : j < i := by omega
    refine ⟨j, hj', ?_⟩
    simpa [List.getElem_take] using hc

end Recursion.Split

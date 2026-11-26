/-
  Recursion.Split.AnyTest

  A group test for each statement of one program, read as a group test of leanVM's program of
  every statement.
-/

module

public import Recursion.Split.Interface

/-!
# A test of every statement

leanVM's random-oracle theorem decodes the runs of every statement with one program, which reads
the statement (its root) and then runs that statement's verifier: `anyProgram` for leanVM's
verifier, `anyProgram₂` for the verifier with a second public digest. `Stmts` is that reading for
the public inputs of one program: the seeds of every statement, the program of every statement,
and the statement and verifier program of each public input, with the facts the split proof reads
of them (`leanVmStmts` for leanVM's verifier). A family of group tests over the public inputs is a
group test of the program of every statement (`anyTest`): doom at a history is the test's doom
past the root of a statement of the family, and false elsewhere (`anyTestD_iff`), as leanVM's
`anyCert` does with certificates. The batch, the locality and the sparsity are the statement's,
past its root.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

attribute [local irreducible] instFintypeDigest instFintypeKState

/-- **The statements of the public inputs of one program**, as leanVM's random-oracle theorem
reads them: the seedings and roots of every statement, the program every statement's run follows
from its root, and the statement and verifier program of each public input. Every root is a root
of the program; two roots on one history are one statement's; every seeding hashes the input `iv`
once and carries its answer in the first four lanes of its permutation input; the hash steps carry
no earlier answers; every verifier program costs at most `leanVmCost`. -/
structure Stmts where
  /-- The statements. -/
  X : Type
  /-- Their seedings and roots. -/
  seeds : Seeds X
  /-- The program of every statement. -/
  P : VerifierProgram Bool
  /-- The public inputs of the program. -/
  In : Type
  /-- The statement of a public input. -/
  stmt : In → X
  /-- The verifier program at a public input. -/
  program : In → VerifierProgram Bool
  /-- The input every seeding hashes. -/
  iv : Bytes
  after_root : ∀ i, P.after (seeds.root (stmt i)) = some (program i)
  rootOk : ∀ x, RootOk P (seeds.root x)
  grindBits_root : ∀ x h, grindBits (seeds.root x ++ h) = grindBits h
  root_eq : ∀ {x x' : X} {h : List Ev}, seeds.root x <+: h → seeds.root x' <+: h → x = x'
  stmt_inj : Function.Injective stmt
  offs_nil : seeds.offs = []
  seed_iv : ∀ i, (seeds.seed (stmt i)).hs = [fun _ ↦ iv]
  seed_lanes : ∀ x ds, laneDigest ((seeds.seed x).fin ds) = ds.getD 0 default
  cost : ∀ i, (program i).CostLE costHeight leanVmCost

namespace Stmts

variable (S : Stmts)

/-- The root of the statement of a public input. -/
abbrev rootOf (i : S.In) : List Ev := S.seeds.root (S.stmt i)

theorem after_rootOf_append (i : S.In) (h : List Ev) :
    S.P.after (S.rootOf i ++ h) = (S.program i).after h := by
  rw [after_append_eq, S.after_root, Option.bind_some]

theorem boundary_rootOf (i : S.In) : Boundary (S.rootOf i) := (S.rootOk _).2.1

theorem commits_rootOf (i : S.In) : commits (S.rootOf i) = [] := (S.rootOk _).2.2.2.1

theorem boundary_rootOf_append {i : S.In} {h : List Ev} :
    Boundary (S.rootOf i ++ h) ↔ Boundary h := by
  rcases List.eq_nil_or_concat h with rfl | ⟨h', e, rfl⟩
  · simp only [List.append_nil]
    exact ⟨fun _ ↦ trivial, fun _ ↦ S.boundary_rootOf i⟩
  · rw [List.concat_eq_append, ← List.append_assoc]
    cases e with
    | read x => exact ⟨fun _ ↦ boundary_append_read _ _, fun _ ↦ boundary_append_read _ _⟩
    | grind b => exact ⟨fun _ ↦ boundary_append_grind _ _, fun _ ↦ boundary_append_grind _ _⟩
    | commit ht w W =>
      exact ⟨fun _ ↦ boundary_append_commit _ _ _ _, fun _ ↦ boundary_append_commit _ _ _ _⟩
    | sample c =>
      exact ⟨fun h ↦ absurd h (not_boundary_append_sample _ _),
        fun h ↦ absurd h (not_boundary_append_sample _ _)⟩
    | query rows =>
      exact ⟨fun h ↦ absurd h (not_boundary_append_query _ _),
        fun h ↦ absurd h (not_boundary_append_query _ _)⟩

theorem take_rootOf_append {i : S.In} {h : List Ev} {n : ℕ} (hn : (S.rootOf i).length ≤ n) :
    (S.rootOf i ++ h).take n = S.rootOf i ++ h.take (n - (S.rootOf i).length) := by
  rw [List.take_append, List.take_of_length_le hn]

theorem noBnd_rootOf_append {i : S.In} {h h' : List Ev} :
    NoBnd (S.rootOf i ++ h) (S.rootOf i ++ h') ↔ NoBnd h h' := by
  constructor
  · intro hnb n h1 h2 hb
    apply hnb (n + (S.rootOf i).length) (by simp; omega) (by simp; omega)
    rw [S.take_rootOf_append (by omega), Nat.add_sub_cancel, S.boundary_rootOf_append]
    exact hb
  · intro hnb n h1 h2 hb
    simp only [List.length_append] at h1 h2
    rw [S.take_rootOf_append (by omega), S.boundary_rootOf_append] at hb
    exact hnb (n - (S.rootOf i).length) (by omega) (by omega) hb

theorem rootOf_inj {i i' : S.In} {h : List Ev} (h1 : S.rootOf i <+: h) (h2 : S.rootOf i' <+: h) :
    i = i' :=
  S.stmt_inj (S.root_eq h1 h2)

theorem reachable_of_rootOf {i : S.In} {h : List Ev} (hr : S.P.Reachable (S.rootOf i ++ h)) :
    (S.program i).Reachable h :=
  reachable_drop (S.after_root i) (S.commits_rootOf i) hr h rfl

end Stmts

variable (S : Stmts) {w : ℕ} {δ : ℝ≥0∞}

/-- Doom of every statement of the family: past a statement's root, the statement's test. -/
def anyTestD (G : (i : S.In) → GroupTest (S.program i) w δ) (T : PermutationPair)
    (h : List Ev) : Prop :=
  ∃ i h', h = S.rootOf i ++ h' ∧ (G i).D T h'

theorem anyTestD_iff (G : (i : S.In) → GroupTest (S.program i) w δ) (T : PermutationPair) (i : S.In)
    (h : List Ev) : anyTestD S G T (S.rootOf i ++ h) ↔ (G i).D T h := by
  constructor
  · rintro ⟨i', h', he, hD⟩
    have : i' = i :=
      S.rootOf_inj (List.prefix_append (S.rootOf i') h') (he ▸ List.prefix_append _ _)
    subst this
    rwa [List.append_cancel_left he]
  · intro hD; exact ⟨i, h, rfl, hD⟩

open Classical in
/-- The batch of the group from a history: its statement's, past its root. -/
noncomputable def anyTestKeys (G : (i : S.In) → GroupTest (S.program i) w δ) (h : List Ev) :
    Finset HalfQuery :=
  if hx : ∃ i, S.rootOf i <+: h then
    (G hx.choose).keys (h.drop (S.rootOf hx.choose).length)
  else ∅

theorem anyTestKeys_eq (G : (i : S.In) → GroupTest (S.program i) w δ) (i : S.In) (h : List Ev) :
    anyTestKeys S G (S.rootOf i ++ h) = (G i).keys h := by
  classical
  have hx : ∃ i', S.rootOf i' <+: S.rootOf i ++ h := ⟨i, List.prefix_append _ _⟩
  rw [anyTestKeys, dite_eq_left_of_eq_true (eq_true hx)]
  have : hx.choose = i := S.rootOf_inj hx.choose_spec (List.prefix_append _ _)
  rw [this, List.drop_left]

/-- **A test of every statement**: the family's tests past the statements' roots. -/
noncomputable def anyTest (G : (i : S.In) → GroupTest (S.program i) w δ) : GroupTest S.P w δ where
  D := anyTestD S G
  keys := anyTestKeys S G
  card_keys := by
    intro h hr hb
    by_cases hx : ∃ i, S.rootOf i <+: h
    · obtain ⟨i, t, rfl⟩ := hx
      rw [anyTestKeys_eq]
      exact (G i).card_keys t (S.reachable_of_rootOf hr) (S.boundary_rootOf_append.mp hb)
    · classical
      rw [anyTestKeys, dite_eq_right_of_eq_false (eq_false hx)]
      simp
  reads := by
    intro h hr hb T T' hT h' hh' hnb
    by_cases hx : ∃ i, S.rootOf i <+: h
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨t, rfl⟩ := hi
      obtain ⟨t', rfl⟩ := hh'
      rw [List.append_assoc, anyTestD_iff, anyTestD_iff]
      refine (G i).reads t (S.reachable_of_rootOf hr) (S.boundary_rootOf_append.mp hb)
        T T' (fun q hq ↦ hT q (by rw [anyTestKeys_eq]; exact hq)) (t ++ t')
        (List.prefix_append _ _) ?_
      rw [List.append_assoc] at hnb
      exact S.noBnd_rootOf_append.mp hnb
    · have hno : ∀ T₀ : PermutationPair, ¬ anyTestD S G T₀ h' := by
        rintro T₀ ⟨i, t, rfl, -⟩
        by_cases hl : (S.rootOf i).length ≤ h.length
        · exact hx ⟨i, List.prefix_of_prefix_length_le (List.prefix_append _ _) hh' hl⟩
        · apply hnb (S.rootOf i).length (by omega) (by simp)
          rw [List.take_left]
          exact S.boundary_rootOf i
      exact ⟨fun h1 ↦ absurd h1 (hno T), fun h1 ↦ absurd h1 (hno T')⟩
  sparse := by
    intro T h p hr hb ha hD
    obtain ⟨i, t, rfl, hDt⟩ := hD
    rw [esc_drop (h₀ := S.rootOf i) (S.commits_rootOf i) (anyTestD_iff S G T i),
      S.grindBits_root]
    exact (G i).sparse T (S.reachable_of_rootOf hr) (S.boundary_rootOf_append.mp hb)
      (by rw [← S.after_rootOf_append]; exact ha) hDt

/-- **The doom of every statement holds only past the roots of statements of the family**, whose
seedings hash `S.iv` and carry its answer in their first four lanes. -/
theorem anyTestD_root (G : (i : S.In) → GroupTest (S.program i) w δ) (T : PermutationPair) :
    ∀ x h', anyTestD S G T h' → S.seeds.root x <+: h' →
      (S.seeds.seed x).hs = [fun _ ↦ S.iv] ∧
        ∀ ds, laneDigest ((S.seeds.seed x).fin ds) = ds.getD 0 default := by
  rintro x h' ⟨i, h'', rfl, -⟩ hx
  obtain rfl := S.root_eq hx (List.prefix_append (S.rootOf i) h'')
  exact ⟨S.seed_iv i, S.seed_lanes _⟩

/-! ## leanVM's statements -/

/-- **The statements of the public inputs of `prog`** for leanVM's verifier with one public
input. -/
noncomputable abbrev leanVmStmts (prog : LeanIsaProgram) : Stmts where
  X := Statement
  seeds := leanVmSeeds
  P := anyProgram
  In := PublicInput
  stmt input := (prog, input)
  program := programOf prog
  iv := ivInput prog
  after_root input := after_stmtHistory (prog, input)
  rootOk := rootOk_stmtHistory
  grindBits_root := grindBits_stmt
  root_eq := stmt_eq_of_prefix
  stmt_inj _ _ h := (Prod.mk.inj h).2
  offs_nil := rfl
  seed_iv _ := rfl
  seed_lanes _ _ := laneDigest_seedInput _ _
  cost _ := costLE_leanVmProgram _ _

end
end Recursion.Split

/-
  Recursion.Rom.Listed

  The run with the hash answering only the adversary's queries is the run with every answer of
  the final log, when no answer failed and no answer after the adversary's is a root the proof
  carries.
-/

module

public import RecursionStatement.Events
public import Recursion.ListExtraction
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.Verifier.Cost

/-!
# The listed run is the run of the log

The events of the core read the run with the hash answering only what the list explains
(`listedTable`). In the random-oracle model the list is the adversary's log, the first `k` entries
of the final log `ℓ`, whose later entries are the verifier's. leanVM's word stability
(`extract_take_eq`: without failure, the word a root commits to under the first `k` entries is the
word under the whole log, if no entry past the `k`-th answers the root) gives, for every root the
run reads:

* `xrun_consumes`: a run of cost `n` (`Costs`) reads at most `n` scalars of its stream, and every
  root it reads is the digest of two consecutive scalars it read (`pairDigests`); so the roots
  of an accepted run are among the digests of consecutive pairs of the first `leanVmCost` scalars
  of the proof (`proofRoots`);
* `xrun_transfer`, `runWithHash_transfer`: a run whose roots' accepted openings are accepted, and
  whose roots' words are the same, under a second hash table is the same run under it;
* `listed_eq`: hence, without failure and with no entry past the `k`-th answering a root of the
  proof, the listed run accepts and its history is the history under the whole log.
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The roots a run reads -/

/-- The digests of the consecutive pairs of a list of scalars. -/
def pairDigests : List E → List Digest
  | x0 :: x1 :: xs =>
    (match digestFromHalves (x0, x1) with | some d => [d] | none => []) ++ pairDigests (x1 :: xs)
  | _ => []

theorem pairDigests_cons_sub (a : E) : ∀ t : List E, ∀ d ∈ pairDigests t, d ∈ pairDigests (a :: t)
  | [], d, hd => by simp [pairDigests] at hd
  | [_], d, hd => by simp [pairDigests] at hd
  | x0 :: x1 :: xs, d, hd => by
    simp only [pairDigests] at hd ⊢
    exact List.mem_append_right _ hd

theorem pairDigests_prefix : ∀ {t u : List E}, t <+: u → ∀ d ∈ pairDigests t, d ∈ pairDigests u
  | [], _, _, d, hd => by simp [pairDigests] at hd
  | [_], _, _, d, hd => by simp [pairDigests] at hd
  | x0 :: x1 :: xs, u, hp, d, hd => by
    obtain ⟨r, rfl⟩ := hp
    simp only [pairDigests, List.cons_append] at hd ⊢
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (pairDigests_prefix ⟨r, rfl⟩ d h)

theorem length_pairDigests_le : ∀ t : List E, (pairDigests t).length ≤ t.length
  | [] => by simp [pairDigests]
  | [_] => by simp [pairDigests]
  | x0 :: x1 :: xs => by
    have := length_pairDigests_le (x1 :: xs)
    simp only [pairDigests, List.length_append, List.length_cons] at this ⊢
    split <;> simp <;> omega

/-- **The roots a proof can carry**: the digests of the consecutive pairs of the first `leanVmCost`
scalars of its stream. -/
def proofRoots (π : Proof) : List Digest := pairDigests (π.stream.take leanVmCost)

theorem length_proofRoots_le (π : Proof) : (proofRoots π).length ≤ leanVmCost :=
  (length_pairDigests_le _).trans (List.length_take_le _ _)

section Consumes

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-- **A run reads at most its cost of the stream**, and every root it adds is the digest of two
consecutive scalars it read. -/
theorem xrun_consumes {α : Type} {height : ℕ} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {n : ℕ} {Q : α → Prop}
      {a : α} {s' : VerifierProgramState} {hist : List Ev},
      VerifierProgram.Costs height p n Q → xrun H F p s h = some (a, s', hist) →
        ∃ t, s.stream = t ++ s'.stream ∧ t.length ≤ n ∧
          ∀ r ∈ s'.roots, r ∈ s.roots ∨ r.1 ∈ pairDigests t
  | .ret a, s, h, n, Q, _, _, _, _, hx => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨-, rfl, -⟩ := hx
    exact ⟨[], rfl, by simp, fun r hr ↦ Or.inl hr⟩
  | .fail, s, h, n, Q, _, _, _, _, hx => by simp [xrun] at hx
  | .read k, s, h, n, Q, _, _, _, hc, hx => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · rename_i x xs hs
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, hx⟩ := hx
      obtain ⟨t, ht, hl, hr⟩ := xrun_consumes (k x) _ _ (hc.2 x) hx
      have := hc.1
      refine ⟨x :: t, by rw [hs]; simp only at ht; rw [ht]; rfl, by simp; omega, fun r hr' ↦ ?_⟩
      rcases hr r hr' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (pairDigests_cons_sub x t _ h1)
  | .sample k, s, h, n, Q, _, _, _, hc, hx => by
    simp only [xrun, Option.bind_eq_some_iff] at hx
    obtain ⟨r, -, hx⟩ := hx
    obtain ⟨t, ht, hl, hr⟩ := xrun_consumes (k r.1) _ _ (hc.2 r.1) hx
    exact ⟨t, ht, by omega, hr⟩
  | .grind bits k, s, h, n, Q, _, _, _, hc, hx => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · rename_i m xs hs
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, r, -, hx⟩ := hx
      split at hx
      · obtain ⟨t, ht, hl, hr⟩ := xrun_consumes k _ _ hc.2 hx
        have := hc.1
        refine ⟨m :: t, by rw [hs]; simp only at ht; rw [ht]; rfl, by simp; omega,
          fun r hr' ↦ ?_⟩
        rcases hr r hr' with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (pairDigests_cons_sub m t _ h1)
      · simp at hx
  | .commit height' width k, s, h, n, Q, _, _, _, hc, hx => by
    simp only [xrun] at hx
    split at hx
    · rename_i x0 x1 xs hs
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp0, -, sp1, -, hx⟩ := hx
      split at hx
      · rename_i root hroot
        obtain ⟨t, ht, hl, hr⟩ := xrun_consumes k _ _ hc.2.2 hx
        have := hc.2.1
        refine ⟨x0 :: x1 :: t, by rw [hs]; simp only at ht; rw [ht]; rfl, by simp; omega,
          fun r hr' ↦ ?_⟩
        rcases hr r hr' with h1 | h1
        · simp only [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | rfl
          · exact Or.inl h1
          · right
            simp [pairDigests, hroot]
        · exact Or.inr (pairDigests_cons_sub x0 _ _ (pairDigests_cons_sub x1 t _ h1))
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, n, Q, _, _, _, hc, hx => by
    simp only [xrun] at hx
    split at hx
    · split at hx
      · rename_i rows _
        obtain ⟨t, ht, hl, hr⟩ := xrun_consumes (k rows) _ _ (hc.2 rows) hx
        exact ⟨t, ht, by omega, hr⟩
      · simp at hx
    · simp at hx

/-- A run keeps the roots it starts with. -/
theorem xrun_roots_sub {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α}
      {s' : VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) → ∀ r ∈ s.roots, r ∈ s'.roots
  | .ret a, s, h, _, _, _, hx => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨-, rfl, -⟩ := hx
    exact fun r hr ↦ hr
  | .fail, s, h, _, _, _, hx => by simp [xrun] at hx
  | .read k, s, h, _, _, _, hx => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, hx⟩ := hx
      have hs := xrun_roots_sub _ _ _ hx
      exact hs
  | .sample k, s, h, _, _, _, hx => by
    simp only [xrun, Option.bind_eq_some_iff] at hx
    obtain ⟨r, -, hx⟩ := hx
    have hs := xrun_roots_sub _ _ _ hx
    exact hs
  | .grind bits k, s, h, _, _, _, hx => by
    simp only [xrun] at hx
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp, -, r, -, hx⟩ := hx
      split at hx
      · have hs := xrun_roots_sub _ _ _ hx
        exact hs
      · simp at hx
  | .commit height width k, s, h, _, _, _, hx => by
    simp only [xrun] at hx
    split at hx
    · simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨sp0, -, sp1, -, hx⟩ := hx
      split at hx
      · have hs := xrun_roots_sub _ _ _ hx
        exact fun r hr ↦ hs r (List.mem_append_left _ hr)
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, _, _, _, hx => by
    simp only [xrun] at hx
    split at hx
    · split at hx
      · have hs := xrun_roots_sub _ _ _ hx
        exact hs
      · simp at hx
    · simp at hx

end Consumes

/-! ## Moving a run to another hash table -/

/-- **A root moves from `H₁` to `H₂`**: its accepted openings stay accepted and its word is the
same. -/
def Moves (H₁ H₂ : Bytes → Option Digest) (r : Digest × ℕ × ℕ) : Prop :=
  (∀ q o, openOneWithHash (m := Option) H₁ r.1 r.2.1 r.2.2 q o = some true →
      openOneWithHash (m := Option) H₂ r.1 r.2.1 r.2.2 q o = some true) ∧
    extract H₂ r.1 r.2.1 r.2.2 = extract H₁ r.1 r.2.1 r.2.2

theorem openAll_moves {H₁ H₂ : Bytes → Option Digest} {root : Digest} {ht w : ℕ}
    (hm : ∀ q o, openOneWithHash (m := Option) H₁ root ht w q o = some true →
      openOneWithHash (m := Option) H₂ root ht w q o = some true) :
    ∀ (ps : List ℕ) (os : List Opening) {r : List (List K) × List Opening},
      openAllWithHash (m := Option) H₁ root ht w ps os = some (some r) →
        openAllWithHash (m := Option) H₂ root ht w ps os = some (some r)
  | [], os, r, h => h
  | _ :: _, [], r, h => by simp [openAllWithHash, pure] at h
  | q :: qs, o :: os, r, h => by
    simp only [openAllWithHash, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, h⟩ := h
    cases b
    · simp [pure] at h
    · simp only [↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨r', hr', h⟩ := h
      refine ⟨true, hm q o hb, ?_⟩
      simp only [↓reduceIte, Option.bind_eq_some_iff]
      rcases r' with _ | r''
      · simp [pure] at h
      · exact ⟨some r'', openAll_moves hm qs os hr', h⟩

theorem openPhase_moves {H₁ H₂ : Bytes → Option Digest} {root : Digest} {ht w : ℕ}
    (hm : ∀ q o, openOneWithHash (m := Option) H₁ root ht w q o = some true →
      openOneWithHash (m := Option) H₂ root ht w q o = some true)
    (ps : List ℕ) (phase : List Opening) {rows : List (List K)}
    (h : openPhaseWithHash (m := Option) H₁ root ht w ps phase = some (some rows)) :
    openPhaseWithHash (m := Option) H₂ root ht w ps phase = some (some rows) := by
  unfold openPhaseWithHash at h ⊢
  split at h
  · rename_i hc
    split
    · simp only [bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o, ho, h⟩ := h
      rcases o with _ | r
      · simp [pure] at h
      · exact ⟨some r, openAll_moves hm ps phase ho, h⟩
    · exact absurd hc ‹_›
  · simp [pure] at h

section Transfer

variable {H₁ H₂ : Bytes → Option Digest} (F : KeccakState → Option KeccakState)

/-- **A run moves to a table under which its roots move.** -/
theorem xrun_transfer {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α}
      {s' : VerifierProgramState} {hist : List Ev},
      xrun H₁ F p s h = some (a, s', hist) → (∀ r ∈ s'.roots, Moves H₁ H₂ r) →
        xrun H₂ F p s h = some (a, s', hist)
  | .ret a, s, h, _, _, _, hx, _ => hx
  | .fail, s, h, _, _, _, hx, _ => by simp [xrun] at hx
  | .read k, s, h, _, _, _, hx, hm => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, hx⟩ := hx
      exact ⟨sp, hsp, xrun_transfer _ _ _ hx hm⟩
  | .sample k, s, h, _, _, _, hx, hm => by
    simp only [xrun, Option.bind_eq_some_iff] at hx ⊢
    obtain ⟨r, hr, hx⟩ := hx
    exact ⟨r, hr, xrun_transfer _ _ _ hx hm⟩
  | .grind bits k, s, h, _, _, _, hx, hm => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, r, hr, hx⟩ := hx
      refine ⟨sp, hsp, r, hr, ?_⟩
      split at hx
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact xrun_transfer _ _ _ hx hm
      · simp at hx
  | .commit height width k, s, h, _, _, _, hx, hm => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
      refine ⟨sp0, h0, sp1, h1, ?_⟩
      split at hx
      · rename_i root hroot
        have hmem := xrun_roots_sub H₁ F _ _ _ hx (root, height, width) (by simp)
        rw [(hm _ hmem).2]
        exact xrun_transfer _ _ _ hx hm
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, _, _, _, hx, hm => by
    simp only [xrun] at hx ⊢
    split at hx
    · next root ht w phase rest hroot hop =>
      split at hx
      · next rows ho =>
        have hmem := xrun_roots_sub H₁ F _ _ _ hx (root, ht, w)
          (by simpa using List.mem_of_getElem? hroot)
        rw [openPhase_moves (hm _ hmem).1 ps phase ho]
        exact xrun_transfer _ _ _ hx hm
      · simp at hx
    · simp at hx

/-- **The compiled run moves to a table under which its roots move.** -/
theorem runWithHash_transfer {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) {a : α} {s' : VerifierProgramState},
      runWithHash (m := Option) H₁ F p s = some (some (a, s')) →
      (∀ r ∈ s'.roots, Moves H₁ H₂ r) →
        runWithHash (m := Option) H₂ F p s = some (some (a, s'))
  | p, s, a, s', hr, hm => by
    obtain ⟨hist, hx⟩ := xrun_of_run H₁ F p s [] hr
    have hx₂ := xrun_transfer F p s [] hx hm
    exact run_of_xrun H₂ F p s [] hx₂
where
  /-- A run with its history is a compiled run. -/
  run_of_xrun (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState) {β : Type} :
      ∀ (p : VerifierProgram β) (s : VerifierProgramState) (h : List Ev) {b : β}
        {s' : VerifierProgramState} {hist : List Ev},
        xrun H F p s h = some (b, s', hist) → runWithHash (m := Option) H F p s = some (some (b, s'))
    | .ret b, s, h, _, _, _, hx => by
      simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, -⟩ := hx
      rfl
    | .fail, s, h, _, _, _, hx => by simp [xrun] at hx
    | .read k, s, h, _, _, _, hx => by
      simp only [xrun] at hx
      simp only [runWithHash]
      split at hx
      · simp at hx
      · rename_i x xs hs
        rw [hs]
        simp only [Option.bind_eq_some_iff] at hx
        obtain ⟨sp, hsp, hx⟩ := hx
        simp only [bind, hsp, Option.bind_some]
        exact run_of_xrun H F _ _ _ hx
    | .sample k, s, h, _, _, _, hx => by
      simp only [xrun, Option.bind_eq_some_iff] at hx
      obtain ⟨r, hr, hx⟩ := hx
      simp only [runWithHash, bind, hr, Option.bind_some]
      exact run_of_xrun H F _ _ _ hx
    | .grind bits k, s, h, _, _, _, hx => by
      simp only [xrun] at hx
      simp only [runWithHash]
      split at hx
      · simp at hx
      · rename_i n xs hs
        rw [hs]
        simp only [Option.bind_eq_some_iff] at hx
        obtain ⟨sp, hsp, r, hr, hx⟩ := hx
        simp only [bind, hsp, hr, Option.bind_some]
        split at hx
        · rename_i hp
          simp only [hp, ↓reduceIte]
          exact run_of_xrun H F _ _ _ hx
        · simp at hx
    | .commit height width k, s, h, _, _, _, hx => by
      simp only [xrun] at hx
      simp only [runWithHash]
      split at hx
      · rename_i x0 x1 xs hs
        rw [hs]
        simp only [Option.bind_eq_some_iff] at hx
        obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
        simp only [bind, h0, h1, Option.bind_some]
        split at hx
        · rename_i root hroot
          simp only [hroot]
          exact run_of_xrun H F _ _ _ hx
        · simp at hx
      · simp at hx
    | .query i ps k, s, h, _, _, _, hx => by
      simp only [xrun] at hx
      simp only [runWithHash]
      split at hx
      · next root ht w phase rest hroot hop =>
        rw [hroot, hop]
        split at hx
        · next rows ho =>
          simp only [bind, ho, Option.bind_some]
          exact run_of_xrun H F _ _ _ hx
        · simp at hx
      · simp at hx

end Transfer

/-! ## The listed run -/

/-- The run's roots are among the proof's roots: an accepted run of cost `leanVmCost` reads at
most `leanVmCost` scalars. -/
theorem roots_mem_proofRoots {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}
    {bytecode : List K} {publicInput : Digest} {π : Proof} {seed : KeccakState} {b : Bool}
    {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (leanVmVerifierProgram bytecode publicInput) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩
      [] = some (b, s', hist)) :
    ∀ r ∈ s'.roots, r.1 ∈ proofRoots π := by
  obtain ⟨t, ht, hl, hr⟩ := xrun_consumes H F _ _ _ (costLE_leanVmProgram bytecode publicInput) hx
  intro r hr'
  rcases hr r hr' with h1 | h1
  · simp at h1
  · refine pairDigests_prefix ?_ _ h1
    have hpre : t <+: π.stream := ⟨_, ht.symm⟩
    exact List.prefix_take_iff.mpr ⟨hpre, hl⟩

/-! ## The listed run is the run of the log -/

/-- **No answer past the adversary's is a root of the proof**: no hash entry of `ℓ` past the
`k`-th answers a root the proof can carry. -/
def RootsBefore (π : Proof) (ℓ : Log) (k : ℕ) : Prop :=
  ∀ r ∈ proofRoots π, ∀ y, .inl (y, r) ∉ ℓ.drop k

theorem hEntriesBefore_of {ℓ : Log} {k : ℕ} {r : Digest} (hr : ∀ y, .inl (y, r) ∉ ℓ.drop k) :
    HEntriesBefore ℓ r k := by
  intro i hi x hei
  by_contra hik
  refine hr x ?_
  rw [List.mem_iff_getElem]
  exact ⟨i - k, by simp; omega, by
    simp only [List.getElem_drop, Nat.add_sub_cancel' (by omega : k ≤ i)]; exact hei⟩

/-- The answers of the first `k` entries are answers the list of their inputs explains. -/
theorem take_le_listed (prog : LeanIsaProgram) (ℓ : Log) (k : ℕ) :
    ∀ y v, lookH (ℓ.take k) y = some v →
      listedTable prog (lookH ℓ) (hIns (ℓ.take k)) y = some v := by
  intro y v h
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff _ y v).mp h
  exact listedAnswers_eq_some.mpr ⟨List.mem_cons_of_mem _ (mem_hIns_of_getElem hi hei),
    lookH_of_prefix (List.take_prefix k ℓ) h⟩

/-- **A root answered only before the `k`-th entry moves to the listed table**, without failure. -/
theorem moves_listed {Y : Type} {σ : Seeds Y} (prog : LeanIsaProgram) {ℓ : Log} (hf : ¬ Fail σ ℓ)
    {k : ℕ} {r : Digest × ℕ × ℕ} (hr : HEntriesBefore ℓ r.1 k) :
    Moves (lookH ℓ) (listedTable prog (lookH ℓ) (hIns (ℓ.take k))) r := by
  have h1 : ∀ q o, openOneWithHash (m := Option) (lookH ℓ) r.1 r.2.1 r.2.2 q o = some true →
      openOneWithHash (m := Option) (listedTable prog (lookH ℓ) (hIns (ℓ.take k))) r.1 r.2.1
        r.2.2 q o = some true :=
    fun q o h ↦ openOne_mono (take_le_listed prog ℓ k) (openOne_take hf hr h)
  refine ⟨h1, ?_⟩
  funext p
  show pickLeaf _ r.2.2 = pickLeaf _ r.2.2
  have heq : (fun o ↦ openOneWithHash (m := Option) (listedTable prog (lookH ℓ) (hIns (ℓ.take k)))
      r.1 r.2.1 r.2.2 p o = some true) =
      (fun o ↦ openOneWithHash (m := Option) (lookH ℓ) r.1 r.2.1 r.2.2 p o = some true) :=
    funext fun o ↦ propext ⟨openOne_mono listedAnswers_le, h1 p o⟩
  rw [heq]

/-- The seeding reads only the IV input, which the list explains. -/
theorem seedRun_listed (prog : LeanIsaProgram) (input : PublicInput) (H : Bytes → Option Digest)
    (F : KeccakState → Option KeccakState) (L : List Bytes) :
    (Recursion.seedOf prog input).run (listedTable prog H L) F = (Recursion.seedOf prog input).run H F := by
  simp [Seed.run, Seed.hsRun, Recursion.seedOf, leanVmSeed, listedTable, listedAnswers, ivInput]

/-- **The listed run is the run of the log**: without failure, if no entry past the `k`-th answers
a root of the proof, a proof accepted with the log's answers is accepted with the answers the
adversary's list explains, with the same history. -/
theorem listed_eq {Y : Type} {σ : Seeds Y} {x : Statement} {π : Proof} {ℓ : Log} {k : ℕ}
    (hf : ¬ Fail σ ℓ) (hb : RootsBefore π ℓ k)
    (hacc : Rom.verify (lookH ℓ) (lookF ℓ) (Recursion.seedOf x.1 x.2) (Recursion.programOf x.1 x.2) π =
      some true) :
    Rom.verify (listedTable x.1 (lookH ℓ) (hIns (ℓ.take k))) (lookF ℓ) (Recursion.seedOf x.1 x.2)
        (Recursion.programOf x.1 x.2) π = some true ∧
      listedHistory x.1 x.2 (lookH ℓ) (lookF ℓ) (hIns (ℓ.take k)) π =
        extractedHistory (lookH ℓ) (lookF ℓ) (Recursion.seedOf x.1 x.2) (Recursion.programOf x.1 x.2) π := by
  set Hl := listedTable x.1 (lookH ℓ) (hIns (ℓ.take k))
  have hmoves : ∀ {b : Bool} {s' : VerifierProgramState} {hist : List Ev} {seed : KeccakState},
      xrun (lookH ℓ) (lookF ℓ) (Recursion.programOf x.1 x.2)
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] = some (b, s', hist) →
      ∀ r ∈ s'.roots, Moves (lookH ℓ) Hl r := fun hx r hr ↦
    moves_listed x.1 hf (hEntriesBefore_of (hb r.1 (roots_mem_proofRoots hx r hr)))
  have hseed : (Recursion.seedOf x.1 x.2).run Hl (lookF ℓ) =
      (Recursion.seedOf x.1 x.2).run (lookH ℓ) (lookF ℓ) := seedRun_listed _ _ _ _ _
  refine ⟨?_, ?_⟩
  · simp only [Rom.verify, bind, Option.bind_eq_some_iff] at hacc ⊢
    obtain ⟨seed, hs, hacc⟩ := hacc
    refine ⟨seed, hseed.trans hs, ?_⟩
    simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at hacc ⊢
    obtain ⟨o, ho, hacc⟩ := hacc
    rcases o with _ | ⟨b, s'⟩
    · simp [pure] at hacc
    · obtain ⟨hist, hx⟩ := xrun_of_run (lookH ℓ) (lookF ℓ) _ _ [] ho
      exact ⟨some (b, s'), runWithHash_transfer (lookF ℓ) _ _ ho (hmoves hx), hacc⟩
  · obtain ⟨seed, s, hs, hx⟩ := xrun_of_verify hacc
    have hx' : xrun (listedTable x.1 (lookH ℓ) (hIns (ℓ.take k))) (lookF ℓ)
        (Recursion.programOf x.1 x.2) ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] = some (true, s,
          extractedHistory (lookH ℓ) (lookF ℓ) (Recursion.seedOf x.1 x.2)
            (Recursion.programOf x.1 x.2) π) :=
      xrun_transfer (lookF ℓ) _ _ _ hx (hmoves hx)
    have hseed' : (Recursion.seedOf x.1 x.2).run (listedTable x.1 (lookH ℓ) (hIns (ℓ.take k)))
        (lookF ℓ) = some seed := hseed.trans hs
    have hx2 := hx
    unfold extractedHistory at hx2
    unfold listedHistory extractedHistory extractedFrom
    rw [hseed', hs]
    simp only [hx', hx2]
    rfl

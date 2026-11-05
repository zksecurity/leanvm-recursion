/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace LeanVmSecurity.Arithmetization

/-- A directed walk records edge occurrences and checks consecutive endpoints. -/
def EdgeWalk {ι α : Type*} (source target : ι → α) : α → α → List ι → Prop
  | a, b, [] => a = b
  | a, b, e :: es => source e = a ∧ EdgeWalk source target (target e) b es

/-- A suffix of a walk starts at the source of its first edge. -/
theorem EdgeWalk.suffix {ι α : Type*} {source target : ι → α} {a b : α}
    {pre post : List ι} {e : ι}
    (h : EdgeWalk source target a b (pre ++ e :: post)) :
    EdgeWalk source target (source e) b (e :: post) := by
  induction pre generalizing a with
  | nil => exact ⟨rfl, h.2⟩
  | cons x xs ih => exact ih h.2

/-- Natural-multiplicity balance supplies a simple boundary path using only available edge occurrences. -/
theorem balanced_exists_simple_path {ι α : Type*} (source target : ι → α)
    (edges : List ι) (distinct : edges.Nodup) (a b : α)
    (balance : (a :: edges.map target).Perm (b :: edges.map source)) :
    ∃ path : List ι, EdgeWalk source target a b path ∧ path.Nodup ∧
      (path.map source ++ [b]).Nodup ∧ ∀ e ∈ path, e ∈ edges := by
  classical
  by_cases hab : a = b
  · exact ⟨[], hab, by simp, by simp, by simp⟩
  have ha : a ∈ b :: edges.map source := balance.mem_iff.mp (by simp)
  obtain ⟨e, he, hsource⟩ : ∃ e ∈ edges, source e = a := by
    simpa only [List.mem_cons, List.mem_map, hab, false_or] using ha
  have hp := List.perm_cons_erase he
  have hb : (target e :: (edges.erase e).map target).Perm
      (b :: (edges.erase e).map source) := by
    apply List.perm_iff_count.mpr
    intro x
    have h₁ := balance.count_eq x
    have h₂ := (hp.map target).count_eq x
    have h₃ := (hp.map source).count_eq x
    simp only [List.count_cons, List.map_cons, hsource] at h₁ h₂ h₃ ⊢
    omega
  obtain ⟨path, hw, hn, hs, hm⟩ :=
    balanced_exists_simple_path source target (edges.erase e) (distinct.erase e) (target e) b hb
  by_cases ha' : a ∈ path.map source
  · obtain ⟨f, hf, hfa⟩ := List.mem_map.mp ha'
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hf
    refine ⟨f :: post, ?_, ?_, ?_, ?_⟩
    · simpa only [hfa] using hw.suffix
    · exact (List.nodup_append.mp hn).2.1
    · simpa only [List.map_append, List.append_assoc] using
        (List.nodup_append.mp (show (pre.map source ++
          ((f :: post).map source ++ [b])).Nodup by simpa only [List.map_append,
          List.append_assoc] using hs)).2.1
    · intro x hx
      exact List.mem_of_mem_erase (hm x (List.mem_append_right pre hx))
  · refine ⟨e :: path, ⟨hsource, hw⟩, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun he' ↦ distinct.not_mem_erase (hm e he'), hn⟩
    · simpa only [List.map_cons, List.cons_append, List.nodup_cons,
        List.mem_append, List.mem_singleton, hsource, not_or] using
        And.intro (And.intro ha' hab) hs
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact List.mem_of_mem_erase (hm x hx)
termination_by edges.length
decreasing_by
  classical
  simpa only [List.length_erase_of_mem he] using Nat.sub_lt (List.length_pos_of_mem he) (by decide)

/-- The endpoints of any walk telescope as multisets, independently of repeated vertices. -/
theorem EdgeWalk.balance {ι α : Type*} {source target : ι → α} {a b : α}
    {path : List ι} (h : EdgeWalk source target a b path) :
    (a :: path.map target).Perm (b :: path.map source) := by
  induction path generalizing a with
  | nil => simpa only [EdgeWalk, List.map_nil] using congrArg (fun x ↦ [x]) h ▸ List.Perm.refl [b]
  | cons e es ih =>
    obtain ⟨rfl, ht⟩ := h
    exact (List.Perm.cons _ (ih ht)).trans (List.Perm.swap _ _ _)

open Classical in
/-- A simple walk leaves a balanced complement of unused edge occurrences. -/
theorem balanced_walk_decomposition {ι α : Type*} (source target : ι → α)
    (edges : List ι) (distinct : edges.Nodup) (a b : α)
    (balance : (a :: edges.map target).Perm (b :: edges.map source)) :
    ∃ path : List ι, EdgeWalk source target a b path ∧ path.Nodup ∧
      (path.map source ++ [b]).Nodup ∧ (∀ e ∈ path, e ∈ edges) ∧
      ((edges.filter (· ∉ path)).map target).Perm
        ((edges.filter (· ∉ path)).map source) := by
  classical
  obtain ⟨path, hw, hn, hs, hm⟩ := balanced_exists_simple_path source target edges distinct a b balance
  refine ⟨path, hw, hn, hs, hm, ?_⟩
  have hp : (edges.filter (· ∈ path)).Perm path := by
    apply (List.perm_ext_iff_of_nodup (distinct.filter _) hn).mpr
    intro e
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨hm e h, h⟩⟩
  have split : (path ++ edges.filter (· ∉ path)).Perm edges := by
    exact ((hp.symm).append_right _).trans (by simpa only [decide_not] using
      (List.filter_append_perm (fun e ↦ decide (e ∈ path)) edges))
  apply List.perm_iff_count.mpr
  intro x
  have h₁ := balance.count_eq x
  have h₂ := hw.balance.count_eq x
  have h₃ := (split.map source).count_eq x
  have h₄ := (split.map target).count_eq x
  simp only [List.map_append, List.count_append, List.count_cons] at h₁ h₂ h₃ h₄
  omega

/-- Indexed coordinates of a walk agree with the source list followed by the final vertex. -/
theorem EdgeWalk.coordinates {ι α : Type*} {source target : ι → α} {a b : α}
    {path : List ι} (h : EdgeWalk source target a b path) :
    (path.map source ++ [b]).head? = some a ∧
    (path.map source ++ [b]).getLast? = some b ∧
    ∀ j (hj : j < path.length),
      (path.map source ++ [b])[j]? = some (source path[j]) ∧
      (path.map source ++ [b])[j + 1]? = some (target path[j]) := by
  induction path generalizing a with
  | nil => simp_all [EdgeWalk]
  | cons e es ih =>
    obtain ⟨rfl, ht⟩ := h
    obtain ⟨hh, hl, hc⟩ := ih ht
    refine ⟨rfl, ?_, ?_⟩
    · cases es <;> simp_all
    · intro j hj
      cases j with
      | zero => exact ⟨rfl, by simpa only [List.map_cons, List.cons_append,
          List.getElem?_cons_succ, List.getElem_cons_zero, ← List.head?_eq_getElem?] using hh⟩
      | succ j => simpa only [List.map_cons, List.cons_append, List.getElem?_cons_succ,
          List.getElem_cons_succ] using hc j (by simpa using hj)

end LeanVmSecurity.Arithmetization

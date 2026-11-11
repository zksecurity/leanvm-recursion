/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.EventFacts
public import Init.Data.Array.Monadic
public import Init.Data.List.Monadic

/-! Per-channel site projections discard unrelated compiler tables before inspecting their records. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field

/-- Insert one compiler record under its exact PC, retaining occurrence order. -/
private def indexSite (name : String) (result : Std.HashMap Nat (List Site))
    (entry : GuestLayout.WitnessSite) : Std.HashMap Nat (List Site) :=
  result.insert entry.pc ((result[entry.pc]?).getD [] ++
    [⟨name, entry.heap, entry.offset, entry.start, entry.size⟩])

/-- Index all records of one named compiler channel. -/
private def indexGroup (result : Std.HashMap Nat (List Site))
    (group : String × Array GuestLayout.WitnessSite) : Std.HashMap Nat (List Site) :=
  group.2.foldl (indexSite group.1) result

/-- The production table's loops are exactly ordered folds over compiler channel groups. -/
private theorem sites_fold : sites = GuestLayout.witnessSites.foldl indexGroup {} := by
  simp only [sites, Array.forIn_pure_yield_eq_foldl, pure_bind, List.forIn_pure_yield_eq_foldl]
  rfl

/-- Project one named channel from a PC's ordered site list. -/
private def siteProjection (name : String) (pc : Nat) (table : Std.HashMap Nat (List Site)) : List Site :=
  ((table[pc]?).getD []).filter (fun site => site.name == name)

/-- A compiler channel contributes only records with the requested name and PC. -/
private def groupProjection (name : String) (pc : Nat)
    (group : String × Array GuestLayout.WitnessSite) : List Site :=
  if group.1 = name then group.2.toList.filterMap fun entry =>
    if entry.pc = pc then some ⟨group.1, entry.heap, entry.offset, entry.start, entry.size⟩ else none
  else []

/-- One insertion contributes its singleton precisely when both the name and PC match. -/
private theorem indexSite_projection (name channel : String) (pc : Nat)
    (initial : Std.HashMap Nat (List Site)) (entry : GuestLayout.WitnessSite) :
    siteProjection name pc (indexSite channel initial entry) = siteProjection name pc initial ++
      if channel = name ∧ entry.pc = pc then
        [⟨channel, entry.heap, entry.offset, entry.start, entry.size⟩] else [] := by
  by_cases sameName : channel = name <;> by_cases samePC : entry.pc = pc <;>
    simp [siteProjection, indexSite, Std.HashMap.getElem?_insert, sameName, samePC, List.filter_append]

/-- Projecting a channel fold requires inspecting only that channel's own records. -/
private theorem indexList_projection (name channel : String) (pc : Nat)
    (entries : List GuestLayout.WitnessSite) (initial : Std.HashMap Nat (List Site)) :
    siteProjection name pc (entries.foldl (indexSite channel) initial) =
      siteProjection name pc initial ++
      (if channel = name then entries.filterMap fun entry =>
        if entry.pc = pc then some ⟨channel, entry.heap, entry.offset, entry.start, entry.size⟩ else none
       else []) := by
  induction entries generalizing initial with
  | nil => simp only [List.foldl_nil, List.filterMap_nil, ite_self, List.append_nil]
  | cons entry entries ih =>
      rw [List.foldl_cons, ih, indexSite_projection]
      by_cases sameName : channel = name <;> by_cases samePC : entry.pc = pc <;>
        simp only [sameName, samePC, ↓reduceIte, and_self, and_false, false_and,
          List.filterMap_cons, List.append_nil, List.append_assoc, List.singleton_append]

/-- A group fold projects as the ordered concatenation of its matching groups. -/
private theorem groups_projection (name : String) (pc : Nat)
    (groups : List (String × Array GuestLayout.WitnessSite)) (initial : Std.HashMap Nat (List Site)) :
    siteProjection name pc (groups.foldl indexGroup initial) =
      siteProjection name pc initial ++ groups.flatMap (groupProjection name pc) := by
  induction groups generalizing initial with
  | nil => simp only [List.foldl_nil, List.flatMap_nil, List.append_nil]
  | cons group groups ih =>
      rw [List.foldl_cons, ih]
      have projected := indexList_projection name group.1 pc group.2.toList initial
      rw [Array.foldl_toList] at projected
      exact (congrArg (· ++ groups.flatMap (groupProjection name pc)) projected).trans
        (List.append_assoc ..)

/-- The meta channel has exactly its one frame-two, eight-cell compiler destination. -/
private theorem meta_projection (pc : Nat) :
    siteProjection "meta" pc sites = if pc = 16555 then [⟨"meta", false, 2, 0, 8⟩] else [] := by
  rw [sites_fold, groups_projection]
  by_cases atPC : pc = 16555 <;>
    simp [siteProjection, GuestLayout.witnessSites, groupProjection, GuestLayout.metaSites,
      GuestLayout.metaSitesChunk0, GuestLayout.unpackSites, atPC, eq_comm]

/-- The seed channel has exactly its one frame-43, two-cell compiler destination. -/
private theorem seed_projection (pc : Nat) :
    siteProjection "fs_seed" pc sites = if pc = 16588 then [⟨"fs_seed", false, 43, 0, 2⟩] else [] := by
  rw [sites_fold, groups_projection]
  by_cases atPC : pc = 16588 <;>
    simp [siteProjection, GuestLayout.witnessSites, groupProjection, GuestLayout.fsSeedSites,
      GuestLayout.fsSeedSitesChunk0, GuestLayout.unpackSites, atPC, eq_comm]

/-- Projecting site events is exactly projecting the named compiler destinations before interpreting memory. -/
private theorem channelEvents_sites (memory : Memory) (fp : K) (name : String) (entries : List Site) :
    channelEvents name (entries.map (siteEvent memory fp)) =
      (entries.filter (fun site => site.name == name)).map (fun site => (siteEvent memory fp site).destination) := by
  induction entries with
  | nil => rfl
  | cons site entries ih =>
      by_cases same : site.name = name <;>
        simp [channelEvents, List.map_cons, siteEvent, same] at ih ⊢ <;> exact ih

/-- Ordinary advice channels see only their matching compiler sites, independently of the direct-DA return event. -/
private theorem instructionEvents_projection (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (pc : Nat) (fp : K) (name : String) (notDa : name ≠ "da_result") :
    channelEvents name (instructionEvents memory metadata pc fp) =
      (siteProjection name pc metadata).map (fun site => (siteEvent memory fp site).destination) := by
  rw [instructionEvents, channelEvents_append, channelEvents_sites]
  have absent : channelEvents name (if pc == GuestLayout.daVerifyEntry then
      [⟨"da_result", ⟨GuestLayout.daReturnCells, fun i =>
        memory.cellAt (ofK fp) (GuestLayout.daReturnOffset + i)⟩⟩] else []) = [] := by
    split <;> simp [channelEvents, Ne.symm notDa]
  rw [absent, List.append_nil]
  rfl

/-- The exact meta instruction emits its eight cells, and every other instruction emits no meta advice. -/
theorem instructionEvents_meta (memory : Memory) (pc : Nat) (fp : K) :
    channelEvents "meta" (instructionEvents memory sites pc fp) =
      if pc = 16555 then [(siteEvent memory fp ⟨"meta", false, 2, 0, 8⟩).destination] else [] := by
  rw [instructionEvents_projection memory sites pc fp "meta" (by decide), meta_projection]
  split <;> rfl

/-- The exact seed instruction emits its two cells, and every other instruction emits no seed advice. -/
theorem instructionEvents_seed (memory : Memory) (pc : Nat) (fp : K) :
    channelEvents "fs_seed" (instructionEvents memory sites pc fp) =
      if pc = 16588 then [(siteEvent memory fp ⟨"fs_seed", false, 43, 0, 2⟩).destination] else [] := by
  rw [instructionEvents_projection memory sites pc fp "fs_seed" (by decide), seed_projection]
  split <;> rfl

end LeanVmSecurity.Recursion.GuestReader

/-
  Recursion.Split.PairLocal

  A salted proof escape reads the pair only at the half queries of the seed's and the listing
  calls, of the listed verifications' calls, and of the keys of their listed histories.
-/

import Recursion.Split.PresetSalted
import Recursion.Split.PairModel

/-!
# The reads of a salted proof escape

A salted proof escape at the pair `T` reads `T` only at the half queries of the calls of the
seed's string, of the keyed inputs of the listed inputs and of the listed verifications of the
proofs, and at the keys of the proofs' listed histories (`escapeReads`): pairs that answer those
as `T` does have the escape exactly when `T` has (`saltedProofEscape_congr`).

Keccak-256 reads the permutation only at its calls (`keccak256With_congr`), so the seed and the
keyed hash of the listed inputs are those of `T`; the listed verifications read the hash only at
the listed inputs and the IV input, and the permutation only at their calls (`AgreeListed`); and a
group's challenges read the segments only at the keys of its boundary, which are keys of the
listed history (`Seg.badChallenges₂_congr`, `Seg.segmentKeys_prefix`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm
open Recursion.Salted Recursion.SecondDigest
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Keccak-256 reads its calls -/

/-- **An absorption reads the permutation only at its calls.** -/
theorem absorb_congr {f g : KeccakState → KeccakState} :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes), (∀ x ∈ absorbCalls f n s data, g x = f x) →
      absorbCalls g n s data = absorbCalls f n s data ∧
        Id.run (absorbWith (fun s ↦ pure (g s)) n s data) =
          Id.run (absorbWith (fun s ↦ pure (f s)) n s data)
  | 0, s, data, h => ⟨rfl, h (blockInput s (padBlock data)) (List.mem_singleton_self _)⟩
  | n + 1, s, data, h => by
    have h0 := h (blockInput s (data.take rate)) (by simp [absorbCalls])
    obtain ⟨ih₁, ih₂⟩ := absorb_congr n (f (blockInput s (data.take rate))) (data.drop rate)
      fun x hx ↦ h x (by simp only [absorbCalls]; exact List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · simp only [absorbCalls, h0, ih₁]
    · show Id.run (absorbWith (fun s ↦ pure (g s)) n (g (blockInput s (data.take rate)))
          (data.drop rate)) = Id.run (absorbWith (fun s ↦ pure (f s)) n
          (f (blockInput s (data.take rate))) (data.drop rate))
      rw [h0, ih₂]

/-- **Keccak-256 reads the permutation only at its calls.** -/
theorem keccak256With_congr {f g : KeccakState → KeccakState} (data : Bytes)
    (h : ∀ x ∈ absorbCalls f (data.length / rate) (Vector.replicate 25 0) data, g x = f x) :
    Id.run (keccak256With (fun s ↦ pure (g s)) data) =
      Id.run (keccak256With (fun s ↦ pure (f s)) data) := by
  exact congrArg (fun st : KeccakState ↦ #v[Keccak.lane st 0, Keccak.lane st 1, Keccak.lane st 2,
    Keccak.lane st 3]) (absorb_congr _ _ _ h).2

/-- PermutationPair that agree on both halves of a call agree on the call over `V ∘ U`. -/
theorem perm_eq_of_ans {T T' : PermutationPair} {x : KeccakState}
    (hu : T'.ans (.fwd .u x) = T.ans (.fwd .u x))
    (hv : T'.ans (.fwd .v (T.1 x)) = T.ans (.fwd .v (T.1 x))) : T'.perm x = T.perm x := by
  simp only [PermutationPair.ans] at hu hv
  simp only [PermutationPair.perm, hu, hv]

/-! ## The reads -/

/-- The half queries of a list of calls: each call's forward `U` query and its forward `V` query
on the pair. -/
def callQueries (T : PermutationPair) (cs : List KeccakState) : List HalfQuery :=
  cs.flatMap fun x ↦ [.fwd .u x, .fwd .v (T.1 x)]

/-- **The calls a salted proof escape reads**: the seed's, the listing calls and the listed
verifications'. -/
noncomputable def escapeCalls (G : SaltedGuest) (T : PermutationPair) (salt : Salt)
    (out : SaltedOutput) :
    List KeccakState :=
  let seed := splitSeed G T salt
  absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
      (saltString G salt) ++
    (out.1.flatMap fun x ↦ absorbCalls T.perm ((keyedInput seed x).length / rate)
      (Vector.replicate 25 0) (keyedInput seed x)) ++
    out.2.flatMap fun z ↦ verifyCalls (listedTable G.program (splitKeyedHash G T seed) out.1)
      T.perm (verifierComp (seedOf₂ G.program (saltedInput seed z.1))
        (programOf₂ G.program (saltedInput seed z.1)) z.2)

/-- **The half queries a salted proof escape reads**: those of its calls, and the keys of the
proofs' listed histories. -/
noncomputable def escapeReads (G : SaltedGuest) (T : PermutationPair) (salt : Salt)
    (out : SaltedOutput) :
    List HalfQuery :=
  let seed := splitSeed G T salt
  callQueries T (escapeCalls G T salt out) ++
    out.2.flatMap fun z ↦ (Seg.splitKeys G.program
      (listedHistory (seededSecondDigest G.program (saltedInput seed z.1))
        (splitKeyedHash G T seed) (splitPerm T) out.1 z.2)).toList

theorem perm_eq_of_reads {G : SaltedGuest} {T T' : PermutationPair} {salt : Salt}
    {out : SaltedOutput}
    (h : ∀ q ∈ escapeReads G T salt out, T'.ans q = T.ans q) :
    ∀ x ∈ escapeCalls G T salt out, T'.perm x = T.perm x := fun x hx ↦
  perm_eq_of_ans (h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)))
    (h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)))

/-- **A salted proof escape reads the pair only at its reads.** -/
theorem saltedProofEscape_congr (G : SaltedGuest) (salt : Salt) (out : SaltedOutput)
    {T T' : PermutationPair} (h : ∀ q ∈ escapeReads G T salt out, T'.ans q = T.ans q) :
    SaltedProofEscape G salt T' out ↔ SaltedProofEscape G salt T out := by
  have hp := perm_eq_of_reads h
  have hseed : splitSeed G T' salt = splitSeed G T salt :=
    keccak256With_congr _ fun x hx ↦ hp x (by
      simp only [escapeCalls, List.mem_append]; exact Or.inl (Or.inl hx))
  set seed := splitSeed G T salt
  have hhash : ∀ x ∈ ivInput G.program :: out.1,
      splitKeyedHash G T' seed x = splitKeyedHash G T seed x := by
    intro x hx
    simp only [splitKeyedHash]
    split
    · rfl
    · rw [keccak256With_congr _ fun y hy ↦ hp y ?_]
      simp only [escapeCalls, List.mem_append]
      refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨x, ?_, hy⟩))
      rcases List.mem_cons.mp hx with rfl | hx
      · contradiction
      · exact hx
  have hL : listedTable G.program (splitKeyedHash G T' seed) out.1 =
      listedTable G.program (splitKeyedHash G T seed) out.1 := listedTable_congr hhash
  have hcol : Collision G.program (splitKeyedHash G T' seed) out.1 ↔
      Collision G.program (splitKeyedHash G T seed) out.1 := by
    unfold Collision
    constructor <;> rintro ⟨x, hx, y, hy, hne, d, h1, h2⟩ <;>
      refine ⟨x, hx, y, hy, hne, d, ?_, ?_⟩
    · rw [← hhash x hx]; exact h1
    · rw [← hhash y hy]; exact h2
    · rw [hhash x hx]; exact h1
    · rw [hhash y hy]; exact h2
  -- the listed verifications agree
  have hagree : ∀ z ∈ out.2, AgreeListed (seededSecondDigest G.program (saltedInput seed z.1))
      (splitKeyedHash G T seed) (splitKeyedHash G T' seed) (splitPerm T) (splitPerm T') out.1
      z.2 := fun z hz ↦ by
    refine ⟨hhash, fun t ht ↦ ?_⟩
    rcases t with x | s
    · rfl
    · simp only [answersImpl, splitPerm]
      rw [hp s ?_]
      simp only [escapeCalls, List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨z, hz, ?_⟩)
      simp only [verifyCalls, List.mem_filterMap]
      exact ⟨.inr s, ht, rfl⟩
  -- given the listed acceptance, a group's bad end and a passing query read only the reads
  have hev : ∀ z ∈ out.2,
      Accepted (seededSecondDigest G.program (saltedInput seed z.1))
        (listedTable G.program (splitKeyedHash G T seed) out.1) (splitPerm T) z.2 →
      ((BadGroup (Seg.seededAt₂ (Seg.pairSegments T') G.program (saltedInput seed z.1))
          (splitKeyedHash G T' seed) (splitPerm T') out.1 z.2 ∨
        QueryPassComplete (seededSecondDigest G.program (saltedInput seed z.1))
          (splitKeyedHash G T' seed) (splitPerm T') out.1 z.2) ↔
      (BadGroup (Seg.seededAt₂ (Seg.pairSegments T) G.program (saltedInput seed z.1))
          (splitKeyedHash G T seed) (splitPerm T) out.1 z.2 ∨
        QueryPassComplete (seededSecondDigest G.program (saltedInput seed z.1))
          (splitKeyedHash G T seed) (splitPerm T) out.1 z.2)) := fun z hz hacc ↦ by
    set V := seededSecondDigest G.program (saltedInput seed z.1)
    have ha := hagree z hz
    have hacc' : Accepted V (listedTable G.program (splitKeyedHash G T' seed) out.1)
        (splitPerm T') z.2 := (accepted_listed_congrOf ha).mpr hacc
    have hfull : ∀ (Y : PermutationPair),
        Accepted V (listedTable G.program (splitKeyedHash G Y seed) out.1)
        (splitPerm Y) z.2 → Accepted V (splitKeyedHash G Y seed) (splitPerm Y) z.2 :=
      fun Y hY ↦ Recursion.Rom.accepted_mono (fun _ _ h ↦ (listedAnswers_eq_some.mp h).2)
        (fun _ _ h ↦ h) hY
    have hhist := listedHistory_congrOf ha
    refine or_congr ?_ ?_
    · unfold BadGroup
      simp only [show ∀ Y : PermutationPair, Accepted (Seg.seededAt₂ (Seg.pairSegments Y) G.program
          (saltedInput seed z.1)) (splitKeyedHash G Y seed) (splitPerm Y) z.2 ↔
          Accepted V (splitKeyedHash G Y seed) (splitPerm Y) z.2 from fun _ ↦ Iff.rfl,
        show ∀ Y : PermutationPair, listedHistory (Seg.seededAt₂ (Seg.pairSegments Y) G.program
          (saltedInput seed z.1)) = listedHistory V from fun _ ↦ rfl]
      rw [hhist, iff_true_intro (hfull T' hacc'), iff_true_intro (hfull T hacc), true_and,
        true_and]
      refine exists_congr fun h₁ ↦ exists_congr fun h₂ ↦ and_congr_right fun hle ↦
        and_congr_right fun _ ↦ and_congr_right fun hge ↦ ?_
      refine (Seg.badChallenges₂_congr T T' (fun q hq ↦ (h q ?_).symm) hge.2.1).symm
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, hz, ?_⟩)
      rw [Finset.mem_toList]
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image_of_mem _
        (Seg.segmentKeys_prefix G.program (hge.1.trans hle) k hk)
    · unfold QueryPassComplete QueryPassAt WordComplete
      rw [hhist, listedRoots_congrOf ha, hL, iff_true_intro (hfull T' hacc'),
        iff_true_intro (hfull T hacc)]
  unfold SaltedProofEscape
  simp only [hseed]
  rw [hcol, hL]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ ?_
  constructor
  · rintro ⟨hz, hacc, hbq⟩
    have hacc₀ := (accepted_listed_congrOf (hagree z hz)).mp (by rw [← hL] at hacc; exact hacc)
    exact ⟨hz, hacc₀, (hev z hz hacc₀).mp hbq⟩
  · rintro ⟨hz, hacc, hbq⟩
    exact ⟨hz, by rw [← hL]; exact (accepted_listed_congrOf (hagree z hz)).mpr hacc,
      (hev z hz hacc).mpr hbq⟩

end Recursion.Split

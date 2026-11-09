/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Bindings

/-! Exact-run translation validation of the deployed packing helpers. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A frame-relative committed-memory read at a compiler offset. -/
abbrev cell (read : K → Option E) (fp : K) (offset : Nat) := read (fp * gpow offset)

/-- The inlined canonical-limb check exposes exactly the two specification limbs. -/
theorem canonical_vc (read : K → Option E) (fp : K) (word : E)
    (hw : cell read fp 8 = some word) (hz : cell read fp 285 = some 0)
    (hi : cell read fp 2139 = some towerInv) :
    vc Pinned.program.fetch read (Regs.final Pinned.program)
      (fun r => r = ⟨gpow 23423, fp⟩ ∧ ∃ low high, cell read fp 5957 = some low ∧ cell read fp 5959 = some high ∧
        canonicalLimbs word low = some (low, high)) 3 ⟨gpow 23420, fp⟩ := by
  have f0 : Pinned.program.fetch (gpow 23420) = some canonicalCode[0] := fetch_canonical 0
  have f1 : Pinned.program.fetch (gpow 23421) = some canonicalCode[1] := fetch_canonical 1
  have f2 : Pinned.program.fetch (gpow 23422) = some canonicalCode[2] := fetch_canonical 2
  simp only [vc, Regs.next, ← gpow_succ, Nat.reduceAdd, f0, f1, f2,
    instructionVC, readVC, Option.some.injEq, forall_eq']
  intro _ a ha low hl sum hs heq _ x hx inv hinv high hh hm _ z hzero l hl' h hh' hk
  have haw : a = word := Option.some.inj (ha.symm.trans hw)
  have hxs : x = sum := Option.some.inj (hx.symm.trans hs)
  have hii : inv = towerInv := Option.some.inj (hinv.symm.trans hi)
  have hzl : z = 0 := Option.some.inj (hzero.symm.trans hz)
  have hll : l = low := Option.some.inj (hl'.symm.trans hl)
  have hhh : h = high := Option.some.inj (hh'.symm.trans hh)
  have hhigh : high = (word + low) * towerInv := by
    simpa only [hxs, hii, heq, haw] using hm
  have hbase : IsInK low ∧ IsInK high := by
    rw [hll, hhh] at hk
    exact hk.2
  refine ⟨?_, low, high, hl, hh, ?_⟩
  · simp only [hzl, ite_true]
  · simp only [canonicalLimbs, ← hhigh, ite_eq_left hbase]

/-- The inlined two-lane pack checks its inputs and writes the mirror's exact output. -/
theorem pack_vc (read : K → Option E) (fp : K) :
    vc Pinned.program.fetch read (Regs.final Pinned.program)
      (fun r => r = ⟨gpow 58061, fp⟩ ∧ ∃ a b out,
        cell read fp 60 = some a ∧ cell read fp 61 = some b ∧ cell read fp 21 = some out ∧
        pack64x2 a b = some out) 5 ⟨gpow 58056, fp⟩ := by
  apply vc_step (r := ⟨gpow 58056, fp⟩) (fetch_pack 0)
  change readVC (cell read fp 64) (fun z => z = 0 → _)
  intro z hz hz0
  subst z
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 58057, fp⟩) (fetch_pack 1)
  change readVC (cell read fp 64) (fun c => readVC (cell read fp 60) fun a =>
    readVC (cell read fp 61) fun b => _)
  rw [hz, readVC_some]
  intro a ha b hb hk
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 58058, fp⟩) (fetch_pack 2)
  change readVC (cell read fp 65) (fun t => t = tower → _)
  intro t ht htower
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 58059, fp⟩) (fetch_pack 3)
  change readVC (cell read fp 65) (fun t' => readVC (cell read fp 61) fun b' =>
    readVC (cell read fp 66) fun product => product = t' * b' → _)
  rw [ht, readVC_some, hb, readVC_some]
  intro product hp heqp
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 58060, fp⟩) (fetch_pack 4)
  change readVC (cell read fp 60) (fun a' => readVC (cell read fp 66) fun product' =>
    readVC (cell read fp 21) fun out => out = a' + product' → _)
  rw [ha, readVC_some, hp, readVC_some]
  intro out ho heqo
  change _ = _ ∧ _
  have hout : out = a + tower * b := by simpa only [heqp, htower] using heqo
  refine ⟨?_, a, b, out, rfl, rfl, ho, ?_⟩
  · simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  · simp only [pack64x2, ite_eq_left hk.2, hout]

/-- The standalone canonicality checker validates its arbitrary hint and restores the compiler ABI registers. -/
theorem assert_vc (read : K → Option E) (fp : K) :
    vc Pinned.program.fetch read (Regs.final Pinned.program)
      (fun r => ∃ word low retpc retfp,
        cell read fp 2 = some word ∧ cell read fp 4 = some low ∧ cell read fp 3 = some 0 ∧
        cell read fp 0 = some retpc ∧ cell read fp 1 = some retfp ∧
        IsInK retpc ∧ IsInK retfp ∧ assertCanonical word low = some 0 ∧
        r = ⟨retpc.limb 0, retfp.limb 0⟩) 8 ⟨gpow 17401, fp⟩ := by
  apply vc_step (r := ⟨gpow 17401, fp⟩) (fetch_assert 0)
  change readVC (cell read fp 2) (fun word => readVC (cell read fp 4) fun low =>
    readVC (cell read fp 5) fun sum => sum = word + low → _)
  intro word hw low hl sum hs heqs
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17402, fp⟩) (fetch_assert 1)
  change readVC (cell read fp 6) (fun inv => inv = towerInv → _)
  intro inv hi heqi
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17403, fp⟩) (fetch_assert 2)
  change readVC (cell read fp 5) (fun sum' => readVC (cell read fp 6) fun inv' =>
    readVC (cell read fp 7) fun high => high = sum' * inv' → _)
  rw [hs, readVC_some, hi, readVC_some]
  intro high hh heqh
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17404, fp⟩) (fetch_assert 3)
  change readVC (cell read fp 8) (fun zero => zero = 0 → _)
  intro zero hz heqz
  subst zero
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17405, fp⟩) (fetch_assert 4)
  change readVC (cell read fp 8) (fun zero => readVC (cell read fp 4) fun low' =>
    readVC (cell read fp 7) fun high' => _)
  rw [hz, readVC_some, hl, readVC_some, hh, readVC_some]
  intro hk
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17406, fp⟩) (fetch_assert 5)
  change readVC (cell read fp 3) (fun out => out = 0 → _)
  intro out ho heqo
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17407, fp⟩) (fetch_assert 6)
  change readVC (cell read fp 9) (fun one => one = 1 → _)
  intro one h1 heq1
  subst one
  simp only [Regs.next, ← gpow_succ, Nat.reduceAdd]
  apply vc_step (r := ⟨gpow 17408, fp⟩) (fetch_assert 7)
  change readVC (cell read fp 9) (fun one => readVC (cell read fp 0) fun retpc =>
    readVC (cell read fp 1) fun retfp => _)
  rw [h1, readVC_some]
  intro retpc hrp retfp hrf hbase
  change ∃ word low retpc retfp, _
  have hhcalc : high = (word + low) * towerInv := by
    simpa only [heqi, heqs] using heqh
  have hcanon : canonicalLimbs word low = some (low, high) := by
    simp only [canonicalLimbs, ← hhcalc, ite_eq_left hk.2]
  refine ⟨word, low, retpc, retfp, hw, rfl, ?_, hrp, hrf, hbase.2.1, hbase.2.2, ?_, ?_⟩
  · exact ho.trans (congrArg some heqo)
  · simp only [assertCanonical, hcanon, bind, Option.bind_some, pure]
  · simp only [one_ne_zero, ite_false]

/-- Any exact run of the certified canonical-limb slice returns the specification's two limbs. -/
theorem canonical_correct {κ : Nat} (image : MemImage κ) (fp : K) (word : E) (result : Regs K)
    (hw : cell image.read fp 8 = some word) (hz : cell image.read fp 285 = some 0)
    (hi : cell image.read fp 2139 = some towerInv)
    (execution : run Pinned.program image 3 ⟨gpow 23420, fp⟩ = some result) :
    result = ⟨gpow 23423, fp⟩ ∧
      cell image.read fp 5957 = some (ofK (word.limb 0)) ∧
      cell image.read fp 5959 = some (ofK (word.limb 1)) ∧ IsCanonical128 word := by
  obtain ⟨hr, low, high, hl, hh, hm⟩ := vc_sound Pinned.program image _ 3 _ result
    (canonical_vc image.read fp word hw hz hi) execution
  obtain ⟨h0, h1, hc⟩ := canonicalLimbs_sound hm
  exact ⟨hr, hl.trans (congrArg some h0), hh.trans (congrArg some h1), hc⟩

/-- Any exact run of the certified pack slice writes the specification's canonical two-limb cell. -/
theorem pack_correct {κ : Nat} (image : MemImage κ) (fp : K) (result : Regs K)
    (execution : run Pinned.program image 5 ⟨gpow 58056, fp⟩ = some result) :
    result = ⟨gpow 58061, fp⟩ ∧ ∃ a b out,
      cell image.read fp 60 = some a ∧ cell image.read fp 61 = some b ∧
      cell image.read fp 21 = some out ∧
      out = E.ofLimbs (a.limb 0) (b.limb 0) 0 ∧ IsCanonical128 out := by
  obtain ⟨hr, a, b, out, ha, hb, ho, hm⟩ := vc_sound Pinned.program image _ 5 _ result
    (pack_vc image.read fp) execution
  exact ⟨hr, a, b, out, ha, hb, ho, pack64x2_sound hm⟩

/-- Any exact run of the standalone canonical checker returns zero, proves canonicality and restores its caller registers. -/
theorem assert_correct {κ : Nat} (image : MemImage κ) (fp : K) (result : Regs K)
    (execution : run Pinned.program image 8 ⟨gpow 17401, fp⟩ = some result) :
    ∃ word retpc retfp,
      cell image.read fp 2 = some word ∧ IsCanonical128 word ∧ cell image.read fp 3 = some 0 ∧
      cell image.read fp 0 = some retpc ∧ cell image.read fp 1 = some retfp ∧
      IsInK retpc ∧ IsInK retfp ∧ result = ⟨retpc.limb 0, retfp.limb 0⟩ := by
  obtain ⟨word, low, retpc, retfp, hw, _, ho, hrp, hrf, hpc, hfp, hm, hr⟩ :=
    vc_sound Pinned.program image _ 8 _ result (assert_vc image.read fp) execution
  exact ⟨word, retpc, retfp, hw, (assertCanonical_sound hm).2, ho, hrp, hrf, hpc, hfp, hr⟩

/-- The deployed standalone checker supplies an exact-length call contract for every input cell. -/
theorem assert_contract (fp : K) :
    Contract Pinned.program 8 (fun _ r => r = ⟨gpow 17401, fp⟩)
      (fun read r => ∃ word retpc retfp,
        cell read fp 2 = some word ∧ IsCanonical128 word ∧ cell read fp 3 = some 0 ∧
        cell read fp 0 = some retpc ∧ cell read fp 1 = some retfp ∧
        IsInK retpc ∧ IsInK retfp ∧ r = ⟨retpc.limb 0, retfp.limb 0⟩) := by
  intro κ image start result hstart hr
  subst start
  exact assert_correct image fp result hr

end LeanVmSecurity.Recursion.Translation

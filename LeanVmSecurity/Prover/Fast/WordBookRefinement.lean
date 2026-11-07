/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.WordBook
public import LeanVmSecurity.Prover.Fast.Execute

/-! Consecutive packed powers and soundness of the checked reverse index. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.WordBook
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- One shift-and-reduce step is the next exponent-address word. -/
theorem xtime_gpow (i : Nat) :
    (Word.mk (Word.xtime (Word.ofField (gpow i)).val)) = Word.ofField (gpow (i + 1)) := by
  apply Word.toField_injective
  rw [Word.toField_ofField]
  change nextPower (gpow i) = gpow (i + 1)
  rw [nextPower_eq, ← gpow_succ]

/-- The scalar consecutive-power loop fills precisely its canonical packed interval. -/
theorem fillPowers_eq (remaining start : Nat) (h : start + remaining ≤ n)
    (powers : Packed.Buffer n) (hf : 24 * n < USize.size) :
    fillPowers remaining start h (Word.ofField (gpow start)).val powers hf =
      fillFrom (fun i => Word.ofField (gpow i.val)) remaining start h powers := by
  induction remaining generalizing start powers with
  | zero => rfl
  | succ remaining ih =>
    rw [fillPowers, show Word.xtime (Word.ofField (gpow start)).val =
      (Word.ofField (gpow (start + 1))).val from congrArg Word.val (xtime_gpow start), ih,
      writeWord_eq, fillFrom]

/-- Every allocated forward power is exactly the protocol's exponent address. -/
theorem read_fillPowers (n : Nat) (hf : 24 * n < USize.size) (i : Fin n) :
    (Packed.read (fillPowers n 0 (by omega) 1 (zeros n) hf) i).toField = gpow i.val := by
  change (Packed.read (fillPowers n 0 (by omega) (Word.ofField (gpow 0)).val (zeros n) hf) i).toField = _
  rw [fillPowers_eq, read_fillFrom, ite_eq_left (by have := i.isLt; omega), Word.toField_ofField]

/-- Successful reverse-index construction retains the exact filled forward buffer. -/
theorem build_powers (n : Nat) (hf : 24 * n < USize.size) (book : WordBook n)
    (h : build n hf = .ok book) :
    book.powers = fillPowers n 0 (by omega) 1 (zeros n) hf := by
  unfold build at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · cases h
    rfl

/-- Every forward coordinate of a successfully constructed address book is canonical. -/
theorem build_correct (n : Nat) (hf : 24 * n < USize.size) (book : WordBook n)
    (h : build n hf = .ok book) (i : Fin n) :
    (Packed.read book.powers i).toField = gpow i.val := by
  rw [build_powers n hf book h]
  exact read_fillPowers n hf i

/-- A successful probe always returns an allocated exponent with the requested full word. -/
theorem probe_sound (book : WordBook n) (address : UInt64) (fuel : Nat) (slot : USize) (i : Nat)
    (h : probe book address fuel slot = some i) :
    ∃ hi : i < n, (Packed.read book.powers ⟨i, hi⟩).val = address := by
  induction fuel generalizing slot with
  | zero => cases h
  | succ fuel ih =>
    rw [probe] at h
    split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
            exact ⟨‹_ < n›, by simp only [readWord_eq] at *; assumption⟩
          · exact ih _ h
        · cases h
    · cases h

/-- Checked reverse-index hits are exact, independent of collisions or malformed slot contents. -/
theorem lookup_sound (book : WordBook n) (address : Word) (i : Nat)
    (h : lookup book address = some i) :
    ∃ hi : i < n, Packed.read book.powers ⟨i, hi⟩ = address := by
  obtain ⟨hi, he⟩ := probe_sound book address.val _ _ i h
  exact ⟨hi, by cases heq : Packed.read book.powers ⟨i, hi⟩; cases address; simpa only [heq, Word.mk.injEq] using he⟩

/-- Cached powers and binary powers have the same interpretation at every natural exponent. -/
theorem power_eq (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val) (i : Nat) :
    (book.power i).toField = gpow i := by
  unfold power
  split
  · rw [readWord_eq]
    exact correct _
  · exact BF64.map_wordPow Word.toField Word.toField_injective
      ⟨1⟩ Word.mulMasked rfl Word.toField_mulMasked ⟨2⟩ i

/-- Every power returned by a successfully built book agrees with exponent addressing. -/
theorem power_build (n : Nat) (hf : 24 * n < USize.size) (book : WordBook n)
    (h : build n hf = .ok book) (i : Nat) : (book.power i).toField = gpow i :=
  power_eq book (build_correct n hf book h) i

/-- A successful reverse lookup in a built book denotes the requested canonical address. -/
theorem lookup_build_sound (n : Nat) (hf : 24 * n < USize.size) (book : WordBook n)
    (h : build n hf = .ok book) (address : Word) (i : Nat)
    (hi : lookup book address = some i) : i < n ∧ address.toField = gpow i := by
  obtain ⟨hin, he⟩ := lookup_sound book address i hi
  exact ⟨hin, (congrArg Word.toField he).symm.trans (build_correct n hf book h ⟨i, hin⟩)⟩

/-- Distinct canonical forward exponents have distinct complete machine words. -/
theorem powers_injective (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (bound : n ≤ 2 ^ 64 - 1) : Function.Injective (Packed.read book.powers) := by
  intro i j equal
  apply Fin.ext
  apply gpow_injOn (Nat.lt_of_lt_of_le i.isLt bound) (Nat.lt_of_lt_of_le j.isLt bound)
  simpa only [correct] using congrArg Word.toField equal

/-- Equality of all machine-word bits determines the packed field carrier. -/
private theorem word_ext {a b : Word} (equal : a.val = b.val) : a = b := by
  cases a
  cases b
  cases equal
  rfl

/-- Inserting a canonical exponent leaves every occupied reverse-index slot unchanged. -/
theorem insert_preserves_occupied (book : WordBook n)
    (distinct : Function.Injective (Packed.read book.powers))
    (bound : n < 2 ^ 64) (index : Fin n) (fuel : Nat) (slot : USize)
    (result : Packed.Buffer (2 * n))
    (success : insert book.powers book.fits (Packed.read book.powers index).val
      index.val fuel slot book.slots = .ok result)
    (j : Fin (2 * n)) (occupied : (Packed.read book.slots j).val ≠ 0) :
    Packed.read result j = Packed.read book.slots j := by
  induction fuel generalizing slot with
  | zero => cases success
  | succ fuel ih =>
    rw [insert] at success
    split at success
    · next hs =>
      dsimp only at success
      split at success
      · next empty =>
        cases success
        rw [writeWord_eq, Packed.read_write]
        split
        · next equal =>
          have hj : j = ⟨slot.toNat, hs⟩ := equal.symm
          subst j
          apply False.elim
          apply occupied
          apply UInt64.toNat_inj.mp
          simpa only [readWord_eq, UInt64.toNat_zero] using empty
        · rfl
      · next nonempty =>
        split at success
        · next hc =>
          split at success
          · next equal =>
            have he : (⟨(readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat - 1, hc⟩ : Fin n) = index := by
              apply distinct
              apply word_ext
              simpa only [readWord_eq] using equal
            have hi : (readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat = index.val + 1 := by
              have hv : (readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat - 1 = index.val := congrArg Fin.val he
              have hn : (readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat ≠ 0 := nonempty
              omega
            cases success
            rw [writeWord_eq, Packed.read_write]
            split
            · next hj =>
              subst j
              apply word_ext
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_ofNat_of_lt' (by have := index.isLt; change _ < 2 ^ 64; omega)]
              simpa only [readWord_eq] using hi.symm
            · rfl
          · exact ih _ success
        · cases success
    · cases success

/-- A newly stored exponent is immediately recognized with full forward-word validation. -/
theorem probe_stored (book : WordBook n) (bound : n < 2 ^ 64) (index : Fin n)
    (slot : USize) (hs : slot.toNat < 2 * n) (fuel : Nat) :
    probe { book with slots := (writeWord book.slots ⟨slot.toNat, hs⟩
      ⟨UInt64.ofNat (index.val + 1)⟩ (by have := book.fits; omega)) }
      (Packed.read book.powers index).val (fuel + 1) slot = some index.val := by
  rw [probe]
  simp only [hs, ↓reduceDIte, readWord_eq, writeWord_eq, Packed.read_write, ite_true]
  have hi : (UInt64.ofNat (index.val + 1)).toNat = index.val + 1 :=
    UInt64.toNat_ofNat_of_lt' (by have := index.isLt; change _ < 2 ^ 64; omega)
  simp only [hi, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
    index.isLt, ↓reduceDIte, ite_true]

/-- Successful insertion makes its exponent discoverable along the same bounded probe chain. -/
theorem probe_insert (book : WordBook n)
    (distinct : Function.Injective (Packed.read book.powers))
    (bound : n < 2 ^ 64) (index : Fin n) (fuel : Nat) (slot : USize)
    (result : Packed.Buffer (2 * n))
    (success : insert book.powers book.fits (Packed.read book.powers index).val
      index.val fuel slot book.slots = .ok result) :
    probe {book with slots := result} (Packed.read book.powers index).val fuel slot = some index.val := by
  induction fuel generalizing slot with
  | zero => cases success
  | succ fuel ih =>
    rw [insert] at success
    split at success
    · next hs =>
      dsimp only at success
      split at success
      · cases success
        exact probe_stored book bound index slot hs fuel
      · next nonempty =>
        split at success
        · next hc =>
          split at success
          · cases success
            exact probe_stored book bound index slot hs fuel
          · next unequal =>
            have occupied : (Packed.read book.slots ⟨slot.toNat, hs⟩).val ≠ 0 := by
              intro zero
              apply nonempty
              simp only [readWord_eq, zero, UInt64.toNat_zero]
            have retained := insert_preserves_occupied book distinct bound index fuel
              (nextSlot n slot) result success ⟨slot.toNat, hs⟩ occupied
            rw [probe]
            simp only [hs, ↓reduceDIte, readWord_eq, retained]
            simp only [readWord_eq] at nonempty hc unequal
            simp only [nonempty, ite_false, hc, ↓reduceDIte, unequal]
            exact ih _ success
        · cases success
    · cases success

/-- Preserving occupied slots preserves every already successful bounded probe. -/
theorem probe_preserved (book : WordBook n) (result : Packed.Buffer (2 * n))
    (retained : ∀ j : Fin (2 * n), (Packed.read book.slots j).val ≠ 0 →
      Packed.read result j = Packed.read book.slots j)
    (address : UInt64) (fuel : Nat) (slot : USize) (index : Nat)
    (success : probe book address fuel slot = some index) :
    probe {book with slots := result} address fuel slot = some index := by
  induction fuel generalizing slot with
  | zero => cases success
  | succ fuel ih =>
    rw [probe] at success
    split at success
    · next hs =>
      dsimp only at success
      split at success
      · cases success
      · next nonempty =>
        have occupied : (Packed.read book.slots ⟨slot.toNat, hs⟩).val ≠ 0 := by
          intro zero
          apply nonempty
          simp only [readWord_eq, zero, UInt64.toNat_zero]
        rw [probe]
        simp only [hs, ↓reduceDIte, readWord_eq, retained _ occupied]
        simp only [readWord_eq] at nonempty success
        simp only [nonempty, ite_false]
        split at success
        · next hc =>
          simp only [hc, ↓reduceDIte]
          split at success
          · next equal => simpa only [equal, ite_true] using success
          · next unequal =>
            rw [ite_eq_right unequal]
            exact ih _ success
        · cases success
    · cases success

/-- Insertion retains every previously discoverable exponent, including collision-chain hits. -/
theorem lookup_insert_preserved (book : WordBook n)
    (distinct : Function.Injective (Packed.read book.powers))
    (bound : n < 2 ^ 64) (inserted : Fin n) (fuel : Nat) (slot : USize)
    (result : Packed.Buffer (2 * n))
    (success : insert book.powers book.fits (Packed.read book.powers inserted).val
      inserted.val fuel slot book.slots = .ok result)
    (address : Word) (index : Nat) (found : lookup book address = some index) :
    lookup {book with slots := result} address = some index :=
  probe_preserved book result
    (fun j occupied => insert_preserves_occupied book distinct bound inserted fuel slot result success j occupied)
    address.val _ _ index found

/-- A successful finite insertion schedule retains old hits and makes every inserted exponent reachable. -/
theorem insert_indices_complete (book : WordBook n)
    (distinct : Function.Injective (Packed.read book.powers))
    (bound : n < 2 ^ 64) (indices : List Nat)
    (bounded : ∀ i ∈ indices, i < n) (result : Packed.Buffer (2 * n))
    (success : forIn' indices book.slots (fun i hi slots => do
      let next ← insert book.powers book.fits (Packed.read book.powers ⟨i, bounded i hi⟩).val
        i (2 * n) (initialSlot n (Packed.read book.powers ⟨i, bounded i hi⟩).val) slots
      pure (ForInStep.yield next)) = .ok result) :
    (∀ address index, lookup book address = some index →
      lookup {book with slots := result} address = some index) ∧
    (∀ i (hi : i ∈ indices), lookup {book with slots := result}
      (Packed.read book.powers ⟨i, bounded i hi⟩) = some i) := by
  induction indices generalizing book result with
  | nil =>
    simp only [List.forIn'_nil] at success
    cases success
    exact ⟨fun _ _ found => found, fun _ hi => False.elim (List.not_mem_nil hi)⟩
  | cons first rest ih =>
    have firstBound : first < n := bounded first List.mem_cons_self
    have restBound : ∀ i ∈ rest, i < n := fun i hi => bounded i (List.mem_cons_of_mem first hi)
    rw [List.forIn'_cons] at success
    cases inserted : insert book.powers book.fits (Packed.read book.powers ⟨first, firstBound⟩).val
      first (2 * n) (initialSlot n (Packed.read book.powers ⟨first, firstBound⟩).val) book.slots with
    | error error =>
      simp only [inserted, bind, Except.bind] at success
      cases success
    | ok middle =>
      simp only [inserted, bind, Except.bind, pure, Except.pure] at success
      obtain ⟨preserves, complete⟩ := ih {book with slots := middle} distinct restBound result success
      constructor
      · intro address index found
        apply preserves address index
        exact lookup_insert_preserved book distinct bound ⟨first, firstBound⟩ _ _ middle inserted address index found
      · intro i hi
        rcases List.mem_cons.mp hi with equal | member
        · subst i
          apply preserves (Packed.read book.powers ⟨first, firstBound⟩) first
          exact probe_insert book distinct bound ⟨first, firstBound⟩ _ _ middle inserted
        · exact complete i member

/-- Every exponent in a successfully constructed reverse index is reachable despite collisions. -/
theorem build_lookup (n : Nat) (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (success : build n hf = .ok book) (i : Fin n) :
    lookup book (Packed.read book.powers i) = some i.val := by
  let powers := fillPowers n 0 (by omega) 1 (zeros n) hf
  let initial : WordBook n := ⟨powers, zeros (2 * n), hf⟩
  have bounded : ∀ j ∈ List.range' 0 n, j < n := by
    intro j hj
    obtain ⟨k, hk, equal⟩ := List.mem_range'.mp hj
    omega
  let inserted := forIn' (List.range' 0 n) initial.slots (fun j hj slots => do
    let next ← insert initial.powers initial.fits
      (Packed.read initial.powers ⟨j, bounded j hj⟩).val j (2 * n)
      (initialSlot n (Packed.read initial.powers ⟨j, bounded j hj⟩).val) slots
    pure (ForInStep.yield next))
  have build_eq : build n hf = inserted.map (fun slots => (⟨powers, slots, hf⟩ : WordBook n)) := by
    unfold build inserted
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, readWord_eq]
    rfl
  rw [build_eq] at success
  cases he : inserted with
  | error error => simp only [he, Except.map] at success; cases success
  | ok slots =>
    simp only [he, Except.map] at success
    cases success
    have correct : ∀ j : Fin n, (Packed.read initial.powers j).toField = gpow j.val :=
      read_fillPowers n hf
    have complete := (insert_indices_complete initial (powers_injective initial correct bound)
      (by omega) (List.range' 0 n) bounded slots he).2
    exact complete i.val (List.mem_range'.mpr ⟨i.val, i.isLt, by omega⟩)

/-- Every cached forward power round-trips through a successfully built reverse index. -/
theorem lookup_power_build (n : Nat) (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (success : build n hf = .ok book) (i : Fin n) :
    lookup book (book.power i.val) = some i.val := by
  rw [power, dite_eq_left i.isLt, readWord_eq]
  exact build_lookup n hf bound book success i

/-- The built reverse index accepts exactly the allocated canonical exponent addresses. -/
theorem lookup_build_iff (n : Nat) (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (success : build n hf = .ok book) (address : Word) (i : Nat) :
    lookup book address = some i ↔ i < n ∧ address.toField = gpow i := by
  constructor
  · exact lookup_build_sound n hf book success address i
  · rintro ⟨hi, equal⟩
    have word : address = Packed.read book.powers ⟨i, hi⟩ := by
      apply Word.toField_injective
      rw [equal, build_correct n hf book success]
    rw [word]
    exact build_lookup n hf bound book success ⟨i, hi⟩

/-- Bounded native reverse lookup equals the semantic discrete-log interface. -/
theorem lookup_eq_gLog (memoryLog : Nat) (hlog : memoryLog < 64)
    (hf : 24 * 2 ^ memoryLog < USize.size) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (book : WordBook (2 ^ memoryLog)) (success : build (2 ^ memoryLog) hf = .ok book)
    (address : Word) : lookup book address = (gLog? memoryLog address.toField).map Fin.val := by
  apply Option.ext
  intro i
  rw [lookup_build_iff _ hf bound book success]
  constructor
  · rintro ⟨hi, equal⟩
    rw [(gLog?_spec hlog).mpr (show address.toField = gpow (⟨i, hi⟩ : Fin (2 ^ memoryLog)) from equal)]
    rfl
  · intro found
    obtain ⟨j, hj, equal⟩ := Option.map_eq_some_iff.mp found
    cases equal
    exact ⟨j.isLt, (gLog?_spec hlog).mp hj⟩

end LeanVmSecurity.Prover.Fast.WordBook

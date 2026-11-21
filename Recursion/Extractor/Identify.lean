/-
  Recursion.Extractor.Identify

  The extractor's backward pass against the mathematics: its agreeing columns are the set `S_i`,
  its lanes are the messages of a codeword that agrees with the word there, its join of the lanes
  is `joinMsg`, and the stack of level `0`'s lanes is a stack whose encoding agrees with the word.
-/

module

public import Recursion.Extractor.LemmaL
public import Recursion.Extractor.Interpolate

/-!
# The backward pass against the mathematics

* **The agreeing columns** (`agreeingColumns`, a list of column numbers) are the columns of the set
  `S_i` (`mem_agreeingColumns_iff`, `length_agreeingColumns`): the listed columns at which the
  encoding of the held message equals the fold of the word.
* **A level's lanes** (`levelLanes_of_V`): if an interleaved codeword `V` of the level's code
  agrees with the word on `S_i` and `S_i` has `2^κ` columns, the lanes are the messages of `V`'s
  lanes (`decode`).
* **The join** (`joinLanes_bitsToNat`): `joinLanes`, read at the bits of a point, is leanVM's
  `joinMsg` of the lanes' messages: the lane bits are the low bits.
* **Level `0`** (`levelLanes_of_stack`, `stackOfLanes_eq`): if the encoding of a stack `q` agrees with
  `W_0` on `S_0`, lane `u`, coefficient `j` of the decoded lanes is cell `j + 2^κ·u` of `q`
  (`blockOf`), and the stack of the lanes is `q`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## Bits -/

theorem exists_bitsToNat {κ p : ℕ} (hp : p < 2 ^ κ) : ∃ u : Fin κ → Bool, bitsToNat u = p :=
  ⟨(bitsEquiv κ).symm ⟨p, hp⟩, by rw [← bitsEquiv_val, Equiv.apply_symm_apply]⟩

/-- **`joinLanes` at the bits of a point is `joinMsg`.** -/
theorem joinLanes_bitsToNat {m κ' n : ℕ} (hn : n = m + κ') (g : ℕ → ℕ → E)
    (gm : (Fin m → Bool) → (Fin κ' → Bool) → E)
    (hg : ∀ u x, g (bitsToNat u) (bitsToNat x) = gm u x) (y : Fin n → Bool) :
    joinLanes m g (bitsToNat y) = joinMsg hn gm y := by
  subst hn
  have hy : y = Fin.append (fun i ↦ y (Fin.castAdd κ' i)) (fun i ↦ y (Fin.natAdd m i)) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hlt := bitsToNat_lt (fun i : Fin m ↦ y (Fin.castAdd κ' i))
  rw [joinLanes, hy, bitsToNat_append, ← hy]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlt, Nat.zero_add, hg]
  rfl

/-- **Encodings at equal parameters, of messages equal on equal bits, at equal columns.** -/
theorem enc_congr {κ R κ' R' : ℕ} (hκ : κ = κ') (hR : R = R') (g : (Fin κ → Bool) → E)
    (g' : (Fin κ' → Bool) → E) (hg : ∀ x x', bitsToNat x = bitsToNat x' → g x = g' x')
    {v : Fin (2 ^ (κ + R))} {v' : Fin (2 ^ (κ' + R'))} (hv : v.val = v'.val) :
    enc κ R g v = enc κ' R' g' v' := by
  subst hκ hR
  have : g = g' := funext fun x ↦ hg x x rfl
  subst this
  rw [Fin.ext hv]

/-! ## The agreeing columns -/

/-- The set `S_i` at the code `P`: the listed columns where the encoding of `G` agrees with the
fold of the word. -/
noncomputable def agreeFin (i : ℕ) (P : LevelCode) (cs : List (ℕ × ℕ × Word)) (lf : List E)
    (G : ℕ → E) : Finset (Fin P.n) :=
  (listedO i cs P.n).filter fun v ↦
    enc P.κ P.R (fun x ↦ G (bitsToNat x)) v = foldsN lf (laneO i cs P.n) 0 v

theorem mem_agreeingColumns_iff {i : ℕ} {P : LevelCode} {cs : List (ℕ × ℕ × Word)} {lf : List E}
    {G : ℕ → E} (v : Fin P.n) :
    v.val ∈ agreeingColumns i P.κ P.R cs lf G ↔ v ∈ agreeFin i P cs lf G := by
  rw [mem_agreeingColumns, agreeFin, Finset.mem_filter]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v.isLt, h1, h2.symm⟩

theorem length_agreeingColumns (i : ℕ) (P : LevelCode) (cs : List (ℕ × ℕ × Word)) (lf : List E)
    (G : ℕ → E) :
    (agreeingColumns i P.κ P.R cs lf G).length = (agreeFin i P cs lf G).card := by
  classical
  rw [← List.toFinset_card_of_nodup (agreeingColumns_nodup _ _ _ _ _ _),
    ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_image]
  constructor
  · intro hp
    have hlt := (mem_agreeingColumns.1 hp).1
    exact ⟨⟨p, hlt⟩, (mem_agreeingColumns_iff ⟨p, hlt⟩).1 hp, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mem_agreeingColumns_iff v).2 hv

/-! ## A level's lanes -/

/-- **A level's lanes are the messages of a codeword agreeing with the word on `S_i`.** -/
theorem levelLanes_of_V {i ℓ : ℕ} {P : LevelCode} (hP : P.κ + P.R < 64)
    {cs : List (ℕ × ℕ × Word)} {lf : List E} {G : ℕ → E} (V : (Fin ℓ → Bool) → Fin P.n → E)
    (hV : IsInterleavedCodeword P.code V)
    (hagree : ∀ v ∈ agreeFin i P cs lf G, ∀ u, V u v = rowsOf ℓ (laneO i cs P.n) u v)
    (hS : 2 ^ P.κ ≤ (agreeFin i P cs lf G).card) :
    ∃ lanes, levelLanes i P.κ P.R cs lf G = some lanes ∧
      ∀ u x, lanes (bitsToNat u) (bitsToNat x) = decode P V u x := by
  refine levelLanes_of_codeword hP (decode P V) (fun u v hv ↦ ?_)
    (by rw [length_agreeingColumns]; exact hS)
  have hlt := (mem_agreeingColumns.1 hv).1
  have hv' := (mem_agreeingColumns_iff ⟨v, hlt⟩).1 hv
  rw [enc_decode P hV u, hagree _ hv' u]
  rfl

/-! ## Level `0` -/

theorem getD_lanesOf_zero (row : List K) (j : ℕ) :
    (lanesOf 0 row).getD j 0 = ofK (row.reverse.getD j 0) := by
  simp only [lanesOf, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases row.reverse[j]? with _ | x <;> simp

/-- **The lanes of level `0`** are the cells of a stack whose encoding agrees with the word on
`S_0`. -/
theorem levelLanes_of_stack {P : LevelCode} (hP : P.κ + P.R < 64) {cs : List (ℕ × ℕ × Word)}
    {lf : List E}
    {G : ℕ → E} {μs R : ℕ} (hκ : P.κ = μs - laneBits) (hR : P.R = R) (q : Column μs)
    (hagree : ∀ v ∈ agreeFin 0 P cs lf G, ∀ (u : Fin (2 ^ laneBits))
      (hv : v.val < 2 ^ (μs - laneBits + R)),
      laneOf (wordOf cs 0) u v.val = enc (μs - laneBits) R (blockOf q u) ⟨v.val, hv⟩)
    (hS : 2 ^ P.κ ≤ (agreeFin 0 P cs lf G).card) :
    ∃ lanes, levelLanes 0 P.κ P.R cs lf G = some lanes ∧
      ∀ p < 2 ^ laneBits * 2 ^ P.κ, lanes (p / 2 ^ P.κ) (p % 2 ^ P.κ) = ofK (q.values.getD p 0) := by
  let g : (Fin laneBits → Bool) → (Fin P.κ → Bool) → E := fun u x ↦
    ofK (q.values.getD (bitsToNat x + 2 ^ P.κ * bitsToNat u) 0)
  have hl0 : ∀ (u : Fin laneBits → Bool) (v : ℕ) (hv : v ∈ agreeingColumns 0 P.κ P.R cs lf G),
      (lanesOf 0 (wordOf cs 0 v)).getD (bitsToNat u) 0 =
        enc P.κ P.R (g u) ⟨v, (mem_agreeingColumns.1 hv).1⟩ := by
    intro u v hv
    have hlt := (mem_agreeingColumns.1 hv).1
    have hv' := (mem_agreeingColumns_iff ⟨v, hlt⟩).1 hv
    have hvs : v < 2 ^ (μs - laneBits + R) := by rwa [← hκ, ← hR]
    have h := hagree _ hv' ⟨bitsToNat u, bitsToNat_lt u⟩ hvs
    rw [getD_lanesOf_zero]
    unfold laneOf at h
    rw [h]
    refine enc_congr hκ.symm hR.symm _ _ (fun x x' hxx ↦ ?_) rfl
    simp only [blockOf, g, hxx, hκ]
  obtain ⟨lanes, hl, hlanes⟩ := levelLanes_of_codeword hP g hl0
    (by rw [length_agreeingColumns]; exact hS)
  refine ⟨lanes, hl, fun p hp ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_bitsToNat (κ := laneBits) (p := p / 2 ^ P.κ)
    (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
  obtain ⟨x, hx⟩ := exists_bitsToNat (κ := P.κ) (Nat.mod_lt p (Nat.two_pow_pos _))
  rw [← hu, ← hx, hlanes u x]
  simp only [g, hu, hx, Nat.mod_add_div]

/-- **The stack of level `0`'s lanes.** -/
theorem stackOfLanes_eq {μ κ : ℕ} (hμ : μ = laneBits + κ) {lanes : ℕ → ℕ → E} {x : Vector K (2 ^ μ)}
    (h : ∀ p < 2 ^ laneBits * 2 ^ κ, lanes (p / 2 ^ κ) (p % 2 ^ κ) = ofK (x.toArray.getD p 0)) :
    stackOfLanes μ κ lanes = x := by
  apply Vector.ext
  intro p hp
  simp only [stackOfLanes, Vector.getElem_ofFn]
  rw [h p (by rw [← pow_add, ← hμ]; exact hp)]
  simp [Array.getD, hp]

end
end Recursion

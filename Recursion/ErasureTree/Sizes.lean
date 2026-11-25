/-
  Recursion.ErasureTree.Sizes

  The sizes of the statements and proofs the tree extractor meets.
-/

module

public import Recursion.ErasureTree.NormalizeCost

/-!
# The sizes of the statements and proofs

* **`sz_root_le`**: the parse never enlarges a value, so the root statement and proof of an output
  that parses as a tree output are together smaller than the output (`MachineValue.size`);
* **`sz_statement_le`**: a statement of `n` signature claims and a point of `m` coordinates has
  size at most `11·n + 5·m + 15`.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node

public section

theorem sz_K (k : K) : sz k = 1 := by
  show limbCount k.lane.toNat = 1
  rw [limbs_of_lt k.lane.toNat_lt]

theorem sz_E (e : E) : sz e = 4 := by
  show (MachineValue.constructor 0 [encodeValue (e.limb 0), encodeValue (e.limb 1),
    encodeValue (e.limb 2)]).size = 4
  simp only [MachineValue.size, MachineValue.sizeList]
  rw [show (encodeValue (e.limb 0)).size = sz (e.limb 0) from rfl,
    show (encodeValue (e.limb 1)).size = sz (e.limb 1) from rfl,
    show (encodeValue (e.limb 2)).size = sz (e.limb 2) from rfl, sz_K, sz_K, sz_K]

theorem sz_UInt64 (w : UInt64) : sz w = 1 := by
  show limbCount w.toNat = 1
  rw [limbs_of_lt w.toNat_lt]

theorem sz_list_le {α R : Type} [MachineEncoding α] [MachineEncoding R] (norm : R → α)
    (h : ∀ r : R, sz (norm r) ≤ sz r) : ∀ rs : List R, sz (rs.map norm) ≤ sz rs
  | [] => le_rfl
  | r :: rs => by
    rw [List.map_cons, sz_cons, sz_cons]
    have := h r
    have := sz_list_le norm h rs
    omega

theorem sz_normE (r : RawE) : sz (normE r) ≤ sz r := by
  rw [sz_E, sz_rawE]
  have := one_le_limbs r.a; have := one_le_limbs r.b; have := one_le_limbs r.c
  omega

theorem sz_normK (n : ℕ) : sz (normK n) ≤ sz n := by
  rw [sz_K]; exact one_le_sz n

theorem sizeList_UInt64 : ∀ l : List UInt64, MachineValue.sizeList (l.map encodeValue) = l.length
  | [] => rfl
  | w :: l => by
    simp only [List.map_cons, MachineValue.sizeList, List.length_cons, sizeList_UInt64 l]
    rw [show (encodeValue w).size = sz w from rfl, sz_UInt64]
    omega

theorem sz_digest (d : Digest) : sz d = 5 := by
  show (MachineValue.array (d.toArray.map encodeValue)).size = 5
  simp only [MachineValue.size, Array.toList_map, sizeList_UInt64, Array.length_toList,
    Vector.size_toArray]

theorem sz_bitVec_le {w k : ℕ} (v : BitVec w) (hk : 1 ≤ k) (hw : w ≤ 64 * k) : sz v ≤ k := by
  rw [sz_bitVec, limbs_le_iff hk]
  have : 2 ^ w ≤ 2 ^ (64 * k) := Nat.pow_le_pow_right (by norm_num) hw
  have := v.isLt
  omega

/-! ## The parse never enlarges a value -/

theorem limbs_le_of_le {m n : ℕ} (h : m ≤ n) : limbCount m ≤ limbCount n := by
  rw [limbs_le_iff (one_le_limbs n)]
  have := (limbs_le_iff (n := n) (one_le_limbs n)).1 le_rfl
  omega

theorem shrink_K (v : MachineValue) (k : K) (h : decodeValue v = some k) : sz k ≤ v.size := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  rw [sz_K]
  exact one_le_limbs n

theorem shrink_UInt64 (v : MachineValue) (w : UInt64) (_h : decodeValue v = some w) :
    sz w ≤ v.size := by
  rw [sz_UInt64]; exact one_le_size v

theorem shrink_BitVec {w : ℕ} (v : MachineValue) (b : BitVec w) (h : decodeValue v = some b) :
    sz b ≤ v.size := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  subst h
  rw [sz_bitVec, BitVec.toNat_ofNat]
  exact limbs_le_of_le (Nat.mod_le _ _)

theorem shrink_E (v : MachineValue) (e : E) (h : decodeValue v = some e) : sz e ≤ v.size := by
  obtain ⟨r, rfl, -⟩ := raw_E v e h
  rw [sz_E, ← show sz r = (encodeValue r).size from rfl, sz_rawE]
  have := one_le_limbs r.a; have := one_le_limbs r.b; have := one_le_limbs r.c
  omega

theorem shrink_list {α : Type} [MachineDecoding α] [MachineEncoding α]
    (h : ∀ v (a : α), decodeValue v = some a → sz a ≤ v.size) :
    ∀ (v : MachineValue) (xs : List α), decodeValue v = some xs → sz xs ≤ v.size := by
  intro v xs hv
  change (MachineValue.toList? v).bind (·.mapM decodeValue) = some xs at hv
  rcases hl : MachineValue.toList? v with _ | vs
  · rw [hl] at hv; cases hv
  · rw [hl, Option.bind_some] at hv
    rw [Salted.eq_ofList_of_toList? hl]
    clear hl
    induction vs generalizing xs with
    | nil => simp at hv; subst hv; exact le_rfl
    | cons w ws ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hv
      obtain ⟨a, ha, ys, hys, rfl⟩ := hv
      have h1 := h w a ha
      have h2 := ih ys hys
      rw [sz_cons]
      show _ ≤ (MachineValue.constructor 1 [w, MachineValue.ofList ws]).size
      simp only [MachineValue.size, MachineValue.sizeList]
      omega

theorem length_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by simp at h; subst h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, zs, hzs, rfl⟩ := h
    simp [length_of_mapM f l zs hzs]

theorem shrink_Digest (v : MachineValue) (d : Digest) (h : decodeValue v = some d) :
    sz d ≤ v.size := by
  rw [sz_digest]
  rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
  · cases h
  · cases h
  · unfold decodeValue instMachineDecodingVector at h
    dsimp only at h
    split at h
    · next ys hm =>
      split at h
      · next hlen =>
        have hl : xs.toList.length = 4 := by
          rw [← hlen]; exact (length_of_mapM _ _ _ hm).symm
        have : ∀ l : List MachineValue, l.length ≤ MachineValue.sizeList l := by
          intro l
          induction l with
          | nil => exact le_rfl
          | cons x l ih => simp only [MachineValue.sizeList, List.length_cons]; have := one_le_size x; omega
        have := this xs.toList
        simp only [MachineValue.size]
        omega
      · simp at h
    · simp at h
  · cases h

theorem shrink_pair {α β : Type} [MachineDecoding α] [MachineEncoding α] [MachineDecoding β]
    [MachineEncoding β] (ha : ∀ v (a : α), decodeValue v = some a → sz a ≤ v.size)
    (hb : ∀ v (b : β), decodeValue v = some b → sz b ≤ v.size) (v : MachineValue) (p : α × β)
    (h : decodeValue v = some p) : sz p ≤ v.size := by
  unfold decodeValue instMachineDecodingProd at h
  dsimp only at h
  split at h
  · next a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [sz_pair]
    have := ha a x hx; have := hb b y hy
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

theorem shrink_xmssKey (v : MachineValue) (k : HashSig.PublicKey) (h : decodeValue v = some k) :
    sz k ≤ v.size := by
  unfold decodeValue instMachineDecodingPublicKey at h
  dsimp only at h
  split at h
  · next x y =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [sz_xmssKey, ← sz_bitVec, ← sz_bitVec]
    have := shrink_BitVec x p hp; have := shrink_BitVec y q hq
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

theorem shrink_sphincsKey (v : MachineValue) (k : Sphincs.PublicKey) (h : decodeValue v = some k) :
    sz k ≤ v.size := by
  unfold decodeValue instMachineDecodingPublicKey_1 at h
  dsimp only at h
  split at h
  · next x y =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [sz_sphincsKey, ← sz_bitVec, ← sz_bitVec]
    have := shrink_BitVec x p hp; have := shrink_BitVec y q hq
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

theorem shrink_statement (v : MachineValue) (st : NodeStatement) (h : decodeValue v = some st) :
    sz st ≤ v.size := by
  unfold decodeValue instMachineDecodingNodeStatement at h
  dsimp only at h
  split at h
  · next c d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cl, hc, dc, hd, rfl⟩ := h
    unfold decodeValue instMachineDecodingNodeClaims at hc
    dsimp only at hc
    split at hc
    · next x y z =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hc
      obtain ⟨xs, hx, ys, hy, dd, hdd, rfl⟩ := hc
      have h1 := shrink_list (shrink_pair shrink_xmssKey shrink_BitVec) x xs hx
      have h2 := shrink_list (shrink_pair shrink_sphincsKey shrink_BitVec) y ys hy
      have h3 := shrink_Digest z dd hdd
      unfold decodeValue instMachineDecodingBytecodeClaim at hd
      dsimp only at hd
      split at hd
      · next p w =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hd
        obtain ⟨ps, hps, e, he, rfl⟩ := hd
        have h4 := shrink_list shrink_E p ps hps
        have h5 := shrink_E w e he
        rw [sz_statement]
        simp only [MachineValue.size, MachineValue.sizeList]
        simp only [sz] at h1 h2 h3 h4 h5 ⊢
        omega
      · cases hd
    · cases hc
  · cases h

theorem shrink_opening (v : MachineValue) (o : Opening) (h : decodeValue v = some o) :
    sz o ≤ v.size := by
  unfold decodeValue instMachineDecodingOpening at h
  dsimp only at h
  split at h
  · next i l p =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, ks, hks, ds, hds, rfl⟩ := h
    rcases i with n' | _ | _ | _ <;> simp [decodeValue] at hn
    subst hn
    have h1 := shrink_list shrink_K l ks hks
    have h2 := shrink_list shrink_Digest p ds hds
    rw [sz_opening]
    simp only [MachineValue.size, MachineValue.sizeList]
    simp only [sz] at h1 h2 ⊢
    omega
  · cases h

theorem shrink_proof (v : MachineValue) (π : Proof) (h : decodeValue v = some π) :
    sz π ≤ v.size := by
  unfold decodeValue instMachineDecodingProof at h
  dsimp only at h
  split at h
  · next s o =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, os, hos, rfl⟩ := h
    have h1 := shrink_list shrink_E s st hst
    have h2 := shrink_list (shrink_list shrink_opening) o os hos
    rw [sz_proof]
    simp only [MachineValue.size, MachineValue.sizeList]
    simp only [sz] at h1 h2 ⊢
    omega
  · cases h

/-- **The root statement and proof are together smaller than the output** they are parsed from. -/
theorem sz_root_le (v : MachineValue) (o : TreeOutput) (h : decodeValue v = some o) :
    sz o.statement + sz o.proof ≤ v.size := by
  unfold decodeValue instMachineDecodingTreeOutput at h
  dsimp only at h
  split at h
  · next s c p l d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, k, -, π, hπ, L, hL, r, hr, rfl⟩ := h
    have h1 := shrink_statement s st hst
    have h2 := shrink_proof p π hπ
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

theorem sz_UInt8 (b : UInt8) : sz b = 1 := by
  show limbCount b.toNat = 1
  rw [limbs_of_lt (by have := b.toNat_lt; omega)]

/-- The list's normalization never enlarges it. -/
theorem sz_normList_le (r : List (List ℕ)) : sz (normList r) ≤ sz r :=
  sz_list_le normBytes (sz_list_le (fun n : ℕ ↦ n.toUInt64.toUInt8) fun n ↦ by
    rw [sz_UInt8]; exact one_le_sz n) r

/-! ## A statement's size -/

theorem sz_xmssClaim_le (c : LeanXmssClaim) : sz c ≤ 10 := by
  rw [sz_pair, sz_xmssKey, ← sz_bitVec, ← sz_bitVec]
  have := sz_bitVec_le (k := 2) c.1.root (by norm_num) (by decide)
  have := sz_bitVec_le (k := 2) c.1.parameter (by norm_num) (by norm_num)
  have := sz_bitVec_le (k := 4) c.2 (by norm_num) (by norm_num)
  omega

theorem sz_sphincsClaim_le (c : LeanSphincsClaim) : sz c ≤ 10 := by
  rw [sz_pair, sz_sphincsKey, ← sz_bitVec, ← sz_bitVec]
  have := sz_bitVec_le (k := 2) c.1.publicSeed (by norm_num) (by norm_num)
  have := sz_bitVec_le (k := 2) c.1.root (by norm_num) (by decide)
  have := sz_bitVec_le (k := 4) c.2 (by norm_num) (by norm_num)
  omega

theorem sz_list_le_mul {α : Type} [MachineEncoding α] (b : ℕ) (h : ∀ a : α, sz a ≤ b) :
    ∀ l : List α, sz l ≤ (b + 1) * l.length + 1
  | [] => by simp [sz]; rfl
  | a :: l => by
    rw [sz_cons, List.length_cons]
    have := h a
    have := sz_list_le_mul b h l
    nlinarith

theorem sz_list_ge {α : Type} [MachineEncoding α] (b : ℕ) (h : ∀ a : α, b ≤ sz a) :
    ∀ l : List α, (b + 1) * l.length ≤ sz l
  | [] => by simp
  | a :: l => by
    rw [sz_cons, List.length_cons]
    have := h a
    have := sz_list_ge b h l
    nlinarith

theorem five_le_sz_pair {α β : Type} [MachineEncoding α] [MachineEncoding β] (k : α) (m : β)
    (hk : 3 ≤ sz k) : 5 ≤ sz (k, m) := by
  rw [sz_pair]; have := one_le_sz m; omega

/-- **A statement's claims and point are small against its size**: `6` per claim and `5` per
coordinate. -/
theorem claims_mul_le_sz (s : NodeStatement) :
    6 * (s.claims.xmss.length + s.claims.sphincs.length) + 5 * s.deferredClaim.bytecodePoint.length
      ≤ sz s := by
  rw [sz_statement]
  have h1 := sz_list_ge 5 (fun c : LeanXmssClaim ↦ five_le_sz_pair c.1 c.2 (by
    rw [sz_xmssKey]; have := one_le_limbs c.1.root.toNat; have := one_le_limbs c.1.parameter.toNat
    omega)) s.claims.xmss
  have h2 := sz_list_ge 5 (fun c : LeanSphincsClaim ↦ five_le_sz_pair c.1 c.2 (by
    rw [sz_sphincsKey]; have := one_le_limbs c.1.publicSeed.toNat
    have := one_le_limbs c.1.root.toNat; omega)) s.claims.sphincs
  have h3 := sz_list_ge 4 (fun e : E ↦ (sz_E e).ge) s.deferredClaim.bytecodePoint
  omega

/-- **A statement's size**: at most `11` a signature claim, `5` a coordinate of its point, and
`15`. -/
theorem sz_statement_le (s : NodeStatement) :
    sz s ≤ 11 * (s.claims.xmss.length + s.claims.sphincs.length) +
      5 * s.deferredClaim.bytecodePoint.length + 15 := by
  rw [sz_statement, sz_digest, sz_E]
  have := sz_list_le_mul 10 sz_xmssClaim_le s.claims.xmss
  have := sz_list_le_mul 10 sz_sphincsClaim_le s.claims.sphincs
  have := sz_list_le_mul 4 (fun e ↦ (sz_E e).le) s.deferredClaim.bytecodePoint
  omega

end

end Recursion.ErasureTree

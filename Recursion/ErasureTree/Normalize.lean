/-
  Recursion.ErasureTree.Normalize

  The adversary's output parsed into its canonical encoding, compiled.
-/

module

public import Recursion.ErasureTree.Digest
public import Recursion.Salted.Decode

/-!
# The adversary's output, normalized

A tree output's parse (`decodeValue`) reads a number as a word of `K`, a byte, a word of `64` bits
or a bit vector modulo its width, so a value that parses as `o` need not be `o`'s encoding. The
raw types below have the parse's shapes with every such number left as it is (`RawE`, `RawKey`,
`RawStatement`, `RawProof`, `RawOutput`, encoded by their constructors); a value that parses as a
tree output is the encoding of a raw output (`raw_of_decode`), and the normalization of that raw
output (`normOutput`, the numbers reduced as the parse reduces them) is the parsed output
(`normOutput_raw`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node

public section

/-! ## The raw types -/

/-- A word of `E` with its three limbs as numbers. -/
structure RawE where
  /-- Limb `0`. -/
  a : ℕ
  /-- Limb `1`. -/
  b : ℕ
  /-- Limb `2`. -/
  c : ℕ

/-- A public key of two bit vectors, as numbers. -/
structure RawKey where
  /-- The first field. -/
  x : ℕ
  /-- The second field. -/
  y : ℕ

/-- A statement's claims, their numbers as they are. -/
structure RawClaims where
  /-- The leanXMSS claims. -/
  xmss : List (RawKey × ℕ)
  /-- The leanSPHINCS claims. -/
  sphincs : List (RawKey × ℕ)
  /-- The DA digest's words. -/
  da : Array ℕ

/-- A deferred claim, its words as they are. -/
structure RawDeferred where
  /-- The point. -/
  point : List RawE
  /-- The value. -/
  value : RawE

/-- A statement, its numbers as they are. -/
structure RawStatement where
  /-- The claims. -/
  claims : RawClaims
  /-- The deferred claim. -/
  deferred : RawDeferred

/-- An opening, its numbers as they are. -/
structure RawOpening where
  /-- The position. -/
  leafIndex : ℕ
  /-- The leaf's words. -/
  leaf : List ℕ
  /-- The siblings' words. -/
  path : List (Array ℕ)

/-- A proof, its numbers as they are. -/
structure RawProof where
  /-- The stream. -/
  stream : List RawE
  /-- The openings. -/
  openings : List (List RawOpening)

/-- A tree output, its numbers as they are. -/
structure RawOutput where
  /-- The root statement. -/
  statement : RawStatement
  /-- The root statement's node count. -/
  nodeCount : ℕ
  /-- The root proof. -/
  proof : RawProof
  /-- The listed inputs' bytes. -/
  list : List (List ℕ)
  /-- The DA root's words. -/
  daRoot : Option (Array ℕ)

cost_enc RawE
cost_enc RawKey
cost_enc RawClaims
cost_enc RawDeferred
cost_enc RawStatement
cost_enc RawOpening
cost_enc RawProof
cost_enc RawOutput

/-! ## The normalization -/

/-- A word of `K` from a number, modulo `2^64`. -/
@[expose] def normK (n : ℕ) : K := K.ofLane n.toUInt64

/-- A word of `E` from its limbs, each modulo `2^64`. -/
@[expose] def normE (r : RawE) : E := E.ofLimbs (normK r.a) (normK r.b) (normK r.c)

/-- A digest from its words' numbers, each modulo `2^64`. -/
@[expose] def normDigest (r : Array ℕ) : Digest := Vector.ofFn fun i : Fin 4 ↦ (r.getD i.val 0).toUInt64

/-- A leanXMSS claim. -/
@[expose] def normXmss (r : RawKey × ℕ) : LeanXmssClaim :=
  (⟨BitVec.ofNat _ r.1.x, BitVec.ofNat _ r.1.y⟩, BitVec.ofNat _ r.2)

/-- A leanSPHINCS claim. -/
@[expose] def normSphincs (r : RawKey × ℕ) : LeanSphincsClaim :=
  (⟨BitVec.ofNat _ r.1.x, BitVec.ofNat _ r.1.y⟩, BitVec.ofNat _ r.2)

/-- A statement. -/
@[expose] def normStatement (r : RawStatement) : NodeStatement :=
  ⟨⟨r.claims.xmss.map normXmss, r.claims.sphincs.map normSphincs, normDigest r.claims.da⟩,
    ⟨r.deferred.point.map normE, normE r.deferred.value⟩⟩

/-- An opening. -/
@[expose] def normOpening (r : RawOpening) : Opening :=
  ⟨r.leafIndex, r.leaf.map normK, r.path.map normDigest⟩

/-- A proof. -/
@[expose] def normProof (r : RawProof) : Proof :=
  ⟨r.stream.map normE, r.openings.map fun phase ↦ phase.map normOpening⟩

/-- A listed input's bytes, each modulo `256`. -/
@[expose] def normBytes (r : List ℕ) : Bytes := r.map fun n ↦ n.toUInt64.toUInt8

/-- **The listed inputs.** -/
@[expose] def normList (r : List (List ℕ)) : List Bytes := r.map normBytes

cost_compile normKC := normK
cost_compile normEC := normE
cost_compile normDigestC := normDigest
cost_compile normXmssC := normXmss
cost_compile normSphincsC := normSphincs
cost_compile normStatementC := normStatement
cost_compile normOpeningC := normOpening
cost_compile normProofC := normProof
cost_compile normBytesC := normBytes
cost_compile normListC := normList

/-! ## A value that parses is a raw value's encoding -/

theorem encode_list {α : Type} [MachineEncoding α] (l : List α) :
    encodeValue l = MachineValue.ofList (l.map encodeValue) := rfl

/-- A list that parses, each element the encoding of a raw value that normalizes to it. -/
theorem raw_list {α R : Type} [MachineDecoding α] [MachineEncoding R] (norm : R → α)
    (h : ∀ v (a : α), decodeValue v = some a → ∃ r : R, v = encodeValue r ∧ norm r = a) :
    ∀ (v : MachineValue) (xs : List α), decodeValue v = some xs →
      ∃ rs : List R, v = encodeValue rs ∧ rs.map norm = xs := by
  intro v xs hv
  change (MachineValue.toList? v).bind (·.mapM decodeValue) = some xs at hv
  rcases hl : MachineValue.toList? v with _ | vs
  · rw [hl] at hv; cases hv
  · rw [hl, Option.bind_some] at hv
    have hof := Salted.eq_ofList_of_toList? hl
    subst hof
    clear hl
    induction vs generalizing xs with
    | nil => exact ⟨[], rfl, by simpa using hv.symm⟩
    | cons w ws ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hv
      obtain ⟨a, ha, ys, hys, rfl⟩ := hv
      obtain ⟨r, rfl, hr⟩ := h w a ha
      obtain ⟨rs, hrs, hmap⟩ := ih ys hys
      refine ⟨r :: rs, ?_, by simp [hr, hmap]⟩
      show MachineValue.ofList (encodeValue r :: ws) = _
      rw [MachineValue.ofList, hrs]
      rfl


/-! ## Each part -/

theorem raw_K (v : MachineValue) (k : K) (h : decodeValue v = some k) :
    ∃ n : ℕ, v = encodeValue n ∧ normK n = k := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  exact ⟨n, rfl, h⟩

theorem raw_E (v : MachineValue) (e : E) (h : decodeValue v = some e) :
    ∃ r : RawE, v = encodeValue r ∧ normE r = e := by
  change decodeExtensionElement v = some e at h
  unfold decodeExtensionElement at h
  split at h
  · next a b c =>
    simp only [Option.some.injEq] at h
    exact ⟨⟨a, b, c⟩, rfl, h⟩
  · cases h

theorem raw_UInt64 (v : MachineValue) (w : UInt64) (h : decodeValue v = some w) :
    ∃ n : ℕ, v = encodeValue n ∧ n.toUInt64 = w := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  exact ⟨n, rfl, h⟩

theorem raw_BitVec {w : ℕ} (v : MachineValue) (b : BitVec w) (h : decodeValue v = some b) :
    ∃ n : ℕ, v = encodeValue n ∧ BitVec.ofNat w n = b := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  exact ⟨n, rfl, h⟩

theorem raw_UInt8 (v : MachineValue) (b : UInt8) (h : decodeValue v = some b) :
    ∃ n : ℕ, v = encodeValue n ∧ n.toUInt64.toUInt8 = b := by
  rcases v with n | _ | _ | _ <;> simp [decodeValue] at h
  refine ⟨n, rfl, ?_⟩
  rw [← h]
  apply UInt8.toNat.inj
  simp [Nat.toUInt64_eq]

theorem raw_Digest (v : MachineValue) (d : Digest) (h : decodeValue v = some d) :
    ∃ r : Array ℕ, v = encodeValue r ∧ normDigest r = d := by
  rcases v with n | ⟨t, fs⟩ | xs | ⟨f, us⟩
  · cases h
  · cases h
  · unfold decodeValue instMachineDecodingVector at h
    dsimp only at h
    split at h
    · next ys hm =>
      split at h
      · next hlen =>
        simp only [Option.some.injEq] at h
        subst h
        have key : ∀ (l : List MachineValue) (ys : List UInt64), l.mapM decodeValue = some ys →
            ∃ ns : List ℕ, l = ns.map encodeValue ∧ ns.map Nat.toUInt64 = ys := by
          intro l
          induction l with
          | nil => intro ys h; simp at h; exact ⟨[], rfl, by simp [h]⟩
          | cons w l ih =>
            intro ys h
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at h
            obtain ⟨a, ha, zs, hzs, rfl⟩ := h
            obtain ⟨n, rfl, hn⟩ := raw_UInt64 w a ha
            obtain ⟨ns, rfl, hns⟩ := ih zs hzs
            exact ⟨n :: ns, rfl, by simp [hn, hns]⟩
        obtain ⟨ns, hns, hmap⟩ := key _ _ hm
        have hlen' : ns.length = 4 := by rw [← hlen, ← hmap, List.length_map]
        refine ⟨ns.toArray, ?_, ?_⟩
        · show MachineValue.array xs = MachineValue.array (ns.toArray.map encodeValue)
          congr 1
          apply Array.ext'
          simp [hns]
        · apply Vector.ext
          intro i hi
          simp only [normDigest, Vector.getElem_ofFn, Vector.getElem_mk]
          rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [← hmap, List.getElem_toArray, List.getElem_map]
      · simp at h
    · simp at h
  · cases h

theorem raw_xmss (v : MachineValue) (c : LeanXmssClaim) (h : decodeValue v = some c) :
    ∃ r : RawKey × ℕ, v = encodeValue r ∧ normXmss r = c := by
  unfold decodeValue instMachineDecodingProd at h
  dsimp only at h
  split at h
  · next a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, m, hm, rfl⟩ := h
    unfold decodeValue instMachineDecodingPublicKey at hk
    dsimp only at hk
    split at hk
    · next x y =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hk
      obtain ⟨p, hp, q, hq, rfl⟩ := hk
      obtain ⟨n1, rfl, rfl⟩ := raw_BitVec x p hp
      obtain ⟨n2, rfl, rfl⟩ := raw_BitVec y q hq
      obtain ⟨n3, rfl, rfl⟩ := raw_BitVec b m hm
      exact ⟨(⟨n1, n2⟩, n3), rfl, rfl⟩
    · cases hk
  · cases h

theorem raw_sphincs (v : MachineValue) (c : LeanSphincsClaim) (h : decodeValue v = some c) :
    ∃ r : RawKey × ℕ, v = encodeValue r ∧ normSphincs r = c := by
  unfold decodeValue instMachineDecodingProd at h
  dsimp only at h
  split at h
  · next a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, m, hm, rfl⟩ := h
    unfold decodeValue instMachineDecodingPublicKey_1 at hk
    dsimp only at hk
    split at hk
    · next x y =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hk
      obtain ⟨p, hp, q, hq, rfl⟩ := hk
      obtain ⟨n1, rfl, rfl⟩ := raw_BitVec x p hp
      obtain ⟨n2, rfl, rfl⟩ := raw_BitVec y q hq
      obtain ⟨n3, rfl, rfl⟩ := raw_BitVec b m hm
      exact ⟨(⟨n1, n2⟩, n3), rfl, rfl⟩
    · cases hk
  · cases h

theorem raw_statement (v : MachineValue) (st : NodeStatement) (h : decodeValue v = some st) :
    ∃ r : RawStatement, v = encodeValue r ∧ normStatement r = st := by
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
      obtain ⟨rx, rfl, hrx⟩ := raw_list normXmss raw_xmss x xs hx
      obtain ⟨ry, rfl, hry⟩ := raw_list normSphincs raw_sphincs y ys hy
      obtain ⟨rz, rfl, hrz⟩ := raw_Digest z dd hdd
      unfold decodeValue instMachineDecodingBytecodeClaim at hd
      dsimp only at hd
      split at hd
      · next p w =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hd
        obtain ⟨ps, hps, e, he, rfl⟩ := hd
        obtain ⟨rp, rfl, hrp⟩ := raw_list normE raw_E p ps hps
        obtain ⟨re, rfl, hre⟩ := raw_E w e he
        exact ⟨⟨⟨rx, ry, rz⟩, ⟨rp, re⟩⟩, rfl, by simp [normStatement, hrx, hry, hrz, hrp, hre]⟩
      · cases hd
    · cases hc
  · cases h

theorem raw_opening (v : MachineValue) (o : Opening) (h : decodeValue v = some o) :
    ∃ r : RawOpening, v = encodeValue r ∧ normOpening r = o := by
  unfold decodeValue instMachineDecodingOpening at h
  dsimp only at h
  split at h
  · next i l p =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, ks, hks, ds, hds, rfl⟩ := h
    rcases i with n' | _ | _ | _ <;> simp [decodeValue] at hn
    subst hn
    obtain ⟨rl, rfl, hrl⟩ := raw_list normK raw_K l ks hks
    obtain ⟨rp, rfl, hrp⟩ := raw_list normDigest raw_Digest p ds hds
    exact ⟨⟨n', rl, rp⟩, rfl, by simp [normOpening, hrl, hrp]⟩
  · cases h

theorem raw_proof (v : MachineValue) (π : Proof) (h : decodeValue v = some π) :
    ∃ r : RawProof, v = encodeValue r ∧ normProof r = π := by
  unfold decodeValue instMachineDecodingProof at h
  dsimp only at h
  split at h
  · next s o =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, os, hos, rfl⟩ := h
    obtain ⟨rs, rfl, hrs⟩ := raw_list normE raw_E s st hst
    obtain ⟨ro, rfl, hro⟩ := raw_list (fun phase : List RawOpening ↦ phase.map normOpening)
      (raw_list normOpening raw_opening) o os hos
    exact ⟨⟨rs, ro⟩, rfl, by simp [normProof, hrs, hro]⟩
  · cases h

theorem raw_bytes (v : MachineValue) (b : Bytes) (h : decodeValue v = some b) :
    ∃ r : List ℕ, v = encodeValue r ∧ normBytes r = b :=
  raw_list (fun n : ℕ ↦ n.toUInt64.toUInt8) raw_UInt8 v b h

/-- **A value that parses as a tree output is a raw output's encoding**, and the raw output's
statement, node count, proof and list normalize to the parsed output's. -/
theorem raw_of_decode (v : MachineValue) (o : TreeOutput) (h : decodeValue v = some o) :
    ∃ r : RawOutput, v = encodeValue r ∧ normStatement r.statement = o.statement ∧
      r.nodeCount = o.nodeCount ∧ normProof r.proof = o.proof ∧ normList r.list = o.list := by
  unfold decodeValue instMachineDecodingTreeOutput at h
  dsimp only at h
  split at h
  · next s c p l d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, k, hk, π, hπ, L, hL, r, hr, rfl⟩ := h
    have hc : c = encodeValue k := by
      cases c with
      | nat m =>
        have : m = k := Option.some.inj hk
        subst this
        rfl
      | constructor _ _ => cases hk
      | array _ => cases hk
      | closure _ _ => cases hk
    obtain ⟨rs, rfl, hrs⟩ := raw_statement s st hst
    obtain ⟨rp, rfl, hrp⟩ := raw_proof p π hπ
    obtain ⟨rl, rfl, hrl⟩ := raw_list normBytes raw_bytes l L hL
    have hd : ∃ rd : Option (Array ℕ), d = encodeValue rd := by
      unfold decodeValue instMachineDecodingOption at hr
      dsimp only at hr
      split at hr
      · exact ⟨none, rfl⟩
      · next a =>
        simp only [Option.map_eq_some_iff] at hr
        obtain ⟨dg, hdg, -⟩ := hr
        obtain ⟨ra, rfl, -⟩ := raw_Digest a dg hdg
        exact ⟨some ra, rfl⟩
      · cases hr
    obtain ⟨rd, rfl⟩ := hd
    subst hc
    exact ⟨⟨rs, k, rp, rl, rd⟩, rfl, hrs, rfl, hrp, hrl⟩
  · cases h

end

end Recursion.ErasureTree

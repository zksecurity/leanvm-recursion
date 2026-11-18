/-
  Recursion.TreeProgram.Digest

  The statement digest, the listed evaluations and the deployed seed, compiled.
-/

module

public import Recursion.TreeProgram.Keccak
public import RecursionStatement.Cost
import all Statement.LeanVmVerifier

/-!
# The statement digest, the listed evaluations and the seed, compiled

Each restates a definition of the statement by structural recursion and Keccak-256 by blocks
(`keccakBytes`), so that its price is linear in the data and reads no length:

* `statementDigestOf seed s = statementDigest seed s` (`statementDigestOf_eq`): the claims' bytes
  (`natBytes`, `littleEndianBytes_eq`), the claim lists' preimages, the deferred cells padded to
  an even count (`deferredBytes_eq`), the preimage (`statementBytes_eq`), each list's digest and the
  statement's by `keccakBytes`; `nodeInputOf seed s`, its public input (`nodeInputOf_eq`);
* `listedEvaluationsOf L = listedEvaluations L` (`listedEvaluationsOf_eq`): each listed input of at
  most `512` bytes (`lengthLe`, at most `513` bytes read) with its Keccak-256 digest;
* `seedOf prog = deployedSeed prog` (`seedOf_eq`): Keccak-256 of the version tag and the bytecode's
  words.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

public section

/-! ## Bytes -/

/-- The `n` little-endian bytes of `x`. -/
@[expose] def natBytes : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, x => (x &&& 255).toUInt64.toUInt8 :: natBytes n (x >>> 8)

theorem natBytes_eq_ofFn : ∀ (n x : ℕ),
    natBytes n x = List.ofFn fun i : Fin n ↦ ((x >>> (8 * i.val)) &&& 255).toUInt64.toUInt8
  | 0, _ => rfl
  | n + 1, x => by
    rw [natBytes, List.ofFn_succ, natBytes_eq_ofFn n (x >>> 8)]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero, Fin.val_succ, List.cons.injEq,
      true_and]
    congr 1
    funext i
    rw [show 8 * (i.val + 1) = 8 + 8 * i.val by ring, Nat.shiftRight_add]

theorem byte_eq (v : ℕ) (s : ℕ) {w : ℕ} (b : BitVec w) (hb : b.toNat = v) :
    UInt8.ofBitVec (b.extractLsb' s 8) = ((v >>> s) &&& 255).toUInt64.toUInt8 := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, hb, UInt64.toNat_toUInt8,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', show (255 : ℕ) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have : (v >>> s) % 2 ^ 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_mod]

/-- **A bit vector's little-endian bytes are its number's.** -/
theorem littleEndianBytes_eq (n : ℕ) (v : BitVec (8 * n)) :
    HashSig.littleEndianBytes n v = natBytes n v.toNat := by
  rw [HashSig.littleEndianBytes, natBytes_eq_ofFn]
  congr 1
  funext i
  exact byte_eq _ _ v rfl

/-- A leanXMSS claim's `64` bytes. -/
@[expose] def xmssClaimBytes (c : LeanXmssClaim) : List UInt8 :=
  natBytes 16 c.1.root.toNat ++ natBytes 16 c.1.parameter.toNat ++ natBytes 32 c.2.toNat

/-- A leanSPHINCS claim's `64` bytes. -/
@[expose] def sphincsClaimBytes (c : LeanSphincsClaim) : List UInt8 :=
  natBytes 16 c.1.publicSeed.toNat ++ natBytes 16 c.1.root.toNat ++ natBytes 32 c.2.toNat

theorem xmssClaimBytes_eq (c : LeanXmssClaim) : xmssClaimBytes c = claimBytes xmssPublicKeyBytes c := by
  unfold xmssClaimBytes claimBytes xmssPublicKeyBytes
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (littleEndianBytes_eq 16 c.1.root).symm
    (littleEndianBytes_eq 16 c.1.parameter).symm) (littleEndianBytes_eq 32 c.2).symm

theorem sphincsClaimBytes_eq (c : LeanSphincsClaim) :
    sphincsClaimBytes c = claimBytes Sphincs.PublicKey.toBytes c := by
  unfold sphincsClaimBytes claimBytes Sphincs.PublicKey.toBytes
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (littleEndianBytes_eq 16 c.1.publicSeed).symm
    (littleEndianBytes_eq 16 c.1.root).symm) (littleEndianBytes_eq 32 c.2).symm

/-- The bytes a list of leanXMSS claims' digest hashes. -/
@[expose] def xmssListBytes : List LeanXmssClaim → List UInt8
  | [] => []
  | c :: cs => xmssClaimBytes c ++ xmssListBytes cs

/-- The bytes a list of leanSPHINCS claims' digest hashes. -/
@[expose] def sphincsListBytes : List LeanSphincsClaim → List UInt8
  | [] => []
  | c :: cs => sphincsClaimBytes c ++ sphincsListBytes cs

theorem xmssListBytes_eq : ∀ cs : List LeanXmssClaim,
    xmssListBytes cs = claimListPreimage xmssPublicKeyBytes cs
  | [] => rfl
  | c :: cs => by
    rw [xmssListBytes, claimListPreimage, List.flatMap_cons, xmssClaimBytes_eq, xmssListBytes_eq cs,
      claimListPreimage]

theorem sphincsListBytes_eq : ∀ cs : List LeanSphincsClaim,
    sphincsListBytes cs = claimListPreimage Sphincs.PublicKey.toBytes cs
  | [] => rfl
  | c :: cs => by
    rw [sphincsListBytes, claimListPreimage, List.flatMap_cons, sphincsClaimBytes_eq,
      sphincsListBytes_eq cs, claimListPreimage]

/-- The bytes of a list of words of `E`. -/
@[expose] def cellsBytes : List E → List UInt8
  | [] => []
  | x :: xs => E.toBytes x ++ cellsBytes xs

/-- Whether a list has an odd number of elements. -/
@[expose] def oddLength {α : Type} : List α → Bool
  | [] => false
  | _ :: l => !oddLength l

theorem oddLength_eq {α : Type} : ∀ l : List α, oddLength l = decide (l.length % 2 = 1)
  | [] => rfl
  | _ :: l => by
    rw [oddLength, oddLength_eq l, List.length_cons]
    by_cases h : l.length % 2 = 1
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq, decide_eq_false_iff_not]; omega
    · simp only [h, decide_false, Bool.not_false, Bool.true_eq, decide_eq_true_eq]; omega

theorem cellsBytes_eq : ∀ xs : List E, cellsBytes xs = xs.flatMap E.toBytes
  | [] => rfl
  | x :: xs => by rw [cellsBytes, List.flatMap_cons, cellsBytes_eq xs]

/-- The bytes of a deferred claim's cells, padded with a zero cell to an even count. -/
@[expose] def deferredBytes (claim : DeferredClaim) : List UInt8 :=
  cellsBytes claim.cells ++ if oddLength claim.cells then E.toBytes 0 else []

theorem deferredBytes_eq (claim : DeferredClaim) :
    deferredBytes claim = (paddedDeferredClaimCells claim).flatMap E.toBytes := by
  unfold deferredBytes paddedDeferredClaimCells
  rw [oddLength_eq, List.flatMap_append, cellsBytes_eq]
  by_cases h : claim.cells.length % 2 = 1 <;> simp [h]

/-! ## The statement digest -/

/-- **The bytes a statement's digest hashes**: the seed, the claim lists' digests, the DA digest,
the padded deferred cells. -/
@[expose] def statementBytes (seed : Digest) (s : NodeStatement) : List UInt8 :=
  digestBytes seed ++ digestBytes (keccakBytes (xmssListBytes s.claims.xmss)) ++
    digestBytes (keccakBytes (sphincsListBytes s.claims.sphincs)) ++ digestBytes s.claims.daDigest ++
    deferredBytes s.deferredClaim

theorem statementBytes_eq (seed : Digest) (s : NodeStatement) :
    statementBytes seed s = statementPreimage seed s := by
  unfold statementBytes statementPreimage claimListDigest
  rw [keccakBytes_eq, keccakBytes_eq, xmssListBytes_eq, sphincsListBytes_eq, deferredBytes_eq]

/-- **A statement's digest**, by blocks. -/
@[expose] def statementDigestOf (seed : Digest) (s : NodeStatement) : Digest :=
  keccakBytes (statementBytes seed s)

theorem statementDigestOf_eq (seed : Digest) (s : NodeStatement) :
    statementDigestOf seed s = statementDigest seed s := by
  rw [statementDigestOf, statementBytes_eq, keccakBytes_eq, statementDigest]

/-- A digest as a public input, its four words the lanes. -/
@[expose] def publicInputOf (d : Digest) : PublicInput := ⟨fun i ↦ K.ofLane d[i.val]⟩

theorem publicInputOf_eq (d : Digest) : publicInputOf d = PublicInput.ofDigest d := by
  unfold publicInputOf PublicInput.ofDigest
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl

/-- **A node's public input**: its statement's digest under `seed`. -/
@[expose] def nodeInputOf (seed : Digest) (s : NodeStatement) : PublicInput :=
  publicInputOf (statementDigestOf seed s)

theorem nodeInputOf_eq (s : NodeStatement) : nodeInputOf guestSeed s = nodeInput s := by
  rw [nodeInputOf, statementDigestOf_eq, publicInputOf_eq, nodeInput]

/-! ## The listed evaluations -/

/-- **The listed evaluations**: each listed input of at most `512` bytes with its digest. -/
@[expose] def listedEvaluationsOf : List Bytes → List (Bytes × Digest)
  | [] => []
  | x :: L => if lengthLe 512 x then (x, keccakBytes x) :: listedEvaluationsOf L
    else listedEvaluationsOf L

theorem listedEvaluationsOf_eq_of_subset (L : List Bytes) : ∀ M : List Bytes, (∀ x ∈ M, x ∈ L) →
    (M.filter fun x ↦ decide (x.length ≤ 512)).filterMap
        (fun x ↦ (listedAnswers keccakAnswers L x).map (x, ·)) = listedEvaluationsOf M
  | [], _ => rfl
  | x :: M, h => by
    have hM := listedEvaluationsOf_eq_of_subset L M fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx : listedAnswers keccakAnswers L x = some (keccak256 x) := by
      simp [listedAnswers, keccakAnswers, h x List.mem_cons_self]
    rw [listedEvaluationsOf, lengthLe_eq, List.filter_cons]
    by_cases hl : x.length ≤ 512
    · simp only [hl, decide_true, ↓reduceIte, List.filterMap_cons, hx, Option.map_some, hM,
        keccakBytes_eq]
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, hM]

/-- **The listed evaluations, by blocks, are `listedEvaluations`.** -/
theorem listedEvaluationsOf_eq (L : List Bytes) : listedEvaluationsOf L = listedEvaluations L := by
  rw [listedEvaluations, Extraction.Fast.shortEvaluations, Extraction.answerPairs,
    listedEvaluationsOf_eq_of_subset L L fun _ h ↦ h]

/-! ## The seed -/

/-- The version tag's bytes, `leanvm-v1`. -/
@[expose] def versionTagBytes : List UInt8 := [0x6c, 0x65, 0x61, 0x6e, 0x76, 0x6d, 0x2d, 0x76, 0x31]

theorem versionTag_eq : versionTag = versionTagBytes := by
  rw [versionTag, show "leanvm-v1" = String.ofList ['l', 'e', 'a', 'n', 'v', 'm', '-', 'v', '1'] from rfl,
    String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  decide +kernel

/-- The bytes of a list of words of `K`. -/
@[expose] def wordsBytes : List K → List UInt8
  | [] => []
  | a :: l => K.toBytes a ++ wordsBytes l

theorem wordsBytes_eq : ∀ l : List K, wordsBytes l = l.flatMap K.toBytes
  | [] => rfl
  | a :: l => by rw [wordsBytes, List.flatMap_cons, wordsBytes_eq l]

/-- **The seed of a program's digests**: Keccak-256 of the version tag and its bytecode's words. -/
@[expose] def seedOf (prog : LeanIsaProgram) : Digest :=
  keccakBytes (versionTagBytes ++ wordsBytes (bytecodeWords prog))

theorem seedOf_eq (prog : LeanIsaProgram) : seedOf prog = deployedSeed prog := by
  rw [seedOf, keccakBytes_eq, wordsBytes_eq, ← versionTag_eq]
  rfl

cost_compile natBytesC measure fun n _ ↦ n := natBytes
cost_compile xmssClaimBytesC := xmssClaimBytes
cost_compile sphincsClaimBytesC := sphincsClaimBytes
cost_compile xmssListBytesC measure fun l ↦ l.length := xmssListBytes
cost_compile sphincsListBytesC measure fun l ↦ l.length := sphincsListBytes
cost_compile cellsBytesC measure fun l ↦ l.length := cellsBytes
cost_compile oddLengthC measure fun _ l ↦ l.length := @oddLength
cost_compile deferredBytesC := deferredBytes
cost_compile statementBytesC := statementBytes
cost_compile statementDigestOfC := statementDigestOf
cost_compile nodeInputOfC := nodeInputOf
cost_compile listedEvaluationsOfC measure fun l ↦ l.length := listedEvaluationsOf
cost_compile wordsBytesC measure fun l ↦ l.length := wordsBytes
cost_compile seedOfC := seedOf

end

end Recursion.TreeProgram

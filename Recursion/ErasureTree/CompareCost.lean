/-
  Recursion.ErasureTree.CompareCost

  The price of the node table's comparisons, in the sizes of the encodings compared.
-/

module

public import Recursion.ErasureTree.Setup
public import Recursion.ErasureTree.KeyedCost

/-!
# The price of the comparisons

Each comparison costs at most a constant times the sizes (`MachineValue.size`) of the two
encodings it compares: a list's comparison stops at the first difference or the shorter list's
end, a number's costs its limbs, and every encoding has size at least `1`.

* `listEqByC_cost`: elements within `c` times their sizes, lists within `c + 15` times theirs;
* **`statementEqC_cost`**, **`proofEqC_cost`**: within `1000` times the sizes;
* **`holdsC_cost`**: the table's test, within `1000` times the sizes of the statement, the proof
  and every entry's statement and proof, and `20` an entry.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node

public section

/-- The size of an encoding. -/
abbrev sz {α : Type} [MachineEncoding α] (a : α) : ℕ := (encodeValue a).size

theorem one_le_size : ∀ v : MachineValue, 1 ≤ v.size
  | .nat n => by simp [MachineValue.size, one_le_limbs]
  | .constructor _ _ => by simp [MachineValue.size]
  | .array _ => by simp [MachineValue.size]
  | .closure _ _ => by simp [MachineValue.size]

theorem one_le_sz {α : Type} [MachineEncoding α] (a : α) : 1 ≤ sz a := one_le_size _

theorem sz_cons {α : Type} [MachineEncoding α] (a : α) (l : List α) :
    sz (a :: l) = sz a + sz l + 1 := by
  show (MachineValue.constructor 1 [encodeValue a, encodeValue l]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

theorem sz_pair {α β : Type} [MachineEncoding α] [MachineEncoding β] (a : α) (b : β) :
    sz (a, b) = sz a + sz b + 1 := by
  show (MachineValue.constructor 0 [encodeValue a, encodeValue b]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

variable (P : MachineProgram)

/-- **A list comparison**, elements compared within `c` times their sizes: within `c + 15` times
the lists' sizes and `3`. -/
theorem listEqByC_cost (hP : Includes P listEqByC.costDeps) {α : Type} [MachineEncoding α]
    (f : α → α → Bool) (fVal : MachineValue)
    (hf : ∀ a b, RunsApp P fVal [encodeValue a, encodeValue b] (encodeValue (f a b))) (c : ℕ)
    (hc : ∀ a b : α, appCost P fVal [encodeValue a, encodeValue b] ≤ c * (sz a + sz b)) :
    ∀ l m : List α, machineCost P listEqByC.costIdx [fVal, encodeValue l, encodeValue m] ≤
      (c + 15) * (sz l + sz m) + 3
  | [], [] => by
    rw [listEqByC.costEq P hP f fVal hf]
    have := one_le_sz ([] : List α)
    simp only
    nlinarith
  | [], b :: m => by
    rw [listEqByC.costEq P hP f fVal hf]
    have := one_le_sz (b :: m)
    simp only
    nlinarith
  | a :: l, [] => by
    rw [listEqByC.costEq P hP f fVal hf]
    have := one_le_sz (a :: l)
    simp only
    nlinarith
  | a :: l, b :: m => by
    rw [listEqByC.costEq P hP f fVal hf]
    have h1 := hc a b
    have h2 := listEqByC_cost hP f fVal hf c hc l m
    rw [sz_cons, sz_cons]
    simp only
    split <;> nlinarith


theorem length_le_sz {α : Type} [MachineEncoding α] : ∀ l : List α, l.length ≤ sz l
  | [] => by simp
  | a :: l => by rw [sz_cons, List.length_cons]; have := length_le_sz l; omega

/-- Words of `E` compared (`beq.c1166`): `15` per size of the first and `7`. -/
theorem beqE_cost (hP : Includes P Auto.List.beq.c1167.costDeps) :
    ∀ l m : List E, machineCost P Auto.List.beq.c1167.costIdx [encodeValue l, encodeValue m] ≤
      15 * sz l + 7
  | [], m => by rw [Auto.List.beq.c1167.costEq_nil P hP]; cases m <;> simp
  | a :: l, m => by
    rw [Auto.List.beq.c1167.costEq_cons P hP, sz_cons]
    have := one_le_sz a
    cases m with
    | nil => simp only; omega
    | cons b m =>
      have := beqE_cost hP l m
      simp only
      split_ifs <;> omega

/-- Words of `64` bits compared (`beq.c1160`): `15` an element of the first and `7`. -/
theorem beqU64_cost (hP : Includes P Auto.List.beq.c1161.costDeps) :
    ∀ l m : List UInt64, machineCost P Auto.List.beq.c1161.costIdx [encodeValue l, encodeValue m] ≤
      15 * l.length + 7
  | [], m => by rw [Auto.List.beq.c1161.costEq_nil P hP]; cases m <;> simp
  | a :: l, m => by
    rw [Auto.List.beq.c1161.costEq_cons P hP]
    cases m with
    | nil => simp only [List.length_cons]; omega
    | cons b m =>
      have := beqU64_cost hP l m
      simp only [List.length_cons]
      split_ifs <;> omega

/-- Two digests compared: at most `96`. -/
theorem digestEqC_cost (hP : Includes P digestEqC.costDeps) (a b : Digest) :
    machineCost P digestEqC.costIdx [encodeValue a, encodeValue b] ≤ 96 := by
  rw [digestEqC.costEq P hP]
  have := beqU64_cost P (by includes) a.toList b.toList
  simp only [Vector.length_toList, Vector.size_toArray] at this ⊢
  omega

theorem sz_xmssKey (k : HashSig.PublicKey) :
    sz k = limbCount k.root.toNat + limbCount k.parameter.toNat + 1 := by
  show (MachineValue.constructor 0 [encodeValue k.root, encodeValue k.parameter]).size = _
  simp [MachineValue.size, MachineValue.sizeList]; rfl

theorem sz_sphincsKey (k : Sphincs.PublicKey) :
    sz k = limbCount k.publicSeed.toNat + limbCount k.root.toNat + 1 := by
  show (MachineValue.constructor 0 [encodeValue k.publicSeed, encodeValue k.root]).size = _
  simp [MachineValue.size, MachineValue.sizeList]; rfl

theorem sz_bitVec {w : ℕ} (v : BitVec w) : sz v = limbCount v.toNat := rfl

/-- Two leanXMSS claims compared: `20` times their sizes. -/
theorem xmssClaimEqC_cost (hP : Includes P xmssClaimEqC.costDeps) (a b : LeanXmssClaim) :
    machineCost P xmssClaimEqC.costIdx [encodeValue a, encodeValue b] ≤ 20 * (sz a + sz b) := by
  rw [xmssClaimEqC.costEq P hP]
  rw [show sz a = sz a.1 + sz a.2 + 1 from sz_pair a.1 a.2,
    show sz b = sz b.1 + sz b.2 + 1 from sz_pair b.1 b.2, sz_xmssKey, sz_xmssKey, sz_bitVec,
    sz_bitVec]
  split_ifs <;> omega

/-- Two leanSPHINCS claims compared: `20` times their sizes. -/
theorem sphincsClaimEqC_cost (hP : Includes P sphincsClaimEqC.costDeps) (a b : LeanSphincsClaim) :
    machineCost P sphincsClaimEqC.costIdx [encodeValue a, encodeValue b] ≤ 20 * (sz a + sz b) := by
  rw [sphincsClaimEqC.costEq P hP]
  rw [show sz a = sz a.1 + sz a.2 + 1 from sz_pair a.1 a.2,
    show sz b = sz b.1 + sz b.2 + 1 from sz_pair b.1 b.2, sz_sphincsKey, sz_sphincsKey, sz_bitVec,
    sz_bitVec]
  split_ifs <;> omega

theorem sz_opening (o : Opening) : sz o = limbCount o.leafIndex + sz o.leaf + sz o.path + 1 := by
  show (MachineValue.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]).size = _
  have : (encodeValue o.leafIndex).size = limbCount o.leafIndex := rfl
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

/-- Two openings compared: `200` times their sizes. -/
theorem openingEqC_cost (hP : Includes P openingEqC.costDeps) (a b : Opening) :
    machineCost P openingEqC.costIdx [encodeValue a, encodeValue b] ≤ 200 * (sz a + sz b) := by
  rw [openingEqC.costEq P hP]
  have h1 := listBeqK_cost P (by includes) a.leaf b.leaf
  have h2 := listEqByC_cost P (by includes) digestEq (.closure openingEqC.lam0.costIdx [])
    (fun x y ↦ RunsApp.of_spec (openingEqC.lam0.costSpec P (by includes) x y)) 100
    (fun x y ↦ by
      rw [appCost_fn, List.nil_append, openingEqC.lam0.costEq P (by includes), List.length_nil]
      have := digestEqC_cost P (by includes) x y
      have := one_le_sz x
      omega) a.path b.path
  have := length_le_sz a.leaf
  rw [sz_opening, sz_opening]
  split_ifs <;> omega

theorem sz_proof (π : Proof) : sz π = sz π.stream + sz π.openings + 1 := by
  show (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size = _
  simp [MachineValue.size, MachineValue.sizeList]

/-- **Two proofs compared**: `1000` times their sizes. -/
theorem proofEqC_cost (hP : Includes P proofEqC.costDeps) (a b : Proof) :
    machineCost P proofEqC.costIdx [encodeValue a, encodeValue b] ≤ 1000 * (sz a + sz b) := by
  rw [proofEqC.costEq P hP]
  have h1 := beqE_cost P (by includes) a.stream b.stream
  have h2 := listEqByC_cost P (by includes) (listEqBy openingEq) (.closure proofEqC.lam0.costIdx [])
    (fun x y ↦ RunsApp.of_spec (proofEqC.lam0.costSpec P (by includes) x y)) 300
    (fun x y ↦ by
      rw [appCost_fn, List.nil_append, proofEqC.lam0.costEq P (by includes), List.length_nil]
      have := listEqByC_cost P (by includes) openingEq (.closure proofEqC.lam0.lam0.costIdx [])
        (fun u v ↦ RunsApp.of_spec (proofEqC.lam0.lam0.costSpec P (by includes) u v)) 203
        (fun u v ↦ by
          rw [appCost_fn, List.nil_append, proofEqC.lam0.lam0.costEq P (by includes),
            List.length_nil]
          have := openingEqC_cost P (by includes) u v
          have := one_le_sz u
          omega) x y
      have := one_le_sz x
      omega) a.openings b.openings
  rw [sz_proof, sz_proof]
  split_ifs <;> omega

theorem sz_statement (s : NodeStatement) :
    sz s = sz s.claims.xmss + sz s.claims.sphincs + sz s.claims.daDigest +
      sz s.deferredClaim.bytecodePoint + sz s.deferredClaim.bytecodeValue + 3 := by
  show (MachineValue.constructor 0 [.constructor 0 [encodeValue s.claims.xmss,
    encodeValue s.claims.sphincs, encodeValue s.claims.daDigest],
    .constructor 0 [encodeValue s.deferredClaim.bytecodePoint,
      encodeValue s.deferredClaim.bytecodeValue]]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

/-- **Two statements compared**: `1000` times their sizes. -/
theorem statementEqC_cost (hP : Includes P statementEqC.costDeps) (a b : NodeStatement) :
    machineCost P statementEqC.costIdx [encodeValue a, encodeValue b] ≤ 1000 * (sz a + sz b) := by
  rw [statementEqC.costEq P hP]
  have h1 := listEqByC_cost P (by includes) xmssClaimEq (.closure statementEqC.lam0.costIdx [])
    (fun x y ↦ RunsApp.of_spec (statementEqC.lam0.costSpec P (by includes) x y)) 23
    (fun x y ↦ by
      rw [appCost_fn, List.nil_append, statementEqC.lam0.costEq P (by includes), List.length_nil]
      have := xmssClaimEqC_cost P (by includes) x y
      have := one_le_sz x
      omega) a.claims.xmss b.claims.xmss
  have h2 := listEqByC_cost P (by includes) sphincsClaimEq (.closure statementEqC.lam1.costIdx [])
    (fun x y ↦ RunsApp.of_spec (statementEqC.lam1.costSpec P (by includes) x y)) 23
    (fun x y ↦ by
      rw [appCost_fn, List.nil_append, statementEqC.lam1.costEq P (by includes), List.length_nil]
      have := sphincsClaimEqC_cost P (by includes) x y
      have := one_le_sz x
      omega) a.claims.sphincs b.claims.sphincs
  have h3 := digestEqC_cost P (by includes) a.claims.daDigest b.claims.daDigest
  have h4 := beqE_cost P (by includes) a.deferredClaim.bytecodePoint b.deferredClaim.bytecodePoint
  have h5 := one_le_sz a.claims.daDigest
  have h6 := one_le_sz a.deferredClaim.bytecodeValue
  rw [sz_statement, sz_statement]
  split_ifs <;> omega

/-- **The table's test**: for a statement and proof of sizes at most `K` together and a level of
at most `Ld` limbs, and entries alike, `2000·K + Ld + 30` an entry and `3`. -/
theorem holdsC_cost (hP : Includes P holdsC.costDeps) (level : ℕ) (s : NodeStatement) (π : Proof)
    (K Ld : ℕ) (hK : sz s + sz π ≤ K) (hL : limbCount level ≤ Ld) :
    ∀ t : List TreeNode, (∀ n ∈ t, sz n.statement + sz n.proof ≤ K ∧ limbCount n.level ≤ Ld) →
      machineCost P holdsC.costIdx [encodeValue level, encodeValue s, encodeValue π, encodeValue t] ≤
        t.length * (2000 * K + Ld + 30) + 3
  | [], _ => by rw [holdsC.costEq_nil P hP]; simp
  | n :: t, ht => by
    rw [holdsC.costEq_cons P hP]
    have h1 := statementEqC_cost P (by includes) n.statement s
    have h2 := proofEqC_cost P (by includes) n.proof π
    have h3 := holdsC_cost hP level s π K Ld hK hL t fun m hm ↦ ht m (by simp [hm])
    obtain ⟨hn1, hn2⟩ := ht n (by simp)
    have hm : max (limbCount n.level) (limbCount level) ≤ Ld := max_le hn2 hL
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    split_ifs <;> nlinarith

end

end Recursion.ErasureTree

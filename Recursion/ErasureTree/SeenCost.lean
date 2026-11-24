/-
  Recursion.ErasureTree.SeenCost

  The prices of the sorted set of the nodes met and of a node's key.
-/

module

public import Recursion.ErasureTree.Seen
public import Recursion.ErasureTree.EncodingSize
public import LeanVM.Cost.Bounds.Transcript

/-!
# The prices of the sorted set and of a node's key

The keys are lists of naturals; two keys are compared element by element, a natural at its limbs,
so a comparison costs at most a constant times the sizes of the two keys (`compareSeen_cost`).
leanVM's prices of its sorted maps (`Cost/Bounds/Transcript.lean`) carry over with the keys' sizes
`sz k ≤ L` (`SeenKey L`) in place of their lengths:

* **`searchSeen_cost`**, **`getSeen_cost`**: a binary search, and a lookup of one binary search a
  level;
* **`carrySeen_amortized`**: an insertion, amortized by leanVM's potential (`insert_amortized`);
* **`nodeKeyC_cost`**, **`sz_nodeKey_le`**: a node's key costs at most `220` times the sizes of its
  statement and proof, and its size is at most three times theirs and its level's limbs.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Extraction.Fast

public section

variable (P : MachineProgram)

/-! ## Comparisons -/

/-- **`List.compareLex` by sizes** (`compareLex.c112`): elements compared within `c` times their
sizes, lists within `c + 17` times theirs and `7`. -/
theorem compareLex_sz_cost (hP : Includes P Auto.List.compareLex.c112.costDeps) {α : Type}
    [MachineEncoding α] (cmp : α → α → Ordering) (cmpVal : MachineValue)
    (hc : ∀ a b, RunsApp P cmpVal [encodeValue a, encodeValue b] (encodeValue (cmp a b))) (c : ℕ)
    (hB : ∀ a b : α, appCost P cmpVal [encodeValue a, encodeValue b] ≤ c * (sz a + sz b)) :
    ∀ (a b : List α), machineCost P Auto.List.compareLex.c112.costIdx
      [cmpVal, encodeValue a, encodeValue b] ≤ (c + 17) * (sz a + sz b) + 7 := by
  intro a
  induction a with
  | nil => intro b; rw [Auto.List.compareLex.c112.costEq P hP cmp cmpVal hc]; cases b <;> simp
  | cons x a ih =>
    intro b
    rw [Auto.List.compareLex.c112.costEq P hP cmp cmpVal hc]
    cases b with
    | nil => simp
    | cons y b =>
      have h1 := ih b
      have h2 := hB x y
      have hx := one_le_sz x
      rw [sz_cons, sz_cons]
      cases h : cmp x y <;> simp only [h] <;> nlinarith

/-- Two naturals compared (`searchSeenC.lam0`): at most `9` times their sizes. -/
theorem compareNat_cost (hP : Includes P searchSeenC.lam0.costDeps) (a b : ℕ) :
    appCost P (.closure searchSeenC.lam0.costIdx []) [encodeValue a, encodeValue b] ≤
      9 * (sz a + sz b) := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    searchSeenC.lam0.costEq P hP]
  have ha : sz a = limbCount a := rfl
  have hb : sz b = limbCount b := rfl
  have h1 := one_le_limbs a
  have h2 := one_le_limbs b
  rw [ha, hb]
  split_ifs <;> omega

/-- **Two keys compared**: at most `26` times their sizes and `7`. -/
theorem compareSeen_cost (hP : Includes P Auto.List.compareLex.c112.costDeps)
    (hP' : Includes P searchSeenC.lam0.costDeps) (a b : List ℕ) :
    machineCost P Auto.List.compareLex.c112.costIdx
      [.closure searchSeenC.lam0.costIdx [], encodeValue a, encodeValue b] ≤
      26 * (sz a + sz b) + 7 :=
  compareLex_sz_cost P hP _ (.closure searchSeenC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (searchSeenC.lam0.costSpec P hP' a b)) 9
    (compareNat_cost P hP') a b

/-! ## The sorted set -/

/-- Keys of size at most `L`. -/
@[expose] def SeenKey (L : ℕ) (k : List ℕ) : Prop := sz k ≤ L

open LeanVM.Cost.Auto.LeanVM.Extraction.Fast in
/-- **The binary search of a key** `k` among keys of size at most `L` (`searchIn.c1186`): at most
`(40 + 52·L + 9·W)·(log₂(hi − lo) + 2)`. -/
theorem searchSeen_cost (hP : Includes P searchIn.c1186.costDeps)
    (t : Array (List ℕ × Unit)) (k : List ℕ) (L H W : ℕ)
    (hW : ∀ x, x ≤ 2 * H → limbCount x ≤ W) (hts : t.size ≤ H) (hk : sz k ≤ L)
    (ht : ∀ e ∈ t, SeenKey L e.1) :
    ∀ lo hi, lo ≤ H → hi ≤ H →
      machineCost P searchIn.c1186.costIdx [encodeValue t, encodeValue k, encodeValue lo,
          encodeValue hi] ≤
        (40 + 52 * L + 9 * W) * (Nat.log2 (hi - lo) + 2) := by
  intro lo hi hlo hhi
  have hcmp := compareSeen_cost P (by includes) (by includes)
  have := le_of_halving (α := ℕ × ℕ) (fun x ↦ x.1 ≤ H ∧ x.2 ≤ H) (fun x ↦ x.2 - x.1)
    (fun x ↦ machineCost P searchIn.c1186.costIdx [encodeValue t, encodeValue k, encodeValue x.1,
      encodeValue x.2])
    (40 + 52 * L + 9 * W) (40 + 52 * L + 9 * W) ?hz ?h (lo, hi) ⟨hlo, hhi⟩
  · dsimp only at this
    nlinarith
  · rintro ⟨lo, hi⟩ ⟨hlo, hhi⟩ h0
    dsimp only at *
    rw [searchIn.c1186.costEq P hP]
    simp only [show ¬lo < hi by omega, ↓reduceIte]
    limbs_bound hW
    omega
  · rintro ⟨lo, hi⟩ ⟨hlo, hhi⟩ hpos
    dsimp only at *
    rw [searchIn.c1186.costEq P hP]
    simp only [show lo < hi by omega, ↓reduceIte]
    limbs_bound hW
    generalize hv : t[(lo + hi) / 2]? = ov
    cases ov with
    | none =>
      left
      dsimp only
      split_ifs <;> omega
    | some v =>
      have hvL : sz v.1 ≤ L := ht v (Array.mem_of_getElem? hv)
      have hc := hcmp v.1 k
      dsimp only
      generalize compare v.1 k = o2
      cases o2
      · right
        refine ⟨((lo + hi) / 2 + 1, hi), ⟨by omega, hhi⟩, by dsimp only; omega, ?_⟩
        dsimp only
        split_ifs <;> omega
      · left
        dsimp only
        split_ifs <;> omega
      · right
        refine ⟨(lo, (lo + hi) / 2), ⟨hlo, by omega⟩, by dsimp only; omega, ?_⟩
        dsimp only
        split_ifs <;> omega

open LeanVM.Cost.Auto.LeanVM.Extraction.Fast in
/-- `mergeNewer` on keys of size at most `L` (`mergeNewer.c1188`): at most `52·L + 33` per entry
and `3`. -/
theorem mergeNewerSeen_cost (hP : Includes P mergeNewer.c1188.costDeps) (L : ℕ) :
    ∀ (n : ℕ) (a b : List (List ℕ × Unit)), a.length + b.length = n →
      (∀ e ∈ a, SeenKey L e.1) → (∀ e ∈ b, SeenKey L e.1) →
      machineCost P mergeNewer.c1188.costIdx [encodeValue a, encodeValue b] ≤
        (52 * L + 33) * n + 3 := by
  have hcmp := compareSeen_cost P (by includes) (by includes)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb
  cases a with
  | nil => rw [mergeNewer.c1188.costEq_nil P hP]; omega
  | cons x a =>
    rw [mergeNewer.c1188.costEq_cons P hP]
    cases b with
    | nil => simp at hn ⊢; have : 1 ≤ n := (by omega); nlinarith
    | cons y b =>
      dsimp only
      have hx : sz x.1 ≤ L := ha x (by simp)
      have hy : sz y.1 ≤ L := hb y (by simp)
      have hc := hcmp x.1 y.1
      have h1 := ih (a.length + (b.length + 1)) (by simp at hn; omega) a (y :: b) (by simp)
        (fun e he ↦ ha e (by simp [he])) hb
      have h2 := ih (a.length + b.length) (by simp at hn; omega) a b rfl
        (fun e he ↦ ha e (by simp [he])) (fun e he ↦ hb e (by simp [he]))
      have h3 := ih (a.length + 1 + b.length) (by simp at hn; omega) (x :: a) b (by simp) ha
        (fun e he ↦ hb e (by simp [he]))
      simp only [List.length_cons] at hn h1 h3
      have : 26 * (sz x.1 + sz y.1) ≤ 52 * L := by omega
      generalize compare x.1 y.1 = o2
      subst hn
      cases o2 <;> dsimp only <;> nlinarith

/-- Two levels merged (`levelMergeSeenC`): at most `52·L + 37` per entry and `18`. -/
theorem levelMergeSeen_cost (hP : Includes P levelMergeSeenC.costDeps) (L : ℕ)
    (l l' : Level (List ℕ) Unit) (hQ : KeysIn (SeenKey L) [l, l'])
    (W : ℕ) (hw : limbCount l.weight ≤ W) (hw' : limbCount l'.weight ≤ W)
    (hws : limbCount (l.weight + l'.weight) ≤ W) :
    machineCost P levelMergeSeenC.costIdx [encodeValue l, encodeValue l'] ≤
      18 + W + (52 * L + 37) * (l.entries.size + l'.entries.size) := by
  rw [levelMergeSeenC.costEq P hP]
  have hmx : max (limbCount (l.weight + l'.weight)) (max (limbCount l.weight)
      (limbCount l'.weight)) ≤ W := max_le hws (max_le hw hw')
  have hm := mergeNewerSeen_cost P (by includes) L _ l.entries.toList l'.entries.toList rfl
    (fun e he ↦ hQ l (by simp) e (by simpa using he))
    (fun e he ↦ hQ l' (by simp) e (by simpa using he))
  have hlen := length_mergeNewer_le l.entries.toList l'.entries.toList
  simp only [Array.length_toList] at hm hlen
  nlinarith

open LeanVM.Cost.Auto.LeanVM.Extraction.Fast in
/-- **An insertion into the sorted set, amortized** (`carry.c1191`). -/
theorem carrySeen_amortized (hP : Includes P carry.c1191.costDeps) (L D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (m : SortedMap (List ℕ) Unit) (hm : smGood m)
    (hQ : KeysIn (SeenKey L) m.levels) (hN : smWeightSum m < 2 ^ D)
    (l : Level (List ℕ) Unit) (hw : l.weight = 1) (hs : l.entries.size = 1)
    (hk : ∀ e ∈ l.entries, SeenKey L e.1) :
    machineCost P carry.c1191.costIdx [encodeValue l, encodeValue m.levels] +
        (52 * L + 37) * potential D (carry l m.levels) ≤
      (52 * L + 37) * potential D m.levels + (52 * L + 37) * D +
        (32 + 2 * W) * (m.levels.length + 1) := by
  refine insert_amortized (SeenKey L)
    (fun l ls ↦ machineCost P carry.c1191.costIdx [encodeValue l, encodeValue ls])
    (32 + 2 * W) (52 * L + 37) D ?_ ?_ ?_ m hm hQ hN l hw hs hk
  · intro l _; rw [carry.c1191.costEq_nil P hP]; omega
  · intro l l' ls h1 h2 hne
    rw [carry.c1191.costEq_cons P hP]
    have := hW l.weight (by omega)
    have := hW l'.weight (by omega)
    simp only [hne, ↓reduceIte]
    omega
  · intro l l' ls h1 heq hQ2
    have := levelMergeSeen_cost P (by includes) L l l' hQ2 W (hW _ (by omega)) (hW _ (by omega))
      (hW _ (by omega))
    rw [carry.c1191.costEq_cons P hP]
    have := hW l.weight (by omega)
    have := hW l'.weight (by omega)
    simp only [heq, ↓reduceIte]
    omega

open LeanVM.Cost.Auto.LeanVM.Extraction.Fast in
/-- **A lookup in the sorted set** (`getSeenC`): a binary search a level. -/
theorem getSeen_cost (hP : Includes P getSeenC.costDeps)
    (m : SortedMap (List ℕ) Unit) (L H W : ℕ) (hW : ∀ x, x ≤ 2 * H → limbCount x ≤ W)
    (hm : ∀ l ∈ m.levels, l.entries.size ≤ H) (hQ : KeysIn (SeenKey L) m.levels) (k : List ℕ)
    (hk : sz k ≤ L) :
    machineCost P getSeenC.costIdx [encodeValue m, encodeValue k] ≤
      m.levels.length * (20 + (40 + 52 * L + 9 * W) * (Nat.log2 H + 2)) + 9 := by
  have hlam : ∀ l ∈ m.levels, appCost P (.closure getSeenC.lam0.costIdx [encodeValue k])
      [encodeValue l] ≤ 9 + (40 + 52 * L + 9 * W) * (Nat.log2 H + 2) := by
    intro l hl
    rw [appCost_fn, List.length_singleton, List.singleton_append,
      getSeenC.lam0.costEq P (by includes)]
    have := searchSeen_cost P (by includes) l.entries k L H W hW (hm l hl) hk
      (fun e he ↦ hQ l hl e he) 0 l.entries.size (by omega) (hm l hl)
    have := log2_mono (show l.entries.size - 0 ≤ H by have := hm l hl; omega)
    have : (40 + 52 * L + 9 * W) * (Nat.log2 (l.entries.size - 0) + 2) ≤
        (40 + 52 * L + 9 * W) * (Nat.log2 H + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hfs := findSome_cost P (by includes) _
    (.closure getSeenC.lam0.costIdx [encodeValue k])
    (fun a ↦ RunsApp.of_spec (getSeenC.lam0.costSpec P (by includes) _ a)) _ m.levels hlam
  rw [getSeenC.costEq P hP]
  nlinarith


/-! ## The node's key: sizes -/

theorem sz_nil {α : Type} [MachineEncoding α] : sz ([] : List α) = 1 := rfl

theorem sz_nat (n : ℕ) : sz n = limbCount n := rfl

theorem sz_append_nat : ∀ (a b : List ℕ), sz (a ++ b) + 1 = sz a + sz b
  | [], b => by rw [List.nil_append, sz_nil]; omega
  | x :: a, b => by
    rw [List.cons_append, sz_cons, sz_cons]
    have := sz_append_nat a b
    omega

theorem sz_encList {α : Type} [MachineEncoding α] (f : α → List ℕ)
    (hf : ∀ a, sz (f a) ≤ 3 * sz a) : ∀ l, sz (encList f l) ≤ 3 * sz l
  | [] => by simp only [encList]; rw [sz_cons, sz_nil, sz_nil, sz_nat, limbs_zero]
  | a :: l => by
    simp only [encList]
    rw [sz_cons, sz_cons, sz_nat, limbs_one]
    have := sz_append_nat (f a) (encList f l)
    have := sz_encList f hf l
    have := hf a
    omega

theorem sz_K (k : K) : sz k = limbCount k.lane.toNat := rfl

theorem sz_E (x : E) : sz x = limbCount (x.limb 0).lane.toNat + limbCount (x.limb 1).lane.toNat +
    limbCount (x.limb 2).lane.toNat + 1 := by
  show (MachineValue.constructor 0 [encodeValue (x.limb 0), encodeValue (x.limb 1),
    encodeValue (x.limb 2)]).size = _
  simp only [MachineValue.size, MachineValue.sizeList]
  have h0 : (encodeValue (x.limb 0)).size = limbCount (x.limb 0).lane.toNat := rfl
  have h1 : (encodeValue (x.limb 1)).size = limbCount (x.limb 1).lane.toNat := rfl
  have h2 : (encodeValue (x.limb 2)).size = limbCount (x.limb 2).lane.toNat := rfl
  omega

theorem sz_digest (d : Digest) : sz d = limbCount d[0].toNat + limbCount d[1].toNat +
    limbCount d[2].toNat + limbCount d[3].toNat + 1 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e], _ =>
    show (MachineValue.array (#[a, b, c, e].map encodeValue)).size = _
    simp only [MachineValue.size, List.map_toArray, List.map_cons, List.map_nil,
      MachineValue.sizeList]
    have h0 : (encodeValue a).size = limbCount a.toNat := rfl
    have h1 : (encodeValue b).size = limbCount b.toNat := rfl
    have h2 : (encodeValue c).size = limbCount c.toNat := rfl
    have h3 : (encodeValue e).size = limbCount e.toNat := rfl
    have e0 : (Vector.mk (α := UInt64) (n := 4) ⟨[a, b, c, e]⟩ (by assumption))[0] = a := rfl
    have e1 : (Vector.mk (α := UInt64) (n := 4) ⟨[a, b, c, e]⟩ (by assumption))[1] = b := rfl
    have e2 : (Vector.mk (α := UInt64) (n := 4) ⟨[a, b, c, e]⟩ (by assumption))[2] = c := rfl
    have e3 : (Vector.mk (α := UInt64) (n := 4) ⟨[a, b, c, e]⟩ (by assumption))[3] = e := rfl
    rw [e0, e1, e2, e3]
    omega

theorem sz_encK (k : K) : sz (encK k) ≤ 3 * sz k := by
  simp only [encK]
  rw [sz_cons, sz_nil, sz_nat, sz_K]
  have := one_le_limbs k.lane.toNat
  omega

theorem sz_encE (x : E) : sz (encE x) ≤ 3 * sz x := by
  simp only [encE]
  rw [sz_cons, sz_cons, sz_cons, sz_nil, sz_nat, sz_nat, sz_nat, sz_E]
  have := one_le_limbs (x.limb 0).lane.toNat
  have := one_le_limbs (x.limb 1).lane.toNat
  have := one_le_limbs (x.limb 2).lane.toNat
  omega

theorem encDigest_eq (d : Digest) :
    encDigest d = [d[0].toNat, d[1].toNat, d[2].toNat, d[3].toNat] := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e], _ => rfl

theorem sz_encDigest (d : Digest) : sz (encDigest d) ≤ 3 * sz d := by
  rw [encDigest_eq, sz_cons, sz_cons, sz_cons, sz_cons, sz_nil, sz_nat, sz_nat, sz_nat, sz_nat,
    sz_digest]
  have := one_le_limbs d[0].toNat
  have := one_le_limbs d[1].toNat
  have := one_le_limbs d[2].toNat
  have := one_le_limbs d[3].toNat
  omega

theorem sz_encXmss (c : LeanXmssClaim) : sz (encXmss c) ≤ 3 * sz c := by
  simp only [encXmss]
  rw [sz_cons, sz_cons, sz_cons, sz_nil, sz_nat, sz_nat, sz_nat,
    show sz c = sz c.1 + sz c.2 + 1 from sz_pair c.1 c.2, sz_xmssKey, sz_bitVec]
  omega

theorem sz_encSphincs (c : LeanSphincsClaim) : sz (encSphincs c) ≤ 3 * sz c := by
  simp only [encSphincs]
  rw [sz_cons, sz_cons, sz_cons, sz_nil, sz_nat, sz_nat, sz_nat,
    show sz c = sz c.1 + sz c.2 + 1 from sz_pair c.1 c.2, sz_sphincsKey, sz_bitVec]
  omega

theorem sz_encStatement (s : NodeStatement) : sz (encStatement s) ≤ 3 * sz s := by
  simp only [encStatement]
  have h1 := sz_append_nat (encList encXmss s.claims.xmss) (encList encSphincs s.claims.sphincs ++
    (encDigest s.claims.daDigest ++ (encList encE s.deferredClaim.bytecodePoint ++
      encE s.deferredClaim.bytecodeValue)))
  have h2 := sz_append_nat (encList encSphincs s.claims.sphincs) (encDigest s.claims.daDigest ++
    (encList encE s.deferredClaim.bytecodePoint ++ encE s.deferredClaim.bytecodeValue))
  have h3 := sz_append_nat (encDigest s.claims.daDigest)
    (encList encE s.deferredClaim.bytecodePoint ++ encE s.deferredClaim.bytecodeValue)
  have h4 := sz_append_nat (encList encE s.deferredClaim.bytecodePoint)
    (encE s.deferredClaim.bytecodeValue)
  have e1 := sz_encList encXmss sz_encXmss s.claims.xmss
  have e2 := sz_encList encSphincs sz_encSphincs s.claims.sphincs
  have e3 := sz_encDigest s.claims.daDigest
  have e4 := sz_encList encE sz_encE s.deferredClaim.bytecodePoint
  have e5 := sz_encE s.deferredClaim.bytecodeValue
  rw [sz_statement]
  omega

theorem sz_encOpening (o : Opening) : sz (encOpening o) ≤ 3 * sz o := by
  simp only [encOpening]
  rw [sz_cons, sz_nat, sz_opening]
  have h1 := sz_append_nat (encList encK o.leaf) (encList encDigest o.path)
  have e1 := sz_encList encK sz_encK o.leaf
  have e2 := sz_encList encDigest sz_encDigest o.path
  have := one_le_limbs o.leafIndex
  omega

theorem sz_encProof (π : Proof) : sz (encProof π) ≤ 3 * sz π := by
  simp only [encProof]
  have h1 := sz_append_nat (encList encE π.stream) (encList (encList encOpening) π.openings)
  have e1 := sz_encList encE sz_encE π.stream
  have e2 := sz_encList (encList encOpening) (sz_encList encOpening sz_encOpening) π.openings
  rw [sz_proof]
  omega

/-- **A node's key** has size at most three times its statement's and proof's and its level's
limbs. -/
theorem sz_nodeKey_le (level : ℕ) (s : NodeStatement) (π : Proof) :
    sz (nodeKey level s π) ≤ 3 * (sz s + sz π) + limbCount level := by
  simp only [nodeKey]
  rw [sz_cons, sz_nat]
  have h1 := sz_append_nat (encStatement s) (encProof π)
  have e1 := sz_encStatement s
  have e2 := sz_encProof π
  omega

/-! ## The node's key: prices -/

/-- **A list's encoding** (`encListC`), elements encoded within `c` times their sizes into
encodings of at most three times their sizes: within `c + 51` times the list's size. -/
theorem encListC_cost (hP : Includes P encListC.costDeps) {α : Type} [MachineEncoding α]
    (f : α → List ℕ) (fVal : MachineValue)
    (hf : ∀ a, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (c : ℕ)
    (hc : ∀ a : α, appCost P fVal [encodeValue a] ≤ c * sz a) (hs : ∀ a, sz (f a) ≤ 3 * sz a) :
    ∀ l : List α, machineCost P encListC.costIdx [fVal, encodeValue l] ≤ (c + 51) * sz l := by
  intro l
  induction l with
  | nil => rw [encListC.costEq_nil P hP f fVal hf, sz_nil (α := α)]; omega
  | cons a l h1 =>
    rw [encListC.costEq_cons P hP f fVal hf, sz_cons]
    have h2 := hc a
    have h3 := append_cost P (by includes) (f a) (encList f l)
    have h4 := (length_le_sz (f a)).trans (hs a)
    have h5 := one_le_sz a
    nlinarith

theorem encKC_cost (hP : Includes P encOpeningC.lam0.costDeps) (k : K) :
    appCost P (.closure encOpeningC.lam0.costIdx []) [encodeValue k] ≤ 7 * sz k := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    encOpeningC.lam0.costEq P hP, encKC.costEq P (by includes), sz_K]
  have := one_le_limbs k.lane.toNat
  omega

theorem encEC_cost (hP : Includes P encStatementC.lam2.costDeps) (x : E) :
    appCost P (.closure encStatementC.lam2.costIdx []) [encodeValue x] ≤ 5 * sz x := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    encStatementC.lam2.costEq P hP, encEC.costEq P (by includes), sz_E]
  have := one_le_limbs (x.limb 0).lane.toNat
  have := one_le_limbs (x.limb 1).lane.toNat
  have := one_le_limbs (x.limb 2).lane.toNat
  omega

theorem encDigestC_cost (hP : Includes P encDigestC.costDeps) (d : Digest) :
    machineCost P encDigestC.costIdx [encodeValue d] ≤ 75 := by
  rw [encDigestC.costEq P hP]
  have := map_cost P (by includes) UInt64.toNat (.closure encDigestC.lam0.costIdx [])
    (fun n ↦ RunsApp.of_spec (encDigestC.lam0.costSpec P (by includes) n)) 1 d.toList
    (fun n _ ↦ by
      rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
        encDigestC.lam0.costEq P (by includes)])
  simp only [Vector.length_toList, Vector.size_toArray] at this ⊢
  omega

theorem encDigestLam_cost (hP : Includes P encOpeningC.lam1.costDeps) (d : Digest) :
    appCost P (.closure encOpeningC.lam1.costIdx []) [encodeValue d] ≤ 16 * sz d := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    encOpeningC.lam1.costEq P hP, sz_digest]
  have := encDigestC_cost P (by includes) d
  have := one_le_limbs d[0].toNat
  have := one_le_limbs d[1].toNat
  have := one_le_limbs d[2].toNat
  have := one_le_limbs d[3].toNat
  omega

theorem encXmssC_cost (hP : Includes P encStatementC.lam0.costDeps) (c : LeanXmssClaim) :
    appCost P (.closure encStatementC.lam0.costIdx []) [encodeValue c] ≤ 4 * sz c := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    encStatementC.lam0.costEq P hP, encXmssC.costEq P (by includes),
    show sz c = sz c.1 + sz c.2 + 1 from sz_pair c.1 c.2, sz_xmssKey, sz_bitVec]
  have := one_le_limbs c.1.root.toNat
  have := one_le_limbs c.1.parameter.toNat
  have := one_le_limbs c.2.toNat
  omega

theorem encSphincsC_cost (hP : Includes P encStatementC.lam1.costDeps) (c : LeanSphincsClaim) :
    appCost P (.closure encStatementC.lam1.costIdx []) [encodeValue c] ≤ 4 * sz c := by
  rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
    encStatementC.lam1.costEq P hP, encSphincsC.costEq P (by includes),
    show sz c = sz c.1 + sz c.2 + 1 from sz_pair c.1 c.2, sz_sphincsKey, sz_bitVec]
  have := one_le_limbs c.1.publicSeed.toNat
  have := one_le_limbs c.1.root.toNat
  have := one_le_limbs c.2.toNat
  omega

theorem encStatementC_cost (hP : Includes P encStatementC.costDeps) (s : NodeStatement) :
    machineCost P encStatementC.costIdx [encodeValue s] ≤ 100 * sz s := by
  rw [encStatementC.costEq P hP]
  have c1 := encListC_cost P (by includes) encXmss (.closure encStatementC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (encStatementC.lam0.costSpec P (by includes) a)) 4
    (encXmssC_cost P (by includes)) sz_encXmss s.claims.xmss
  have c2 := encListC_cost P (by includes) encSphincs (.closure encStatementC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (encStatementC.lam1.costSpec P (by includes) a)) 4
    (encSphincsC_cost P (by includes)) sz_encSphincs s.claims.sphincs
  have c3 := encListC_cost P (by includes) encE (.closure encStatementC.lam2.costIdx [])
    (fun a ↦ RunsApp.of_spec (encStatementC.lam2.costSpec P (by includes) a)) 5
    (encEC_cost P (by includes)) sz_encE s.deferredClaim.bytecodePoint
  have c4 := encDigestC_cost P (by includes) s.claims.daDigest
  have c5 := encEC.costEq P (by includes) s.deferredClaim.bytecodeValue
  have a1 := append_cost P (by includes) (encList encE s.deferredClaim.bytecodePoint)
    (encE s.deferredClaim.bytecodeValue)
  have a2 := append_cost P (by includes) (encDigest s.claims.daDigest)
    (encList encE s.deferredClaim.bytecodePoint ++ encE s.deferredClaim.bytecodeValue)
  have a3 := append_cost P (by includes) (encList encSphincs s.claims.sphincs)
    (encDigest s.claims.daDigest ++
      (encList encE s.deferredClaim.bytecodePoint ++ encE s.deferredClaim.bytecodeValue))
  have a4 := append_cost P (by includes) (encList encXmss s.claims.xmss)
    (encList encSphincs s.claims.sphincs ++ (encDigest s.claims.daDigest ++
      (encList encE s.deferredClaim.bytecodePoint ++ encE s.deferredClaim.bytecodeValue)))
  have l1 := (length_le_sz _).trans (sz_encList encE sz_encE s.deferredClaim.bytecodePoint)
  have l2 : (encDigest s.claims.daDigest).length = 4 := by simp [encDigest]
  have l3 := (length_le_sz _).trans (sz_encList encSphincs sz_encSphincs s.claims.sphincs)
  have l4 := (length_le_sz _).trans (sz_encList encXmss sz_encXmss s.claims.xmss)
  have hd : 5 ≤ sz s.claims.daDigest := by
    rw [sz_digest]
    have := one_le_limbs s.claims.daDigest[0].toNat
    have := one_le_limbs s.claims.daDigest[1].toNat
    have := one_le_limbs s.claims.daDigest[2].toNat
    have := one_le_limbs s.claims.daDigest[3].toNat
    omega
  have hv := one_le_sz s.deferredClaim.bytecodeValue
  rw [sz_statement]
  omega

theorem encOpeningC_cost (hP : Includes P encOpeningC.costDeps) (o : Opening) :
    machineCost P encOpeningC.costIdx [encodeValue o] ≤ 100 * sz o := by
  rw [encOpeningC.costEq P hP]
  have c1 := encListC_cost P (by includes) encK (.closure encOpeningC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (encOpeningC.lam0.costSpec P (by includes) a)) 7
    (encKC_cost P (by includes)) sz_encK o.leaf
  have c2 := encListC_cost P (by includes) encDigest (.closure encOpeningC.lam1.costIdx [])
    (fun a ↦ RunsApp.of_spec (encOpeningC.lam1.costSpec P (by includes) a)) 16
    (encDigestLam_cost P (by includes)) sz_encDigest o.path
  have a1 := append_cost P (by includes) (encList encK o.leaf) (encList encDigest o.path)
  have l1 := (length_le_sz _).trans (sz_encList encK sz_encK o.leaf)
  have := one_le_limbs o.leafIndex
  rw [sz_opening]
  omega

theorem encProofC_cost (hP : Includes P encProofC.costDeps) (π : Proof) :
    machineCost P encProofC.costIdx [encodeValue π] ≤ 210 * sz π := by
  rw [encProofC.costEq P hP]
  have c1 := encListC_cost P (by includes) encE (.closure encStatementC.lam2.costIdx [])
    (fun a ↦ RunsApp.of_spec (encStatementC.lam2.costSpec P (by includes) a)) 5
    (encEC_cost P (by includes)) sz_encE π.stream
  have hinner : ∀ a : List Opening,
      appCost P (.closure encProofC.lam0.costIdx []) [encodeValue a] ≤ 156 * sz a := by
    intro a
    rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
      encProofC.lam0.costEq P (by includes)]
    have := encListC_cost P (by includes) encOpening (.closure encProofC.lam0.lam0.costIdx [])
      (fun o ↦ RunsApp.of_spec (encProofC.lam0.lam0.costSpec P (by includes) o)) 102
      (fun o ↦ by
        rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero,
          encProofC.lam0.lam0.costEq P (by includes)]
        have := encOpeningC_cost P (by includes) o
        have := one_le_sz o
        omega) sz_encOpening a
    have := one_le_sz a
    omega
  have c2 := encListC_cost P (by includes) (encList encOpening)
    (.closure encProofC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (encProofC.lam0.costSpec P (by includes) a)) 156 hinner
    (sz_encList encOpening sz_encOpening) π.openings
  have a1 := append_cost P (by includes) (encList encE π.stream)
    (encList (encList encOpening) π.openings)
  have l1 := (length_le_sz _).trans (sz_encList encE sz_encE π.stream)
  rw [sz_proof]
  omega

/-- **A node's key** (`nodeKeyC`): at most `220` times the sizes of its statement and proof. -/
theorem nodeKeyC_cost (hP : Includes P nodeKeyC.costDeps) (level : ℕ) (s : NodeStatement)
    (π : Proof) :
    machineCost P nodeKeyC.costIdx [encodeValue level, encodeValue s, encodeValue π] ≤
      220 * (sz s + sz π) := by
  rw [nodeKeyC.costEq P hP]
  have c1 := encStatementC_cost P (by includes) s
  have c2 := encProofC_cost P (by includes) π
  have a1 := append_cost P (by includes) (encStatement s) (encProof π)
  have l1 := (length_le_sz _).trans (sz_encStatement s)
  have := one_le_sz s
  have := one_le_sz π
  omega

end

end Recursion.ErasureTree

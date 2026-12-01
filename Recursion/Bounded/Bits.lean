/-
  Recursion.Bounded.Bits

  The bits the oracle reduction adds to the adversary's program, for a guest whose decoder has at
  most `2^64` bits.
-/

module

public import Recursion.ErasureTree.Top
public import Recursion.ErasureTree.Bytecode
public import Recursion.NodeExtractor.Extractor
public import Recursion.Salted.BitLength
public import Recursion.Prepare.Program

/-!
# The bits of the oracle reduction

A program's code length (`MachineProgram.bits`) is computed here as a number, without the code:
`natCodeLength n` is the length of the code of `n` (`1` at `0`, `2⌊log₂ n⌋ + 3` otherwise), and
`valueCodeLength`, `termCodeLength`, `bodiesCodeLength` follow `valueCode`, `termCode` and
`bodiesCode` term by term (`bits_eq`). The kernel evaluates these lengths on the compiled programs.

* **`bits_oracleReductionProgram_le`**: the oracle reduction's bits are at most the adversary's,
  `oracleReductionBits` of its preparation and extractor, and twice the binary digits of the number
  of nodes and of the bound.
* **`oracleReductionBits_le`**: at the preparation's program and the aggregation extractor (the
  salted tree extractor at the node extractor of the guest), `oracleReductionBits` is at most the
  guest decoder's bits and `2^46`. The fixed functions take at most `2^15` bits (the preparation's),
  `2^17` (the tree extractor's), `2^20` (the node extractor's), `2^11` (the records writer's) and
  `2^11` (the records checker's) besides their literals; the guest program's encoding, a literal of
  both extractors, takes at most `2^42` bits, and the encoding of its IV input, a literal of the
  node extractor, at most `2^43`.
* **`bits_le_size`**: a general bound, `P.bits ≤ (4w + 130)(P.size + 1)`, where every tag, position,
  field index, function index's distance, operation index and count of a list in `P`, and the count
  of its functions, have at most `w` binary digits. `MachineProgram.size` counts a tag or an index
  as one whatever its value, so it bounds the bits only with such a `w`.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Recursion.Salted Recursion.ErasureTree Recursion.NodeExtractor

@[expose] public section

/-! ## Code lengths as numbers -/

/-- The length of the code of `n` (`natCode`). -/
def natCodeLength (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n.log2 + 3

/-- The length of the code of the function index `f` in the body of function `self`. -/
def indexCodeLength (self f : ℕ) : ℕ :=
  1 + natCodeLength (if self ≤ f then f - self else self - f)

mutual

/-- The length of a value's code (`valueCode`). -/
def valueCodeLength (self : ℕ) : MachineValue → ℕ
  | .nat n => natCodeLength 0 + natCodeLength n
  | .constructor tag fields =>
    natCodeLength 1 + natCodeLength tag + natCodeLength fields.length +
      valuesCodeLength self fields
  | .array entries =>
    natCodeLength 2 + natCodeLength entries.toList.length + valuesCodeLength self entries.toList
  | .closure f captured =>
    natCodeLength 3 + indexCodeLength self f + natCodeLength captured.length +
      valuesCodeLength self captured

/-- The length of the codes of values. -/
def valuesCodeLength (self : ℕ) : List MachineValue → ℕ
  | [] => 0
  | v :: vs => valueCodeLength self v + valuesCodeLength self vs

end

mutual

/-- The length of a term's code (`termCode`). -/
def termCodeLength (self : ℕ) : Term → ℕ
  | .position i => natCodeLength 0 + natCodeLength i
  | .literal v => natCodeLength 1 + valueCodeLength self v
  | .primitive o ts =>
    natCodeLength 2 + natCodeLength (operationIndex o) + natCodeLength ts.length +
      termsCodeLength self ts
  | .constructor tag ts =>
    natCodeLength 3 + natCodeLength tag + natCodeLength ts.length + termsCodeLength self ts
  | .field i t => natCodeLength 4 + natCodeLength i + termCodeLength self t
  | .case t alts =>
    natCodeLength 5 + termCodeLength self t + natCodeLength alts.length + termsCodeLength self alts
  | .letIn t b => natCodeLength 6 + termCodeLength self t + termCodeLength self b
  | .call f ts =>
    natCodeLength 7 + indexCodeLength self f + natCodeLength ts.length + termsCodeLength self ts
  | .closure f ts =>
    natCodeLength 8 + indexCodeLength self f + natCodeLength ts.length + termsCodeLength self ts
  | .applyClosure t ts =>
    natCodeLength 9 + termCodeLength self t + natCodeLength ts.length + termsCodeLength self ts

/-- The length of the codes of terms. -/
def termsCodeLength (self : ℕ) : List Term → ℕ
  | [] => 0
  | t :: ts => termCodeLength self t + termsCodeLength self ts

end

/-- The length of the codes of the bodies of the functions `start`, `start + 1`, …. -/
def bodiesCodeLength : ℕ → List Term → ℕ
  | _, [] => 0
  | start, t :: ts => termCodeLength start t + bodiesCodeLength (start + 1) ts

theorem bits_length_eq {n : ℕ} (h : n ≠ 0) : n.bits.length = n.log2 + 1 := by
  rw [Nat.size_eq_bits_len]
  exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le h))

theorem natCode_length_eq (n : ℕ) : (natCode n).length = natCodeLength n := by
  rw [natCode_length, natCodeLength]
  split
  · subst_vars
    simp
  · rw [bits_length_eq ‹_›]
    ring

theorem indexCode_length_eq (self f : ℕ) : (indexCode self f).length = indexCodeLength self f := by
  unfold indexCode indexCodeLength
  split <;> simp [natCode_length_eq, Nat.add_comm]

mutual

theorem valueCode_length_eq (self : ℕ) :
    ∀ v : MachineValue, (valueCode self v).length = valueCodeLength self v
  | .nat n => by simp only [valueCode, valueCodeLength, List.length_append, natCode_length_eq]
  | .constructor tag fields => by
    simp only [valueCode, valueCodeLength, List.length_append, natCode_length_eq,
      valuesCode_length_eq self fields]
  | .array entries => by
    simp only [valueCode, valueCodeLength, List.length_append, natCode_length_eq,
      valuesCode_length_eq self entries.toList]
  | .closure f captured => by
    simp only [valueCode, valueCodeLength, List.length_append, natCode_length_eq,
      indexCode_length_eq, valuesCode_length_eq self captured]

theorem valuesCode_length_eq (self : ℕ) :
    ∀ vs : List MachineValue, (valuesCode self vs).length = valuesCodeLength self vs
  | [] => rfl
  | v :: vs => by
    simp only [valuesCode, valuesCodeLength, List.length_append, valueCode_length_eq self v,
      valuesCode_length_eq self vs]

end

mutual

theorem termCode_length_eq (self : ℕ) :
    ∀ t : Term, (termCode self t).length = termCodeLength self t
  | .position i => by simp only [termCode, termCodeLength, List.length_append, natCode_length_eq]
  | .literal v => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      valueCode_length_eq]
  | .primitive o ts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termsCode_length_eq self ts]
  | .constructor tag ts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termsCode_length_eq self ts]
  | .field i t => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termCode_length_eq self t]
  | .case t alts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termCode_length_eq self t, termsCode_length_eq self alts]
  | .letIn t b => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termCode_length_eq self t, termCode_length_eq self b]
  | .call f ts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      indexCode_length_eq, termsCode_length_eq self ts]
  | .closure f ts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      indexCode_length_eq, termsCode_length_eq self ts]
  | .applyClosure t ts => by
    simp only [termCode, termCodeLength, List.length_append, natCode_length_eq,
      termCode_length_eq self t, termsCode_length_eq self ts]

theorem termsCode_length_eq (self : ℕ) :
    ∀ ts : List Term, (termsCode self ts).length = termsCodeLength self ts
  | [] => rfl
  | t :: ts => by
    simp only [termsCode, termsCodeLength, List.length_append, termCode_length_eq self t,
      termsCode_length_eq self ts]

end

theorem bodiesCode_length_eq :
    ∀ (start : ℕ) (ts : List Term), (bodiesCode start ts).length = bodiesCodeLength start ts
  | _, [] => rfl
  | start, t :: ts => by
    simp only [bodiesCode, bodiesCodeLength, List.length_append, termCode_length_eq,
      bodiesCode_length_eq (start + 1) ts]

/-- **A program's bits as a number**: the length of the code of its count of functions and of its
bodies' codes. -/
theorem bits_eq (P : MachineProgram) :
    P.bits = natCodeLength P.toList.length + bodiesCodeLength 0 P.toList := by
  simp only [MachineProgram.bits, programCode, List.length_append, natCode_length_eq,
    bodiesCode_length_eq]

/-! ## Elementary bounds -/

/-- The code lengths of the numbers up to `9`. -/
theorem natCodeLength_small :
    natCodeLength 0 = 1 ∧ natCodeLength 1 = 3 ∧ natCodeLength 2 = 5 ∧ natCodeLength 3 = 5 ∧
      natCodeLength 4 = 7 ∧ natCodeLength 5 = 7 ∧ natCodeLength 6 = 7 ∧ natCodeLength 7 = 7 ∧
      natCodeLength 8 = 9 ∧ natCodeLength 9 = 9 := by
  decide

theorem natCodeLength_le {n k : ℕ} (h : n < 2 ^ k) : natCodeLength n ≤ 2 * k + 1 := by
  unfold natCodeLength
  split
  · omega
  · have := (Nat.log2_lt ‹_›).mpr h
    omega

theorem one_le_natCodeLength (n : ℕ) : 1 ≤ natCodeLength n := by
  unfold natCodeLength
  split <;> omega

theorem one_le_termCodeLength (self : ℕ) (t : Term) : 1 ≤ termCodeLength self t := by
  cases t <;> simp only [termCodeLength, natCodeLength_small] <;> omega

theorem length_le_bodiesCodeLength : ∀ (start : ℕ) (ts : List Term),
    ts.length ≤ bodiesCodeLength start ts
  | _, [] => le_rfl
  | start, t :: ts => by
    have := one_le_termCodeLength start t
    have := length_le_bodiesCodeLength (start + 1) ts
    simp only [bodiesCodeLength, List.length_cons]
    omega

theorem bits_length_le {n k : ℕ} (h : n < 2 ^ k) : n.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-- **A body replaced**: the bodies' code with the body at index `i` replaced by `t` is at most the
bodies' code and `t`'s code. -/
theorem bodiesCodeLength_set_le (t : Term) : ∀ (start i : ℕ) (ts : List Term),
    bodiesCodeLength start (ts.set i t) ≤ bodiesCodeLength start ts + termCodeLength (start + i) t
  | _, _, [] => by simp [bodiesCodeLength]
  | start, 0, u :: ts => by
    simp only [List.set_cons_zero, bodiesCodeLength, Nat.add_zero]
    omega
  | start, i + 1, u :: ts => by
    simp only [List.set_cons_succ, bodiesCodeLength]
    have := bodiesCodeLength_set_le t (start + 1) i ts
    rw [show start + 1 + i = start + (i + 1) by omega] at this
    omega

/-! ## Programs from lists of bodies -/

/-- One step of `MachineProgram.ofList`: the body at its index. -/
abbrev setBody (P : Array Term) (p : ℕ × Term) : Array Term := P.setIfInBounds p.1 p.2

theorem foldl_setBody_set (i : ℕ) (t : Term) : ∀ (l : List (ℕ × Term)) (P : Array Term),
    (∀ p ∈ l, p.1 ≠ i) →
      (l.foldl setBody (P.setIfInBounds i t)).toList = (l.foldl setBody P).toList.set i t
  | [], P, _ => by simp
  | p :: l, P, h => by
    have hp : p.1 ≠ i := h p List.mem_cons_self
    have hc : (P.setIfInBounds i t).setIfInBounds p.1 p.2 =
        (P.setIfInBounds p.1 p.2).setIfInBounds i t := by
      apply Array.toList_inj.mp
      simp only [Array.toList_setIfInBounds]
      exact List.set_comm _ _ (Ne.symm hp)
    simp only [List.foldl_cons, setBody]
    rw [hc]
    exact foldl_setBody_set i t l _ fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem ofList_eq (l : List (ℕ × Term)) :
    MachineProgram.ofList l =
      l.foldl setBody (Array.replicate ((l.map (·.1)).foldr max 0 + 1) (.literal (.nat 0))) :=
  rfl

theorem size_foldl_setBody : ∀ (l : List (ℕ × Term)) (P : Array Term),
    (l.foldl setBody P).size = P.size
  | [], _ => rfl
  | p :: l, P => by
    simp only [List.foldl_cons]
    rw [size_foldl_setBody l, Array.size_setIfInBounds]

/-! ## The fixed parts -/

/-- The placeholder of `MachineProgram.ofList` at an index no body fills. -/
abbrev blankBody : Term := .literal (.nat 0)

theorem bodiesCodeLength_replicate_blank : ∀ (start n : ℕ),
    bodiesCodeLength start (List.replicate n blankBody) = 5 * n
  | _, 0 => rfl
  | start, n + 1 => by
    simp only [List.replicate_succ, bodiesCodeLength]
    have hb : termCodeLength start blankBody = 5 := by
      simp [termCodeLength, valueCodeLength, natCodeLength_small]
    rw [hb, bodiesCodeLength_replicate_blank (start + 1) n]
    omega

theorem bodiesCodeLength_foldl_setBody_le : ∀ (l : List (ℕ × Term)) (P : Array Term),
    bodiesCodeLength 0 (l.foldl setBody P).toList ≤
      bodiesCodeLength 0 P.toList + (l.map fun p ↦ termCodeLength p.1 p.2).sum
  | [], P => by simp
  | p :: l, P => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ih := bodiesCodeLength_foldl_setBody_le l (setBody P p)
    have hs : bodiesCodeLength 0 (setBody P p).toList ≤
        bodiesCodeLength 0 P.toList + termCodeLength p.1 p.2 := by
      simpa only [setBody, Array.toList_setIfInBounds, Nat.zero_add] using
        bodiesCodeLength_set_le p.2 0 p.1 P.toList
    omega

private def natCodeBound (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n < 4 then 5
  else if n < 16 then 9
  else if n < 256 then 17
  else if n < 65536 then 33
  else if n < 2 ^ 32 then 65
  else if n < 2 ^ 64 then 129
  else 2 * n.log2 + 3

private theorem natCodeLength_le_bound (n : ℕ) : natCodeLength n ≤ natCodeBound n := by
  unfold natCodeBound
  split_ifs with h0 h4 h16 h256 h65536 h32 h64
  · simp [natCodeLength, h0]
  · exact natCodeLength_le (k := 2) (by omega)
  · exact natCodeLength_le (k := 4) (by omega)
  · exact natCodeLength_le (k := 8) (by omega)
  · exact natCodeLength_le (k := 16) (by omega)
  · exact natCodeLength_le (k := 32) (by omega)
  · exact natCodeLength_le (k := 64) (by omega)
  · simp [natCodeLength, h0]

private def indexCodeBound (self f : ℕ) : ℕ :=
  1 + natCodeBound (if self ≤ f then f - self else self - f)

private theorem indexCodeLength_le_bound (self f : ℕ) :
    indexCodeLength self f ≤ indexCodeBound self f :=
  Nat.add_le_add_left (natCodeLength_le_bound _) 1

mutual

private def valueCodeBound (self : ℕ) : MachineValue → ℕ
  | .nat n => 1 + natCodeBound n
  | .constructor tag fields =>
    3 + natCodeBound tag + natCodeBound fields.length + valuesCodeBound self fields
  | .array entries =>
    5 + natCodeBound entries.toList.length + valuesCodeBound self entries.toList
  | .closure f captured =>
    5 + indexCodeBound self f + natCodeBound captured.length + valuesCodeBound self captured

private def valuesCodeBound (self : ℕ) : List MachineValue → ℕ
  | [] => 0
  | v :: vs => valueCodeBound self v + valuesCodeBound self vs

end

mutual

private theorem valueCodeLength_le_bound (self : ℕ) :
    ∀ v : MachineValue, valueCodeLength self v ≤ valueCodeBound self v
  | .nat n => by
    simp only [valueCodeLength, valueCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound n; omega
  | .constructor tag fields => by
    simp only [valueCodeLength, valueCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound tag
    have := natCodeLength_le_bound fields.length
    have := valuesCodeLength_le_bound self fields
    omega
  | .array entries => by
    simp only [valueCodeLength, valueCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound entries.toList.length
    have := valuesCodeLength_le_bound self entries.toList
    omega
  | .closure f captured => by
    simp only [valueCodeLength, valueCodeBound, natCodeLength_small]
    have := indexCodeLength_le_bound self f
    have := natCodeLength_le_bound captured.length
    have := valuesCodeLength_le_bound self captured
    omega

private theorem valuesCodeLength_le_bound (self : ℕ) :
    ∀ vs : List MachineValue, valuesCodeLength self vs ≤ valuesCodeBound self vs
  | [] => le_rfl
  | v :: vs => Nat.add_le_add (valueCodeLength_le_bound self v) (valuesCodeLength_le_bound self vs)

end

mutual

private def termCodeBound (self : ℕ) : Term → ℕ
  | .position i => 1 + natCodeBound i
  | .literal v => 3 + valueCodeBound self v
  | .primitive o ts =>
    5 + natCodeBound (operationIndex o) + natCodeBound ts.length + termsCodeBound self ts
  | .constructor tag ts =>
    5 + natCodeBound tag + natCodeBound ts.length + termsCodeBound self ts
  | .field i t => 7 + natCodeBound i + termCodeBound self t
  | .case t alts =>
    7 + termCodeBound self t + natCodeBound alts.length + termsCodeBound self alts
  | .letIn t b => 7 + termCodeBound self t + termCodeBound self b
  | .call f ts => 7 + indexCodeBound self f + natCodeBound ts.length + termsCodeBound self ts
  | .closure f ts => 9 + indexCodeBound self f + natCodeBound ts.length + termsCodeBound self ts
  | .applyClosure t ts =>
    9 + termCodeBound self t + natCodeBound ts.length + termsCodeBound self ts

private def termsCodeBound (self : ℕ) : List Term → ℕ
  | [] => 0
  | t :: ts => termCodeBound self t + termsCodeBound self ts

end

mutual

private theorem termCodeLength_le_bound (self : ℕ) :
    ∀ t : Term, termCodeLength self t ≤ termCodeBound self t
  | .position i => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound i; omega
  | .literal v => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := valueCodeLength_le_bound self v; omega
  | .primitive o ts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound (operationIndex o)
    have := natCodeLength_le_bound ts.length
    have := termsCodeLength_le_bound self ts
    omega
  | .constructor tag ts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound tag
    have := natCodeLength_le_bound ts.length
    have := termsCodeLength_le_bound self ts
    omega
  | .field i t => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := natCodeLength_le_bound i
    have := termCodeLength_le_bound self t
    omega
  | .case t alts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := termCodeLength_le_bound self t
    have := natCodeLength_le_bound alts.length
    have := termsCodeLength_le_bound self alts
    omega
  | .letIn t b => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := termCodeLength_le_bound self t
    have := termCodeLength_le_bound self b
    omega
  | .call f ts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := indexCodeLength_le_bound self f
    have := natCodeLength_le_bound ts.length
    have := termsCodeLength_le_bound self ts
    omega
  | .closure f ts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := indexCodeLength_le_bound self f
    have := natCodeLength_le_bound ts.length
    have := termsCodeLength_le_bound self ts
    omega
  | .applyClosure t ts => by
    simp only [termCodeLength, termCodeBound, natCodeLength_small]
    have := termCodeLength_le_bound self t
    have := natCodeLength_le_bound ts.length
    have := termsCodeLength_le_bound self ts
    omega

private theorem termsCodeLength_le_bound (self : ℕ) :
    ∀ ts : List Term, termsCodeLength self ts ≤ termsCodeBound self ts
  | [] => le_rfl
  | t :: ts => Nat.add_le_add (termCodeLength_le_bound self t) (termsCodeLength_le_bound self ts)

end

private theorem sum_termCodeLength_le_bound : ∀ l : List (ℕ × Term),
    (l.map fun p ↦ termCodeLength p.1 p.2).sum ≤ (l.map fun p ↦ termCodeBound p.1 p.2).sum
  | [] => le_rfl
  | p :: l => Nat.add_le_add (termCodeLength_le_bound p.1 p.2) (sum_termCodeLength_le_bound l)

private def depsStatsAcc (acc : Bool × ℕ × ℕ) (l : List (ℕ × Term)) : Bool × ℕ × ℕ :=
  l.foldl (fun a p ↦ (a.1 && (p.1 != 0), max a.2.1 p.1, a.2.2 + termCodeBound p.1 p.2)) acc

private theorem depsStatsAcc_eq : ∀ (l : List (ℕ × Term)) (b : Bool) (m s : ℕ),
    depsStatsAcc (b, m, s) l =
      (b && l.all (fun p ↦ p.1 != 0),
       max m ((l.map (·.1)).foldr max 0),
       s + (l.map fun p ↦ termCodeBound p.1 p.2).sum)
  | [], b, m, s => by simp [depsStatsAcc]
  | p :: l, b, m, s => by
    simp only [depsStatsAcc, List.foldl_cons]
    change depsStatsAcc _ l = _
    rw [depsStatsAcc_eq l]
    simp only [List.all_cons, List.map_cons, List.foldr_cons, List.sum_cons, Bool.and_assoc,
      Nat.max_assoc, Nat.add_assoc]

private theorem foldr_max_append : ∀ (a b : List ℕ),
    (a ++ b).foldr max 0 = max (a.foldr max 0) (b.foldr max 0)
  | [], b => by simp
  | x :: a, b => by
    simp only [List.cons_append, List.foldr_cons, foldr_max_append a b, Nat.max_assoc]

private theorem depsStatsAcc_split (k : ℕ) (l : List (ℕ × Term)) :
    depsStatsAcc (true, 0, 0) l =
      let a := depsStatsAcc (true, 0, 0) (l.take k)
      let b := depsStatsAcc (true, 0, 0) (l.drop k)
      (a.1 && b.1, max a.2.1 b.2.1, a.2.2 + b.2.2) := by
  have h : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  conv_lhs => rw [h]
  simp only [depsStatsAcc_eq, List.all_append, List.map_append, foldr_max_append, List.sum_append,
    Bool.true_and, Nat.zero_max, Nat.zero_add]

/-- The tree extractor's compiled functions at their indices, without the entry, a node's decoding
and the decoding at a digest. -/
def treeFixed : Array Term :=
  treePartsC.costDeps.foldl setBody
    (Array.replicate ((0 :: decodeIdx :: decodeAtIdx :: treePartsC.costDeps.map (·.1)).foldr max 0 + 1)
      blankBody)

/-- The node extractor's compiled functions at their indices, without the entry. -/
def nodeFixed : Array Term :=
  nodeExtractNC.costDeps.foldl setBody
    (Array.replicate ((0 :: nodeExtractNC.costDeps.map (·.1)).foldr max 0 + 1) blankBody)

private theorem nodeChunk0_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 0).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 60000 := by decide +kernel

private theorem nodeChunk1_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 100).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 60000 := by decide +kernel

private theorem nodeChunk2_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 200).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 60000 := by decide +kernel

private theorem nodeChunk3_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 300).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 90000 := by decide +kernel

private theorem nodeChunk4_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 400).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 90000 := by decide +kernel

private theorem nodeChunk5_ok :
    let s := depsStatsAcc (true, 0, 0) ((nodeExtractNC.costDeps.drop 500).take 100)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 65000 := by decide +kernel

private theorem nodeChunk6_ok :
    let s := depsStatsAcc (true, 0, 0) (nodeExtractNC.costDeps.drop 600)
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 60000 := by decide +kernel

private theorem depsStatsAcc_split_ok {k B₁ B₂ : ℕ} {l : List (ℕ × Term)}
    (h1 : let s := depsStatsAcc (true, 0, 0) (l.take k)
      s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ B₁)
    (h2 : let s := depsStatsAcc (true, 0, 0) (l.drop k)
      s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ B₂) :
    let s := depsStatsAcc (true, 0, 0) l
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ B₁ + B₂ := by
  dsimp only at h1 h2 ⊢
  rw [depsStatsAcc_split k l]
  dsimp only
  refine ⟨by simp [h1.1, h2.1], ?_, ?_⟩ <;> omega

private theorem nodeDepsStats_ok :
    let s := depsStatsAcc (true, 0, 0) nodeExtractNC.costDeps
    s.1 = true ∧ s.2.1 + 1 < 2 ^ 15 ∧ s.2.2 ≤ 2 ^ 19 := by
  have h56 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps.drop 500)
    nodeChunk5_ok (by simpa [List.drop_drop] using nodeChunk6_ok)
  have h46 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps.drop 400)
    nodeChunk4_ok (by simpa [List.drop_drop] using h56)
  have h36 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps.drop 300)
    nodeChunk3_ok (by simpa [List.drop_drop] using h46)
  have h26 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps.drop 200)
    nodeChunk2_ok (by simpa [List.drop_drop] using h36)
  have h16 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps.drop 100)
    nodeChunk1_ok (by simpa [List.drop_drop] using h26)
  have h06 := depsStatsAcc_split_ok (k := 100) (l := nodeExtractNC.costDeps)
    (by simpa [List.drop_zero] using nodeChunk0_ok) h16
  exact ⟨h06.1, h06.2.1, le_trans h06.2.2 (by norm_num)⟩

theorem treeParts_indices :
    (treePartsC.costDeps.all fun p ↦ p.1 != 0 && p.1 != decodeIdx && p.1 != decodeAtIdx) = true := by
  decide +kernel

theorem nodeParts_indices : (nodeExtractNC.costDeps.all fun p ↦ p.1 != 0) = true := by
  have h := nodeDepsStats_ok.1
  rw [depsStatsAcc_eq] at h
  simpa using h

theorem treeFixed_size : treeFixed.size = nodeExtractorIdx := by
  rw [treeFixed, size_foldl_setBody, Array.size_replicate]
  decide +kernel

theorem nodeExtractorIdx_lt : nodeExtractorIdx < 2 ^ 15 := by decide +kernel

theorem treeFixed_bits : bodiesCodeLength 0 treeFixed.toList ≤ 2 ^ 17 := by
  refine (bodiesCodeLength_foldl_setBody_le _ _).trans ?_
  rw [Array.toList_replicate, bodiesCodeLength_replicate_blank]
  have h1 : (0 :: decodeIdx :: decodeAtIdx :: treePartsC.costDeps.map (·.1)).foldr max 0 + 1 <
      2 ^ 12 := by
    have hs : treeFixed.size = nodeExtractorIdx := treeFixed_size
    rw [treeFixed, size_foldl_setBody, Array.size_replicate] at hs
    rw [hs]
    decide +kernel
  have h2b : (treePartsC.costDeps.map fun p ↦ termCodeBound p.1 p.2).sum ≤ 2 ^ 16 := by
    decide +kernel
  have h2 := (sum_termCodeLength_le_bound treePartsC.costDeps).trans h2b
  omega

theorem nodeFixed_size : nodeFixed.size < 2 ^ 15 := by
  rw [nodeFixed, size_foldl_setBody, Array.size_replicate]
  have h := nodeDepsStats_ok.2.1
  rw [depsStatsAcc_eq] at h
  simpa [List.foldr_cons] using h

theorem nodeFixed_bits : bodiesCodeLength 0 nodeFixed.toList ≤ 2 ^ 20 := by
  refine (bodiesCodeLength_foldl_setBody_le _ _).trans ?_
  rw [Array.toList_replicate, bodiesCodeLength_replicate_blank]
  have h1 : (0 :: nodeExtractNC.costDeps.map (·.1)).foldr max 0 + 1 < 2 ^ 15 := by
    have hs := nodeFixed_size
    rwa [nodeFixed, size_foldl_setBody, Array.size_replicate] at hs
  have h2b : (nodeExtractNC.costDeps.map fun p ↦ termCodeBound p.1 p.2).sum ≤ 2 ^ 19 := by
    have h := nodeDepsStats_ok.2.2
    rw [depsStatsAcc_eq] at h
    simpa using h
  have h2 := (sum_termCodeLength_le_bound nodeExtractNC.costDeps).trans h2b
  omega

theorem preparation_bits : Prepare.preparationProgram.bits ≤ 2 ^ 15 := by
  rw [bits_eq, Prepare.preparationProgram, ofList_eq]
  refine (Nat.add_le_add_left (bodiesCodeLength_foldl_setBody_le _ _) _).trans ?_
  rw [Array.length_toList, size_foldl_setBody, Array.size_replicate,
    Array.toList_replicate, bodiesCodeLength_replicate_blank]
  have h1 : (Prepare.preparationBodies.map (·.1)).foldr max 0 + 1 = 1307 := by decide +kernel
  have h2b : (Prepare.preparationBodies.map fun p ↦ termCodeBound p.1 p.2).sum ≤ 26000 := by
    decide +kernel
  have h2 := (sum_termCodeLength_le_bound Prepare.preparationBodies).trans h2b
  rw [h1]
  have hnat : natCodeLength 1307 ≤ 23 := natCodeLength_le (k := 11) (by norm_num)
  omega

theorem preparation_length : Prepare.preparationProgram.toList.length < 2 ^ 12 := by
  rw [Prepare.preparationProgram, ofList_eq, Array.length_toList, size_foldl_setBody,
    Array.size_replicate]
  decide +kernel

theorem recordsWriter_bits : recordsWriter.bits ≤ 2 ^ 11 := by
  rw [bits_eq]
  decide +kernel

theorem recordsChecker_bits : recordsChecker.bits ≤ 2 ^ 11 := by
  rw [bits_eq]
  decide +kernel

theorem recordsWriter_length : recordsWriter.toList.length < 2 ^ 5 := by decide +kernel

theorem recordsChecker_length : recordsChecker.toList.length < 2 ^ 5 := by decide +kernel

/-! ## The two literals -/

theorem natCodeLength_lt_pow {n k : ℕ} (h : n < 2 ^ k) : natCodeLength n ≤ 2 * k + 1 :=
  natCodeLength_le h

theorem valuesCodeLength_le {self c : ℕ} : ∀ {vs : List MachineValue},
    (∀ v ∈ vs, valueCodeLength self v ≤ c) → valuesCodeLength self vs ≤ c * vs.length
  | [], _ => by simp [valuesCodeLength]
  | v :: vs, h => by
    have h1 := h v List.mem_cons_self
    have h2 := valuesCodeLength_le (vs := vs) fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
    simp only [valuesCodeLength, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem valueCodeLength_ofList (self : ℕ) {c : ℕ} : ∀ {vs : List MachineValue},
    (∀ v ∈ vs, valueCodeLength self v ≤ c) →
      valueCodeLength self (MachineValue.ofList vs) ≤ 5 + (c + 11) * vs.length
  | [], _ => by simp [MachineValue.ofList, valueCodeLength, valuesCodeLength, natCodeLength_small]
  | v :: vs, h => by
    have h1 := h v List.mem_cons_self
    have h2 := valueCodeLength_ofList self (vs := vs) fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
    simp only [MachineValue.ofList, valueCodeLength, valuesCodeLength, List.length_cons,
      List.length_nil, Nat.reduceAdd, natCodeLength_small]
    rw [Nat.mul_succ]
    omega

theorem valueCodeLength_nat_lt {self n k : ℕ} (h : n < 2 ^ k) :
    valueCodeLength self (.nat n) ≤ 2 * k + 2 := by
  have := natCodeLength_le h
  simp only [valueCodeLength, natCodeLength_small]
  omega

theorem valueCodeLength_K (self : ℕ) (a : K) : valueCodeLength self (encodeValue a) ≤ 130 :=
  valueCodeLength_nat_lt (k := 64) a.lane.toNat_lt

theorem valueCodeLength_E (self : ℕ) (x : E) : valueCodeLength self (encodeValue x) ≤ 410 := by
  have h0 := valueCodeLength_K self (x.limb 0)
  have h1 := valueCodeLength_K self (x.limb 1)
  have h2 := valueCodeLength_K self (x.limb 2)
  show valueCodeLength self (.constructor 0 [encodeValue (x.limb 0), encodeValue (x.limb 1),
    encodeValue (x.limb 2)]) ≤ 410
  simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
  omega

theorem valueCodeLength_tag (self tag : ℕ) (h : tag < 4) :
    valueCodeLength self (.constructor tag []) ≤ 9 := by
  have := natCodeLength_le (k := 2) (by omega : tag < 2 ^ 2)
  simp only [valueCodeLength, valuesCodeLength, List.length_nil, natCodeLength_small]
  omega

/-- **An instruction's encoding** takes at most `2^11` bits. -/
theorem valueCodeLength_instruction (self : ℕ) (ins : LeanIsaInstruction) :
    valueCodeLength self (encodeValue ins) ≤ 2 ^ 11 := by
  have hK := valueCodeLength_K self
  cases ins with
  | xor a b c =>
    have := hK a; have := hK b; have := hK c
    show valueCodeLength self (.constructor 0 [encodeValue a, encodeValue b, encodeValue c]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega
  | mulNative a b c =>
    have := hK a; have := hK b; have := hK c
    show valueCodeLength self (.constructor 1 [encodeValue a, encodeValue b, encodeValue c]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega
  | setConstant o k =>
    have := hK o; have := valueCodeLength_E self k
    show valueCodeLength self (.constructor 2 [encodeValue o, encodeValue k]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega
  | deref a b c m =>
    have := hK a; have := hK b; have := hK c
    have hm : valueCodeLength self (encodeValue m) ≤ 9 := by
      cases m <;> exact valueCodeLength_tag self _ (by decide)
    show valueCodeLength self
      (.constructor 3 [encodeValue a, encodeValue b, encodeValue c, encodeValue m]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega
  | jump a b c =>
    have := hK a; have := hK b; have := hK c
    show valueCodeLength self (.constructor 4 [encodeValue a, encodeValue b, encodeValue c]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega
  | keccak om t b c o i j n =>
    have := hK t; have := hK b; have := hK c; have := hK o
    have hi : valueCodeLength self (encodeValue i) ≤ 9 := by
      cases i <;> exact valueCodeLength_tag self _ (by decide)
    have hj : valueCodeLength self (encodeValue j) ≤ 9 := by
      cases j <;> exact valueCodeLength_tag self _ (by decide)
    have hn : valueCodeLength self (encodeValue n) ≤ 9 := by
      cases n <;> exact valueCodeLength_tag self _ (by decide)
    have hom : valueCodeLength self (encodeFiniteFunction om) ≤ 540 := by
      have hs : valuesCodeLength self (List.ofFn fun i ↦ encodeValue (om i)) ≤ 130 * 4 := by
        refine (valuesCodeLength_le (c := 130) ?_).trans (by rw [List.length_ofFn])
        intro v hv
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact hK _
      simp only [encodeFiniteFunction, valueCodeLength, Array.toList_ofFn, List.length_ofFn,
        natCodeLength_small]
      omega
    show valueCodeLength self
      (.constructor 5 [encodeFiniteFunction om, encodeValue t, encodeValue b, encodeValue c,
        encodeValue o, encodeValue i, encodeValue j, encodeValue n]) ≤ _
    simp only [valueCodeLength, valuesCodeLength, List.length_cons, List.length_nil,
      Nat.reduceAdd, natCodeLength_small]
    omega

theorem length_toBytes_K (k : K) : k.toBytes.length = 8 := by simp [K.toBytes]

/-- **The guest program's encoding** takes at most `2^42` bits. -/
theorem valueCodeLength_program (self : ℕ) (prog : LeanIsaProgram) :
    valueCodeLength self (encodeValue prog) ≤ 2 ^ 42 := by
  have hlog := prog.logSize_le
  unfold maxLogBytecode at hlog
  have hn : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlog
  have hs : valuesCodeLength self (List.ofFn fun i ↦ encodeValue (prog.instructions i)) ≤
      2 ^ 11 * 2 ^ 30 := by
    refine (valuesCodeLength_le (c := 2 ^ 11) ?_).trans ?_
    · intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact valueCodeLength_instruction self _
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_left _ hn
  have h1 := valueCodeLength_nat_lt (self := self) (k := 5) (by omega : prog.logSize < 2 ^ 5)
  have h2 := natCodeLength_le (k := 31) (by omega : 2 ^ prog.logSize < 2 ^ 31)
  show valueCodeLength self
    (.constructor 0 [.nat prog.logSize, encodeFiniteFunction prog.instructions]) ≤ _
  simp only [valueCodeLength, valuesCodeLength, encodeFiniteFunction, Array.toList_ofFn,
    List.length_ofFn, List.length_cons, List.length_nil, Nat.reduceAdd, natCodeLength_small]
    at hs h1 ⊢
  omega

/-- **The encoding of the guest program's IV input** takes at most `2^43` bits. -/
theorem valueCodeLength_ivInput (self : ℕ) (prog : LeanIsaProgram) :
    valueCodeLength self (encodeValue (ivInput prog)) ≤ 2 ^ 43 := by
  have hlen : (ivInput prog).length ≤ 2 ^ 38 := by
    have h9 : Verifier.versionTag.length = 9 := by
      simp [Verifier.versionTag]
      decide +kernel
    have hl : (bytecodeWords prog).length ≤ 2 ^ 34 := by
      rw [Bounds.bytecodeWords_length]
      have h := prog.logSize_le
      unfold maxLogBytecode at h
      calc 16 * 2 ^ prog.logSize ≤ 16 * 2 ^ 30 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
        _ = 2 ^ 34 := by norm_num
    have : (ivInput prog).length = 9 + 8 * (bytecodeWords prog).length := by
      simp only [ivInput, List.length_append, h9, List.length_flatMap, length_toBytes_K,
        List.map_const', List.sum_replicate, smul_eq_mul]
      ring
    omega
  have hb : ∀ v ∈ (ivInput prog).map encodeValue, valueCodeLength self v ≤ 18 := by
    intro v hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
    exact valueCodeLength_nat_lt (k := 8) b.toNat_lt
  have := valueCodeLength_ofList self hb
  rw [List.length_map] at this
  show valueCodeLength self (MachineValue.ofList ((ivInput prog).map encodeValue)) ≤ _
  omega

/-! ## Codes of shifted and appended bodies -/

theorem bodiesCodeLength_shift (k start : ℕ) (ts : List Term) :
    bodiesCodeLength (start + k) (ts.map (Term.shift k)) = bodiesCodeLength start ts := by
  rw [← bodiesCode_length_eq, ← bodiesCode_length_eq, bodiesCode_shift]

theorem bodiesCodeLength_append (start : ℕ) (xs ys : List Term) :
    bodiesCodeLength start (xs ++ ys) =
      bodiesCodeLength start xs + bodiesCodeLength (start + xs.length) ys := by
  rw [← bodiesCode_length_eq, ← bodiesCode_length_eq, ← bodiesCode_length_eq, bodiesCode_append,
    List.length_append]

theorem natCodeLength_eq_bits (n : ℕ) : natCodeLength n = 2 * n.bits.length + 1 := by
  rw [← natCode_length_eq, natCode_length]

/-! ## The oracle reduction's bits -/

/-- The entry's code at the adversary's index `a`: its code at `0`, less the index's code at `0`,
and the index's code at `a`. -/
theorem termCodeLength_forwardEntry (a : ℕ) :
    termCodeLength 0 (forwardEntry 2 1 a) + indexCodeLength 0 0 =
      termCodeLength 0 (forwardEntry 2 1 0) + indexCodeLength 0 a := by
  simp only [forwardEntry, termCodeLength, termsCodeLength]
  omega

/-- The finish's rest's code at a number of nodes, a bound and a part of at most `3`: at most its
code at `0`, `0` and the part `3`, and twice the binary digits of the number of nodes and of the
bound. -/
theorem termCode_reductionRest (nodes bound part w c e : ℕ) (hp : part ≤ 3) :
    (termCode 3 (reductionRest nodes bound part w c e)).length ≤
      (termCode 3 (reductionRest 0 0 3 w c e)).length + 2 * nodes.bits.length +
        2 * bound.bits.length := by
  have h : (natCode part).length ≤ (natCode 3).length := by
    rw [natCode_length_eq, natCode_length_eq]
    interval_cases part <;> simp only [natCodeLength_small] <;> omega
  simp only [reductionRest, termCode, termsCode, valueCode, List.length_append,
    natCode_length, List.length_cons, List.length_nil, Nat.zero_bits] at h ⊢
  omega

/-- **The oracle reduction's bits** are at most the adversary's, the bits the reduction adds
(`oracleReductionBits`), and twice the binary digits of the number of nodes and of the bound. -/
theorem bits_oracleReductionProgram_le (A E T : MachineProgram) (nodes bound part : ℕ)
    (hp : part ≤ 3) :
    (oracleReductionProgram A E T nodes bound part).bits ≤
      A.bits + oracleReductionBits E T + 2 * nodes.bits.length + 2 * bound.bits.length := by
  let c := 4 + recordsWriter.toList.length
  let p := c + recordsChecker.toList.length
  let e := p + E.toList.length
  let a := e + T.toList.length
  have hB : (oracleReductionProgram A E T nodes bound part).toList =
      [forwardEntry 2 1 a, forwardResume 2 1, reductionFinish p 3,
        reductionRest nodes bound part 4 c e] ++
        recordsWriter.toList.map (Term.shift 4) ++ recordsChecker.toList.map (Term.shift c) ++
        E.toList.map (Term.shift p) ++ T.toList.map (Term.shift e) ++
        A.toList.map (Term.shift a) := by
    simp only [oracleReductionProgram, Array.toList_append, toList_shift, List.cons_append,
      List.nil_append]
    rfl
  have hlen : (oracleReductionProgram A E T nodes bound part).toList.length =
      a + A.toList.length := by
    rw [hB]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, a, e, p, c]
  rw [bits_eq, hlen, hB, bodiesCodeLength_append, bodiesCodeLength_append,
    bodiesCodeLength_append, bodiesCodeLength_append, bodiesCodeLength_append]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [show (0 + (0 + 1 + 1 + 1 + 1) : ℕ) = 0 + 4 from rfl, bodiesCodeLength_shift,
    show 0 + (0 + 1 + 1 + 1 + 1 + recordsWriter.toList.length) = 0 + c by rfl,
    bodiesCodeLength_shift,
    show 0 + (0 + 1 + 1 + 1 + 1 + recordsWriter.toList.length + recordsChecker.toList.length) =
      0 + p by rfl, bodiesCodeLength_shift,
    show 0 + (0 + 1 + 1 + 1 + 1 + recordsWriter.toList.length + recordsChecker.toList.length +
      E.toList.length) = 0 + e by rfl, bodiesCodeLength_shift,
    show 0 + (0 + 1 + 1 + 1 + 1 + recordsWriter.toList.length + recordsChecker.toList.length +
      E.toList.length + T.toList.length) = 0 + a by rfl, bodiesCodeLength_shift]
  have hf := termCode_reductionRest nodes bound part 4 c e hp
  rw [termCode_length_eq, termCode_length_eq] at hf
  have hsum := bits_length_add_le a A.toList.length
  have hA := bits_eq A
  have hE := bits_eq E
  have hT := bits_eq T
  have hW := bits_eq recordsWriter
  have hC := bits_eq recordsChecker
  unfold oracleReductionBits
  simp only [bodiesCodeLength, termCode_length_eq, natCodeLength_eq_bits] at hA hE hT hW hC hf ⊢
  dsimp only [a, e, p, c] at hf hsum ⊢
  simp only [Nat.zero_add, Nat.reduceAdd] at hf ⊢
  omega

/-! ## The aggregation extractor's bits -/

theorem ofList_treeBodies (G : SaltedGuest) (X : NodeExtractor) :
    (MachineProgram.ofList (treeBodies G X)).toList =
      ((treeFixed.toList.set 0 ErasureTree.entryBody).set decodeIdx (decodeBody decodeAtIdx)).set
        decodeAtIdx (decodeAtBody nodeExtractorIdx (decoderIdx X) (encodeValue G.program)) := by
  have hi := List.all_eq_true.mp treeParts_indices
  have h0 : ∀ p ∈ treePartsC.costDeps, p.1 ≠ 0 := fun p hp ↦ by
    have := hi p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    exact this.1.1
  have h1 : ∀ p ∈ treePartsC.costDeps, p.1 ≠ decodeIdx := fun p hp ↦ by
    have := hi p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    exact this.1.2
  have h2 : ∀ p ∈ treePartsC.costDeps, p.1 ≠ decodeAtIdx := fun p hp ↦ by
    have := hi p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    exact this.2
  rw [ofList_eq, treeBodies, List.foldl_cons, List.foldl_cons, List.foldl_cons]
  rw [foldl_setBody_set _ _ _ _ h2, foldl_setBody_set _ _ _ _ h1, foldl_setBody_set _ _ _ _ h0]
  rfl

theorem nodeProgramOf_toList (prog : LeanIsaProgram) :
    (nodeProgramOf prog).toList =
      nodeFixed.toList.set 0 (nodeEntryBody (encodeValue (ivInput prog)) (encodeValue prog)) := by
  have hi := List.all_eq_true.mp nodeParts_indices
  have h0 : ∀ p ∈ nodeExtractNC.costDeps, p.1 ≠ 0 := fun p hp ↦ by
    simpa only [bne_iff_ne] using hi p hp
  rw [nodeProgramOf, ofList_eq, nodeBodies, List.foldl_cons, foldl_setBody_set _ _ _ _ h0]
  rfl

theorem nodeProgramOf_size (prog : LeanIsaProgram) :
    Array.size (nodeProgramOf prog) = nodeFixed.size := by
  rw [← Array.length_toList (xs := nodeProgramOf prog), ← Array.length_toList (xs := nodeFixed),
    nodeProgramOf_toList, List.length_set]

theorem treeBodies_length (G : SaltedGuest) (X : NodeExtractor) :
    (MachineProgram.ofList (treeBodies G X)).toList.length = nodeExtractorIdx := by
  rw [ofList_treeBodies, List.length_set, List.length_set, List.length_set, Array.length_toList,
    treeFixed_size]

theorem termCodeLength_decodeAtBody (k d : ℕ) (pe : MachineValue) :
    termCodeLength decodeAtIdx (decodeAtBody k d pe) + 2 =
      termCodeLength decodeAtIdx (decodeAtBody k d (.nat 0)) + valueCodeLength decodeAtIdx pe := by
  simp only [decodeAtBody, termCodeLength, termsCodeLength, valueCodeLength, natCodeLength_small,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  omega

theorem termCodeLength_nodeEntryBody (iv pe : MachineValue) :
    termCodeLength 0 (nodeEntryBody iv pe) + 4 =
      termCodeLength 0 (nodeEntryBody (.nat 0) (.nat 0)) + valueCodeLength 0 iv +
        valueCodeLength 0 pe := by
  simp only [nodeEntryBody, termCodeLength, termsCodeLength, valueCodeLength, natCodeLength_small,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  omega

theorem entryBody_bits : termCodeLength 0 ErasureTree.entryBody ≤ 2 ^ 10 := by decide +kernel

theorem decodeBody_bits : termCodeLength decodeIdx (decodeBody decodeAtIdx) ≤ 2 ^ 10 := by
  decide +kernel

private theorem decodeAtBody_blank_of (n : ℕ) (h2 : n < 2 ^ 15) :
    termCodeLength decodeAtIdx
      (decodeAtBody nodeExtractorIdx (nodeExtractorIdx + n) (.nat 0)) ≤ 2 ^ 10 := by
  have h1 : nodeExtractorIdx = decodeAtIdx + 1 := rfl
  have h3 : natCodeLength (1 + n) ≤ 33 := natCodeLength_le (k := 16) (by omega)
  simp only [decodeAtBody, h1, termCodeLength, termsCodeLength, valueCodeLength, indexCodeLength,
    natCodeLength_small, List.length_cons, List.length_nil, Nat.reduceAdd]
  have e1 : decodeAtIdx ≤ decodeAtIdx + 1 := by omega
  have e2 : decodeAtIdx ≤ decodeAtIdx + 1 + n := by omega
  have e3 : decodeAtIdx + 1 - decodeAtIdx = 1 := by omega
  have e4 : decodeAtIdx + 1 + n - decodeAtIdx = 1 + n := by omega
  simp only [e1, e2, e3, e4, ↓reduceIte, natCodeLength_small]
  omega

theorem decodeAtBody_blank :
    termCodeLength decodeAtIdx
      (decodeAtBody nodeExtractorIdx (nodeExtractorIdx + nodeFixed.size) (.nat 0)) ≤ 2 ^ 10 :=
  decodeAtBody_blank_of nodeFixed.size nodeFixed_size

theorem nodeEntryBody_blank : termCodeLength 0 (nodeEntryBody (.nat 0) (.nat 0)) ≤ 2 ^ 10 := by
  decide +kernel

theorem forwardResume_bits : termCodeLength 1 (forwardResume 2 1) ≤ 2 ^ 10 := by decide +kernel

theorem forwardEntry_blank : termCodeLength 0 (forwardEntry 2 1 0) ≤ 2 ^ 10 := by decide +kernel

theorem reductionFinish_bits :
    termCodeLength 2 (reductionFinish (4 + recordsWriter.toList.length +
      recordsChecker.toList.length) 3) ≤ 2 ^ 10 := by
  decide +kernel

theorem reductionRest_bits (e : ℕ) (he : e < 2 ^ 20) :
    termCodeLength 3 (reductionRest 0 0 3 4 (4 + recordsWriter.toList.length) e) ≤ 2 ^ 10 := by
  have hc := recordsWriter_length
  have h1 := natCodeLength_le (show e - 3 < 2 ^ 20 by omega)
  have h2 := natCodeLength_le (show 3 - e < 2 ^ 2 by omega)
  have h3 := natCodeLength_le (show 4 + recordsWriter.toList.length - 3 < 2 ^ 6 by omega)
  have h4 := natCodeLength_le (show 4 - 3 < 2 ^ 1 by omega)
  simp only [reductionRest, termCodeLength, termsCodeLength, valueCodeLength, indexCodeLength,
    natCodeLength_small, List.length_cons, List.length_nil, Nat.reduceAdd]
  split_ifs <;> omega

/-- **The aggregation extractor's program** has at most the guest decoder's bits and `2^45`. -/
theorem bits_treeProgramOf_le (G : SaltedGuest) (S : ℕ) (hD : G.decoder.bits ≤ 2 ^ 64) :
    (treeProgramOf G (nodeExtractorOf G S)).bits ≤ G.decoder.bits + 2 ^ 45 ∧
      (treeProgramOf G (nodeExtractorOf G S)).toList.length < 2 ^ 65 := by
  let X := nodeExtractorOf G S
  have hX : X.program = nodeProgramOf G.program := nodeExtractorOf_program G S
  have hD' := bits_eq G.decoder
  have hDl := length_le_bodiesCodeLength 0 G.decoder.toList
  have hT : (treeProgramOf G X).toList =
      (MachineProgram.ofList (treeBodies G X)).toList ++
        X.program.toList.map (Term.shift nodeExtractorIdx) ++
        G.decoder.toList.map (Term.shift (decoderIdx X)) := by
    simp only [treeProgramOf, Array.toList_append, toList_shift]
  have hsz : (nodeProgramOf G.program).toList.length = nodeFixed.size := by
    rw [Array.length_toList, nodeProgramOf_size]
  have hnf := nodeFixed_size
  have hni := nodeExtractorIdx_lt
  have hlen : (treeProgramOf G X).toList.length < 2 ^ 65 := by
    rw [hT]
    simp only [List.length_append, List.length_map, treeBodies_length, hX, hsz]
    omega
  refine ⟨?_, hlen⟩
  have hdi : 0 + (nodeExtractorIdx + X.program.toList.length) = 0 + decoderIdx X := by
    simp only [decoderIdx, nodeExtractorIdx, decodeAtIdx, decodeIdx, Array.length_toList]
  rw [bits_eq, hT, bodiesCodeLength_append, bodiesCodeLength_append]
  simp only [List.length_append, List.length_map, treeBodies_length]
  rw [bodiesCodeLength_shift, hdi, bodiesCodeLength_shift]
  have hlen' : nodeExtractorIdx + X.program.toList.length + G.decoder.toList.length < 2 ^ 65 := by
    rw [hX, hsz]
    omega
  have hl := natCodeLength_le hlen'
  -- The tree extractor's bodies.
  have h1 : bodiesCodeLength 0 (MachineProgram.ofList (treeBodies G X)).toList ≤
      2 ^ 17 + termCodeLength 0 ErasureTree.entryBody +
        termCodeLength decodeIdx (decodeBody decodeAtIdx) +
        termCodeLength decodeAtIdx
          (decodeAtBody nodeExtractorIdx (decoderIdx X) (encodeValue G.program)) := by
    rw [ofList_treeBodies]
    have a1 := bodiesCodeLength_set_le (decodeAtBody nodeExtractorIdx (decoderIdx X)
      (encodeValue G.program)) 0 decodeAtIdx ((treeFixed.toList.set 0 ErasureTree.entryBody).set
        decodeIdx (decodeBody decodeAtIdx))
    have a2 := bodiesCodeLength_set_le (decodeBody decodeAtIdx) 0 decodeIdx
      (treeFixed.toList.set 0 ErasureTree.entryBody)
    have a3 := bodiesCodeLength_set_le ErasureTree.entryBody 0 0 treeFixed.toList
    have hb := treeFixed_bits
    simp only [Nat.zero_add] at a1 a2 a3 ⊢
    omega
  have hdIdx : decoderIdx X = nodeExtractorIdx + nodeFixed.size := by
    simp only [decoderIdx, hX, nodeProgramOf_size]
  have e2 := termCodeLength_decodeAtBody nodeExtractorIdx (decoderIdx X) (encodeValue G.program)
  rw [hdIdx] at e2 h1
  have b1 := entryBody_bits
  have b2 := decodeBody_bits
  have b3 := decodeAtBody_blank
  have v2 := valueCodeLength_program decodeAtIdx G.program
  -- The node extractor's bodies.
  have h2 : bodiesCodeLength 0 X.program.toList ≤ 2 ^ 20 +
      termCodeLength 0 (nodeEntryBody (encodeValue (ivInput G.program)) (encodeValue G.program)) := by
    rw [hX, nodeProgramOf_toList]
    have := bodiesCodeLength_set_le (nodeEntryBody (encodeValue (ivInput G.program))
      (encodeValue G.program)) 0 0 nodeFixed.toList
    have hb := nodeFixed_bits
    simp only [Nat.zero_add] at this ⊢
    omega
  have e3 := termCodeLength_nodeEntryBody (encodeValue (ivInput G.program)) (encodeValue G.program)
  have b4 := nodeEntryBody_blank
  have v1 := valueCodeLength_ivInput 0 G.program
  have v3 := valueCodeLength_program 0 G.program
  omega

/-- **The bits the oracle reduction adds** at the preparation's program and the aggregation
extractor are at most the guest decoder's bits and `2^46`. -/
theorem oracleReductionBits_le (G : SaltedGuest) (S : ℕ) (hD : G.decoder.bits ≤ 2 ^ 64) :
    oracleReductionBits Prepare.preparationProgram (treeProgramOf G (nodeExtractorOf G S)) ≤
      G.decoder.bits + 2 ^ 46 := by
  obtain ⟨hT, hlen⟩ := bits_treeProgramOf_le G S hD
  have hW := recordsWriter_bits
  have hC := recordsChecker_bits
  have hWl := recordsWriter_length
  have hCl := recordsChecker_length
  have hE := preparation_bits
  have hEl := preparation_length
  have ha : 4 + recordsWriter.toList.length + recordsChecker.toList.length +
      Prepare.preparationProgram.toList.length +
      (treeProgramOf G (nodeExtractorOf G S)).toList.length < 2 ^ 66 := by omega
  have hab := bits_length_le ha
  have he := termCodeLength_forwardEntry
    (4 + recordsWriter.toList.length + recordsChecker.toList.length +
      Prepare.preparationProgram.toList.length +
      (treeProgramOf G (nodeExtractorOf G S)).toList.length)
  have hi := natCodeLength_le ha
  have b1 := forwardEntry_blank
  have b2 := forwardResume_bits
  have b3 := reductionFinish_bits
  have b4 := reductionRest_bits (4 + recordsWriter.toList.length + recordsChecker.toList.length +
    Prepare.preparationProgram.toList.length) (by omega)
  unfold oracleReductionBits
  simp only [termCode_length_eq]
  simp only [indexCodeLength, Nat.zero_le, ↓reduceIte, Nat.sub_zero, natCodeLength_small] at he
  omega

/-! ## Bits from size -/

/-- **A distance within `w` binary digits**: the function index `f` is fewer than `2^w` indices
from `self`. -/
def IndexWithin (self w f : ℕ) : Prop := f - self < 2 ^ w ∧ self - f < 2 ^ w

mutual

/-- **A value's numbers within `w` binary digits**, besides its natural numbers: every tag, count
of fields, entries or captured values, and closure's distance from the function `self`. -/
def ValueWithin (self w : ℕ) : MachineValue → Prop
  | .nat _ => True
  | .constructor tag fields => tag < 2 ^ w ∧ fields.length < 2 ^ w ∧ ValuesWithin self w fields
  | .array entries => entries.toList.length < 2 ^ w ∧ ValuesWithin self w entries.toList
  | .closure f captured =>
    IndexWithin self w f ∧ captured.length < 2 ^ w ∧ ValuesWithin self w captured

/-- Every value's numbers within `w` binary digits. -/
def ValuesWithin (self w : ℕ) : List MachineValue → Prop
  | [] => True
  | v :: vs => ValueWithin self w v ∧ ValuesWithin self w vs

end

mutual

/-- **A term's numbers within `w` binary digits**, in the body of function `self`, besides the
natural numbers of its literals: every position, tag, field index, count of parts and function
index's distance from `self`. -/
def TermWithin (self w : ℕ) : Term → Prop
  | .position i => i < 2 ^ w
  | .literal v => ValueWithin self w v
  | .primitive _ ts => ts.length < 2 ^ w ∧ TermsWithin self w ts
  | .constructor tag ts => tag < 2 ^ w ∧ ts.length < 2 ^ w ∧ TermsWithin self w ts
  | .field i t => i < 2 ^ w ∧ TermWithin self w t
  | .case t alts => TermWithin self w t ∧ alts.length < 2 ^ w ∧ TermsWithin self w alts
  | .letIn t b => TermWithin self w t ∧ TermWithin self w b
  | .call f ts => IndexWithin self w f ∧ ts.length < 2 ^ w ∧ TermsWithin self w ts
  | .closure f ts => IndexWithin self w f ∧ ts.length < 2 ^ w ∧ TermsWithin self w ts
  | .applyClosure t ts => TermWithin self w t ∧ ts.length < 2 ^ w ∧ TermsWithin self w ts

/-- Every term's numbers within `w` binary digits. -/
def TermsWithin (self w : ℕ) : List Term → Prop
  | [] => True
  | t :: ts => TermWithin self w t ∧ TermsWithin self w ts

end

/-- Bodies at the indices `start`, `start + 1`, … with their numbers within `w` binary digits. -/
def BodiesWithin (w : ℕ) : ℕ → List Term → Prop
  | _, [] => True
  | start, t :: ts => TermWithin start w t ∧ BodiesWithin w (start + 1) ts

theorem indexCodeLength_le {self w f : ℕ} (h : IndexWithin self w f) :
    indexCodeLength self f ≤ 2 * w + 2 := by
  unfold indexCodeLength
  split
  · have := natCodeLength_le h.1
    omega
  · have := natCodeLength_le h.2
    omega

theorem valueCodeLength_nat_le_size (self n : ℕ) :
    valueCodeLength self (.nat n) ≤ 130 * (MachineValue.nat n).size := by
  have h0 : natCodeLength 0 = 1 := by decide
  have hn : natCodeLength n ≤ 2 * n.log2 + 3 := by
    unfold natCodeLength
    split <;> omega
  have := Nat.lt_mul_div_succ n.log2 (show 0 < 64 by norm_num)
  simp only [valueCodeLength, MachineValue.size, limbCount]
  omega

theorem operationIndex_lt (o : PrimitiveOperation) : operationIndex o < 2 ^ 5 := by
  cases o <;> decide

mutual

theorem valueCodeLength_le_size (self w : ℕ) :
    ∀ v : MachineValue, ValueWithin self w v → valueCodeLength self v ≤ (4 * w + 130) * v.size
  | .nat n, _ => (valueCodeLength_nat_le_size self n).trans
      (Nat.mul_le_mul_right _ (by omega))
  | .constructor tag fields, ⟨ht, hl, hs⟩ => by
    have := valuesCodeLength_le_size self w fields hs
    have := natCodeLength_le ht
    have := natCodeLength_le hl
    simp only [valueCodeLength, MachineValue.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .array entries, ⟨hl, hs⟩ => by
    have := valuesCodeLength_le_size self w entries.toList hs
    have := natCodeLength_le hl
    simp only [valueCodeLength, MachineValue.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .closure f captured, ⟨hf, hl, hs⟩ => by
    have := valuesCodeLength_le_size self w captured hs
    have := indexCodeLength_le hf
    have := natCodeLength_le hl
    simp only [valueCodeLength, MachineValue.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega

theorem valuesCodeLength_le_size (self w : ℕ) :
    ∀ vs : List MachineValue, ValuesWithin self w vs →
      valuesCodeLength self vs ≤ (4 * w + 130) * MachineValue.sizeList vs
  | [], _ => by simp [valuesCodeLength, MachineValue.sizeList]
  | v :: vs, ⟨hv, hs⟩ => by
    have := valueCodeLength_le_size self w v hv
    have := valuesCodeLength_le_size self w vs hs
    simp only [valuesCodeLength, MachineValue.sizeList]
    rw [Nat.mul_add]
    omega

end

mutual

theorem termCodeLength_le_size (self w : ℕ) :
    ∀ t : Term, TermWithin self w t → termCodeLength self t ≤ (4 * w + 130) * t.size
  | .position i, h => by
    have := natCodeLength_le h
    simp only [termCodeLength, Term.size, natCodeLength_small]
    omega
  | .literal v, h => by
    have := valueCodeLength_le_size self w v h
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .primitive o ts, ⟨hl, hs⟩ => by
    have := termsCodeLength_le_size self w ts hs
    have := natCodeLength_le hl
    have := natCodeLength_le (operationIndex_lt o)
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .constructor tag ts, ⟨ht, hl, hs⟩ => by
    have := termsCodeLength_le_size self w ts hs
    have := natCodeLength_le ht
    have := natCodeLength_le hl
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .field i t, ⟨hi, ht⟩ => by
    have := termCodeLength_le_size self w t ht
    have := natCodeLength_le hi
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .case t alts, ⟨ht, hl, hs⟩ => by
    have := termCodeLength_le_size self w t ht
    have := termsCodeLength_le_size self w alts hs
    have := natCodeLength_le hl
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ, Nat.mul_add]
    omega
  | .letIn t b, ⟨ht, hb⟩ => by
    have := termCodeLength_le_size self w t ht
    have := termCodeLength_le_size self w b hb
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ, Nat.mul_add]
    omega
  | .call f ts, ⟨hf, hl, hs⟩ => by
    have := termsCodeLength_le_size self w ts hs
    have := indexCodeLength_le hf
    have := natCodeLength_le hl
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .closure f ts, ⟨hf, hl, hs⟩ => by
    have := termsCodeLength_le_size self w ts hs
    have := indexCodeLength_le hf
    have := natCodeLength_le hl
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ]
    omega
  | .applyClosure t ts, ⟨ht, hl, hs⟩ => by
    have := termCodeLength_le_size self w t ht
    have := termsCodeLength_le_size self w ts hs
    have := natCodeLength_le hl
    simp only [termCodeLength, Term.size, natCodeLength_small]
    rw [Nat.mul_succ, Nat.mul_add]
    omega

theorem termsCodeLength_le_size (self w : ℕ) :
    ∀ ts : List Term, TermsWithin self w ts →
      termsCodeLength self ts ≤ (4 * w + 130) * Term.sizeList ts
  | [], _ => by simp [termsCodeLength, Term.sizeList]
  | t :: ts, ⟨ht, hs⟩ => by
    have := termCodeLength_le_size self w t ht
    have := termsCodeLength_le_size self w ts hs
    simp only [termsCodeLength, Term.sizeList]
    rw [Nat.mul_add]
    omega

end

theorem bodiesCodeLength_le_size (w : ℕ) : ∀ (start : ℕ) (ts : List Term),
    BodiesWithin w start ts → bodiesCodeLength start ts ≤ (4 * w + 130) * (ts.map Term.size).sum
  | _, [], _ => by simp [bodiesCodeLength]
  | start, t :: ts, ⟨ht, hs⟩ => by
    have := termCodeLength_le_size start w t ht
    have := bodiesCodeLength_le_size w (start + 1) ts hs
    simp only [bodiesCodeLength, List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    omega

/-- **A program's bits from its size**: where the count of its functions and every position, tag,
field index, count of parts and function index's distance in its bodies have at most `w` binary
digits, the program has at most `(4w + 130)(size + 1)` bits. -/
theorem bits_le_size (P : MachineProgram) (w : ℕ) (hlen : P.toList.length < 2 ^ w)
    (hbodies : BodiesWithin w 0 P.toList) : P.bits ≤ (4 * w + 130) * (P.size + 1) := by
  have h1 := bodiesCodeLength_le_size w 0 P.toList hbodies
  have h2 := natCodeLength_le hlen
  rw [bits_eq, MachineProgram.size, Nat.mul_succ]
  omega

end

end Recursion.Bounded

/-
  Recursion.Bounded.Checker

  The records checker run: on a value that parses as records, its walks return the records'
  weight, within a price proportional to it.
-/

module

public import Recursion.Salted.WriterRun
public import Recursion.Salted.Shift
public import Recursion.Bounded.Inversion

/-!
# The records checker, run

For a program `Q` holding the records checker shifted by `k`, each walk of the checker on a value
that parses, from an accumulator `acc`, returns `acc` plus the weight of the parsed value. Its
price is at most `K · (2Δ + 1)`, with `Δ` the weight it adds, for every `K` at least `40` more than
the limbs `L` of the result (`Δ ≥ 1` and the price at most `2KΔ − K` for the walks of one record,
statement or proof, which add a weight of their own).

* `checkerCount_runs`, `checkerInputs_runs`, `checkerStatement_runs`, `checkerOpenings_runs`,
  `checkerPhases_runs`, `checkerProof_runs`, `checkerCollision_runs`, `checkerCollisions_runs`,
  `checkerPairs_runs`, `checkerProofRecords_runs`, `checkerChildren_runs`, `checkerBatching_runs`,
  `checkerBatchings_runs`, `checkerMatrices_runs`, `checkerRecords_runs`: the walks;
* **`checker_runs`**: the checker's entry on records of weight at most the bound returns them,
  within `checkerBudget bound`;
* **`checker_output`**: whatever the entry returns on a value and a bound is that value, and if it
  parses as records, their weight is at most the bound.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol

@[expose] public section

/-! ## The parses -/

section Parse

theorem pair_inv {α β : Type} [MachineDecoding α] [MachineDecoding β] {v : MachineValue}
    {p : α × β} (h : decodeValue v = some p) :
    ∃ av bv, v = .constructor 0 [av, bv] ∧ decodeValue av = some p.1 ∧ decodeValue bv = some p.2 := by
  unfold decodeValue at h
  unfold instMachineDecodingProd at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨_, _, rfl, ha, hb⟩
  · simp at h

theorem bytecodeClaim_inv {v : MachineValue} {c : BytecodeClaim} (h : decodeValue v = some c) :
    ∃ pv vv, v = .constructor 0 [pv, vv] ∧ decodeValue (α := List E) pv = some c.bytecodePoint := by
  unfold decodeValue at h
  unfold instMachineDecodingBytecodeClaim at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, x, -, rfl⟩ := h
    exact ⟨_, _, rfl, hp⟩
  · simp at h

theorem nodeClaims_inv {v : MachineValue} {c : NodeClaims} (h : decodeValue v = some c) :
    ∃ xv sv dv, v = .constructor 0 [xv, sv, dv] ∧
      decodeValue (α := List LeanXmssClaim) xv = some c.xmss ∧
      decodeValue (α := List LeanSphincsClaim) sv = some c.sphincs := by
  unfold decodeValue at h
  unfold instMachineDecodingNodeClaims at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, s, hs, d, -, rfl⟩ := h
    exact ⟨_, _, _, rfl, hx, hs⟩
  · simp at h

theorem statement_inv {v : MachineValue} {s : NodeStatement} (h : decodeValue v = some s) :
    ∃ cv dv, v = .constructor 0 [cv, dv] ∧ decodeValue (α := NodeClaims) cv = some s.claims ∧
      decodeValue (α := BytecodeClaim) dv = some s.deferredClaim := by
  unfold decodeValue at h
  unfold instMachineDecodingNodeStatement at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, d, hd, rfl⟩ := h
    exact ⟨_, _, rfl, hc, hd⟩
  · simp at h

theorem opening_inv {v : MachineValue} {o : Opening} (h : decodeValue v = some o) :
    ∃ iv lv pv, v = .constructor 0 [iv, lv, pv] ∧ decodeValue (α := List K) lv = some o.leaf ∧
      decodeValue (α := List Digest) pv = some o.path := by
  unfold decodeValue at h
  unfold instMachineDecodingOpening at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, -, l, hl, p, hp, rfl⟩ := h
    exact ⟨_, _, _, rfl, hl, hp⟩
  · simp at h

theorem proof_inv {v : MachineValue} {π : Proof} (h : decodeValue v = some π) :
    ∃ sv ov, v = .constructor 0 [sv, ov] ∧
      decodeValue (α := List (List Opening)) ov = some π.openings := by
  unfold decodeValue at h
  unfold instMachineDecodingProof at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, -, o, ho, rfl⟩ := h
    exact ⟨_, _, rfl, ho⟩
  · simp at h

theorem child_inv {v : MachineValue} {c : Child} (h : decodeValue v = some c) :
    ∃ sv fv pv, v = .constructor 0 [sv, fv, pv] ∧ decodeValue (α := NodeStatement) sv = some c.statement ∧
      decodeValue (α := BytecodeClaim) fv = some c.freshClaim := by
  unfold decodeValue at h
  unfold instMachineDecodingChild at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, f, hf, p, -, rfl⟩ := h
    exact ⟨_, _, _, rfl, hs, hf⟩
  · simp at h

theorem hints_inv {v : MachineValue} {hs : BatchingHints} (h : decodeValue v = some hs) :
    ∃ mv fv, v = .constructor 0 [mv, fv] ∧
      decodeValue (α := List (E × E)) mv = some hs.sumcheckMessages := by
  unfold decodeValue at h
  unfold instMachineDecodingBatchingHints at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m, hm, f, -, rfl⟩ := h
    exact ⟨_, _, rfl, hm⟩
  · simp at h

theorem matrixWitness_inv {v : MachineValue} {m : Da.MatrixWitness} (h : decodeValue v = some m) :
    ∃ rv, v = .constructor 0 [rv] ∧ decodeValue (α := List (List K)) rv = some m.rows := by
  unfold decodeValue at h
  unfold instMachineDecodingMatrixWitness at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨_, rfl, hr⟩
  · simp at h

theorem collisionRecord_inv {v : MachineValue} {r : CollisionRecord} (h : decodeValue v = some r) :
    (∃ xv inputs, v = .constructor 0 [xv] ∧ decodeValue (α := List Bytes) xv = some inputs ∧
        r = .payloads inputs) ∨
      (∃ xv nv s n, v = .constructor 1 [xv, nv] ∧ decodeValue (α := NodeStatement) xv = some s ∧
        r = .statement s n) ∨
      (∃ xv claim, v = .constructor 2 [xv] ∧ r = .daClaim claim) ∨
      (∃ xv root, v = .constructor 3 [xv] ∧ r = .derivedDaClaim root) := by
  unfold decodeValue at h
  unfold instMachineDecodingCollisionRecord at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact Or.inl ⟨_, _, rfl, hx, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, n, -, rfl⟩ := h
    exact Or.inr (Or.inl ⟨_, _, _, _, rfl, hx, rfl⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, -, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, -, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))
  · simp at h

theorem proofRecords_inv {v : MachineValue} {r : ProofRecords} (h : decodeValue v = some r) :
    ∃ lv pv, v = .constructor 0 [lv, pv] ∧ decodeValue (α := List Bytes) lv = some r.list ∧
      decodeValue (α := List (NodeStatement × ℕ × Proof)) pv = some r.proofs := by
  unfold decodeValue at h
  unfold instMachineDecodingProofRecords at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, p, hp, rfl⟩ := h
    exact ⟨_, _, rfl, hl, hp⟩
  · simp at h

theorem batchingRecord_inv {v : MachineValue} {r : BatchingRecord} (h : decodeValue v = some r) :
    ∃ cv nv hv, v = .constructor 0 [cv, nv, hv] ∧
      decodeValue (α := List Child) cv = some r.children ∧
      decodeValue (α := BatchingHints) hv = some r.hints := by
  unfold decodeValue at h
  unfold instMachineDecodingBatchingRecord at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, n, -, x, hx, rfl⟩ := h
    exact ⟨_, _, _, rfl, hc, hx⟩
  · simp at h

theorem matrixRecord_inv {v : MachineValue} {r : MatrixRecord} (h : decodeValue v = some r) :
    ∃ rv mv, v = .constructor 0 [rv, mv] ∧ decodeValue (α := Da.MatrixWitness) mv = some r.matrix := by
  unfold decodeValue at h
  unfold instMachineDecodingMatrixRecord at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, -, m, hm, rfl⟩ := h
    exact ⟨_, _, rfl, hm⟩
  · simp at h

theorem records_inv {v : MachineValue} {r : Records} (h : decodeValue v = some r) :
    ∃ cv pv bv mv, v = .constructor 0 [cv, pv, bv, mv] ∧
      decodeValue (α := List CollisionRecord) cv = some r.collisions ∧
      decodeValue (α := ProofRecords) pv = some r.proofs ∧
      decodeValue (α := List BatchingRecord) bv = some r.batchings ∧
      decodeValue (α := List MatrixRecord) mv = some r.matrices := by
  unfold decodeValue at h
  unfold instMachineDecodingRecords at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, p, hp, b, hb, m, hm, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, hc, hp, hb, hm⟩
  · simp at h

end Parse

/-! ## The limbs of the sums -/

theorem limbs_le_of_le' {a b L : ℕ} (h : a ≤ b) (hb : limbCount b ≤ L) : limbCount a ≤ L :=
  (limbs_mono h).trans hb

/-- An addition's price, its operands and result at most `b`, at most `L` for `b` of at most `L`
limbs. -/
theorem add_price_le {x y b L : ℕ} (h : x + y ≤ b) (hb : limbCount b ≤ L) :
    max (limbCount (x + y)) (max (limbCount x) (limbCount y)) ≤ L := by
  have h1 := limbs_le_of_le' h hb
  have h2 := limbs_le_of_le' (show x ≤ b by omega) hb
  have h3 := limbs_le_of_le' (show y ≤ b by omega) hb
  omega

theorem length_of_mapM' {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, ys', hys', rfl⟩ := h
    simp [length_of_mapM' hys']

theorem length_of_list {α : Type} [MachineDecoding α] {v : MachineValue} {l : List α}
    (h : decodeValue (α := List α) v = some l) :
    ∃ ys, v = MachineValue.ofList ys ∧ ys.length = l.length := by
  obtain ⟨ys, rfl, hys⟩ := list_inv h
  exact ⟨ys, rfl, (length_of_mapM' hys).symm⟩


/-! ## The weights of the parts -/

/-- The weight of a phase's openings. -/
def openingsWeight (phase : List Opening) : ℕ :=
  (phase.map fun opening ↦ opening.leaf.length + 3 * opening.path.length + 3).sum

/-- The weight of a proof's phases. -/
def phasesWeight (phases : List (List Opening)) : ℕ :=
  (phases.map fun phase ↦ openingsWeight phase + 1).sum

/-- The weight of collision records. -/
def collisionsWeight (records : List CollisionRecord) : ℕ := (records.map CollisionRecord.weight).sum

/-- The weight of statements and proofs. -/
def pairsWeight (pairs : List (NodeStatement × ℕ × Proof)) : ℕ :=
  (pairs.map fun p ↦ statementWeight p.1 + proofWeight p.2.2).sum

/-- The weight of children. -/
def childrenWeight (children : List Child) : ℕ :=
  (children.map fun child ↦ statementWeight child.statement +
    child.freshClaim.bytecodePoint.length + child.statement.deferredClaim.bytecodePoint.length +
    12).sum

/-- The weight of batching records. -/
def batchingsWeight (records : List BatchingRecord) : ℕ := (records.map BatchingRecord.weight).sum

/-- The weight of matrix records. -/
def matricesWeight (records : List MatrixRecord) : ℕ := (records.map MatrixRecord.weight).sum

/-- The weight of records' parts. -/
def partsWeight (records : Records) : ℕ :=
  collisionsWeight records.collisions + (inputsWeight records.proofs.list +
    pairsWeight records.proofs.proofs) + batchingsWeight records.batchings +
    matricesWeight records.matrices

theorem proofWeight_eq (proof : Proof) : proofWeight proof = 12674 + phasesWeight proof.openings :=
  rfl

theorem batchingRecord_weight_eq (record : BatchingRecord) :
    record.weight = childrenWeight record.children + 2 * record.hints.sumcheckMessages.length + 16 :=
  rfl

theorem records_weight_eq (records : Records) : records.weight = partsWeight records + 1 := by
  simp only [Records.weight, partsWeight, collisionsWeight, pairsWeight, batchingsWeight,
    matricesWeight]
  ring

/-! ## The walks -/

variable {Q : MachineProgram} {k : ℕ} (hQ : HoldsShifted k recordsChecker Q)
include hQ

/-- **A list's cells counted**: from `acc`, `w` added for each cell. -/
theorem checkerCount_runs : ∀ (ys : List MachineValue) (acc w : ℕ), ∃ c,
    RunsBody Q (2 + k) [MachineValue.ofList ys, .nat acc, .nat w] (.nat (acc + w * ys.length)) c ∧
      ∀ K L, limbCount (acc + w * ys.length) ≤ L → L + 40 ≤ K → 1 ≤ w →
        c ≤ K * (2 * (w * ys.length) + 1)
  | [], acc, w => by
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 2 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK _ ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, acc, w => by
    obtain ⟨c, hr, hc⟩ := checkerCount_runs ys (acc + w) w
    have he : acc + w + w * ys.length = acc + w * (y :: ys).length := by
      simp only [List.length_cons]; ring
    rw [he] at hr hc
    refine ⟨_, RunsBody.intro (hQ 2 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) rfl)
        (RunsList.cons (Runs.var rfl) RunsList.nil))) hr)), fun K L hL hK hw ↦ ?_⟩
    have hm := add_price_le (x := acc) (y := w) (b := acc + w * (y :: ys).length)
      (by simp only [List.length_cons]; nlinarith) hL
    have hc' := hc K L hL hK hw
    simp only [List.length_cons, List.length_nil] at hc' ⊢
    nlinarith

/-- **Listed inputs' weight.** -/
theorem checkerInputs_runs : ∀ (ys : List MachineValue) (inputs : List Bytes),
    ys.mapM decodeValue = some inputs → ∀ acc, ∃ c,
    RunsBody Q (3 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + inputsWeight inputs)) c ∧
      ∀ K L, limbCount (acc + inputsWeight inputs) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * inputsWeight inputs + 1)
  | [], inputs, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [inputsWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 3 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, inputs, h, acc => by
    obtain ⟨x, xs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨zs, rfl, hlen⟩ := length_of_list (α := UInt8) hy
    obtain ⟨c1, hr1, hc1⟩ := checkerCount_runs hQ zs (acc + 3) 1
    obtain ⟨c2, hr2, hc2⟩ := checkerInputs_runs ys xs hys (acc + 3 + 1 * zs.length)
    have hw : inputsWeight (x :: xs) = x.length + 3 + inputsWeight xs := by
      simp only [inputsWeight, List.map_cons, List.sum_cons]
    have he : acc + 3 + 1 * zs.length + inputsWeight xs = acc + inputsWeight (x :: xs) := by
      rw [hw, hlen]; ring
    rw [he] at hr2 hc2
    refine ⟨_, RunsBody.intro (hQ 3 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
          (RunsList.cons (Runs.val _) RunsList.nil))) hr1) RunsList.nil)) hr2)),
      fun K L hL hK ↦ ?_⟩
    have hle : acc + 3 + 1 * zs.length ≤ acc + inputsWeight (x :: xs) := by rw [hw, hlen]; omega
    have hm := add_price_le (x := acc) (y := 3) (b := acc + inputsWeight (x :: xs))
      (by rw [hw]; omega) hL
    have h1 := hc1 K L (limbs_le_of_le' hle hL) hK le_rfl
    have h2 := hc2 K L hL hK
    rw [hw, ← hlen]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **A statement's weight**, a walk with a weight of its own: within `2KΔ - K`. -/
theorem checkerStatement_runs (v : MachineValue) (s : NodeStatement) (h : decodeValue v = some s)
    (acc : ℕ) : ∃ c,
    RunsBody Q (4 + k) [v, .nat acc] (.nat (acc + statementWeight s)) c ∧
      ∀ K L, limbCount (acc + statementWeight s) ≤ L → L + 40 ≤ K →
        c + K ≤ K * (2 * statementWeight s) := by
  obtain ⟨cv, dv, rfl, hc, hd⟩ := statement_inv h
  obtain ⟨xv, sv, dav, rfl, hx, hs⟩ := nodeClaims_inv hc
  obtain ⟨pv, vv, rfl, hp⟩ := bytecodeClaim_inv hd
  obtain ⟨xs, rfl, hxl⟩ := length_of_list hx
  obtain ⟨ss, rfl, hsl⟩ := length_of_list hs
  obtain ⟨ps, rfl, hpl⟩ := length_of_list hp
  obtain ⟨c1, hr1, hc1⟩ := checkerCount_runs hQ ps (acc + 10) 1
  obtain ⟨c2, hr2, hc2⟩ := checkerCount_runs hQ ss (acc + 10 + 1 * ps.length) 1
  obtain ⟨c3, hr3, hc3⟩ := checkerCount_runs hQ xs (acc + 10 + 1 * ps.length + 1 * ss.length) 1
  have he : acc + 10 + 1 * ps.length + 1 * ss.length + 1 * xs.length = acc + statementWeight s := by
    simp only [statementWeight]; rw [← hxl, ← hsl, ← hpl]; ring
  rw [he] at hr3 hc3
  refine ⟨_, RunsBody.intro (hQ 4 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl) rfl
    (Runs.case (Runs.var rfl) rfl (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
          (RunsList.cons (Runs.val _) RunsList.nil))) hr1)
        (RunsList.cons (Runs.val _) RunsList.nil))) hr2)
      (RunsList.cons (Runs.val _) RunsList.nil))) hr3)))), fun K L hL hK ↦ ?_⟩
  have hW : statementWeight s = xs.length + ss.length + ps.length + 10 := by
    simp only [statementWeight]; rw [← hxl, ← hsl, ← hpl]
  have hL0 := hL
  rw [hW] at hL ⊢
  have hm := add_price_le (x := acc) (y := 10)
    (b := acc + (xs.length + ss.length + ps.length + 10)) (by omega) hL
  have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK le_rfl
  have h2 := hc2 K L (limbs_le_of_le' (by omega) hL) hK le_rfl
  have h3 := hc3 K L hL0 hK le_rfl
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-- **A phase's openings' weight.** -/
theorem checkerOpenings_runs : ∀ (ys : List MachineValue) (phase : List Opening),
    ys.mapM decodeValue = some phase → ∀ acc, ∃ c,
    RunsBody Q (5 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + openingsWeight phase)) c ∧
      ∀ K L, limbCount (acc + openingsWeight phase) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * openingsWeight phase + 1)
  | [], phase, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [openingsWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 5 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, phase, h, acc => by
    obtain ⟨o, os, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨iv, lv, pv, rfl, hl, hp⟩ := opening_inv hy
    obtain ⟨ls, rfl, hll⟩ := length_of_list hl
    obtain ⟨ps, rfl, hpl⟩ := length_of_list hp
    obtain ⟨c1, hr1, hc1⟩ := checkerCount_runs hQ ps (acc + 3) 3
    obtain ⟨c2, hr2, hc2⟩ := checkerCount_runs hQ ls (acc + 3 + 3 * ps.length) 1
    obtain ⟨c3, hr3, hc3⟩ := checkerOpenings_runs ys os hys
      (acc + 3 + 3 * ps.length + 1 * ls.length)
    have hw : openingsWeight (o :: os) = ls.length + 3 * ps.length + 3 + openingsWeight os := by
      simp only [openingsWeight, List.map_cons, List.sum_cons]; rw [hll, hpl]
    have he : acc + 3 + 3 * ps.length + 1 * ls.length + openingsWeight os =
        acc + openingsWeight (o :: os) := by rw [hw]; ring
    rw [he] at hr3 hc3
    refine ⟨_, RunsBody.intro (hQ 5 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl)
      rfl (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
            (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
            (RunsList.cons (Runs.val _) RunsList.nil))) hr1)
          (RunsList.cons (Runs.val _) RunsList.nil))) hr2) RunsList.nil)) hr3))),
      fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have hm := add_price_le (x := acc) (y := 3) (b := acc + (ls.length + 3 * ps.length + 3 +
      openingsWeight os)) (by omega) hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK (by norm_num)
    have h2 := hc2 K L (limbs_le_of_le' (by omega) hL) hK le_rfl
    have h3 := hc3 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **The phases' weight.** -/
theorem checkerPhases_runs : ∀ (ys : List MachineValue) (phases : List (List Opening)),
    ys.mapM decodeValue = some phases → ∀ acc, ∃ c,
    RunsBody Q (6 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + phasesWeight phases)) c ∧
      ∀ K L, limbCount (acc + phasesWeight phases) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * phasesWeight phases + 1)
  | [], phases, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [phasesWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 6 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, phases, h, acc => by
    obtain ⟨ph, phs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨zs, rfl, hzs⟩ := list_inv hy
    obtain ⟨c1, hr1, hc1⟩ := checkerOpenings_runs hQ zs ph hzs (acc + 1)
    obtain ⟨c2, hr2, hc2⟩ := checkerPhases_runs ys phs hys (acc + 1 + openingsWeight ph)
    have hw : phasesWeight (ph :: phs) = openingsWeight ph + 1 + phasesWeight phs := by
      simp only [phasesWeight, List.map_cons, List.sum_cons]
    have he : acc + 1 + openingsWeight ph + phasesWeight phs = acc + phasesWeight (ph :: phs) := by
      rw [hw]; ring
    rw [he] at hr2 hc2
    refine ⟨_, RunsBody.intro (hQ 6 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
          RunsList.nil)) hr1) RunsList.nil)) hr2)), fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have hm := add_price_le (x := acc) (y := 1)
      (b := acc + (openingsWeight ph + 1 + phasesWeight phs)) (by omega) hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
    have h2 := hc2 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **A proof's weight**, a walk with a weight of its own. -/
theorem checkerProof_runs (v : MachineValue) (proof : Proof) (h : decodeValue v = some proof)
    (acc : ℕ) : ∃ c,
    RunsBody Q (7 + k) [v, .nat acc] (.nat (acc + proofWeight proof)) c ∧
      ∀ K L, limbCount (acc + proofWeight proof) ≤ L → L + 40 ≤ K →
        c + K ≤ K * (2 * proofWeight proof) := by
  obtain ⟨sv, ov, rfl, ho⟩ := proof_inv h
  obtain ⟨zs, rfl, hzs⟩ := list_inv ho
  obtain ⟨c1, hr1, hc1⟩ := checkerPhases_runs hQ zs proof.openings hzs (acc + 12674)
  have he : acc + 12674 + phasesWeight proof.openings = acc + proofWeight proof := by
    rw [proofWeight_eq]; ring
  rw [he] at hr1 hc1
  refine ⟨_, RunsBody.intro (hQ 7 _ rfl) (Runs.case (Runs.var rfl) rfl
    (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
      (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
      RunsList.nil)) hr1)), fun K L hL hK ↦ ?_⟩
  have h1 := hc1 K L hL hK
  rw [proofWeight_eq] at hL ⊢
  have hm := add_price_le (x := acc) (y := 12674)
    (b := acc + (12674 + phasesWeight proof.openings)) (by omega) hL
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-- **A collision record's weight**, a walk with a weight of its own. -/
theorem checkerCollision_runs (v : MachineValue) (record : CollisionRecord)
    (h : decodeValue v = some record) (acc : ℕ) : ∃ c,
    RunsBody Q (8 + k) [v, .nat acc] (.nat (acc + record.weight)) c ∧
      ∀ K L, limbCount (acc + record.weight) ≤ L → L + 40 ≤ K →
        c + K ≤ K * (2 * record.weight) := by
  rcases collisionRecord_inv h with ⟨xv, inputs, rfl, hx, rfl⟩ | ⟨xv, nv, st, n, rfl, hx, rfl⟩ |
    ⟨xv, claim, rfl, rfl⟩ | ⟨xv, root, rfl, rfl⟩
  · obtain ⟨zs, rfl, hzs⟩ := list_inv hx
    obtain ⟨c1, hr1, hc1⟩ := checkerInputs_runs hQ zs inputs hzs (acc + 2)
    have he : acc + 2 + inputsWeight inputs = acc + (CollisionRecord.payloads inputs).weight := by
      simp only [CollisionRecord.weight]; ring
    rw [he] at hr1 hc1
    refine ⟨_, RunsBody.intro (hQ 8 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
        RunsList.nil)) hr1)), fun K L hL hK ↦ ?_⟩
    have h1 := hc1 K L hL hK
    simp only [CollisionRecord.weight] at hL h1 ⊢
    have hm := add_price_le (x := acc) (y := 2) (b := acc + (inputsWeight inputs + 2)) (by omega) hL
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · obtain ⟨c1, hr1, hc1⟩ := checkerStatement_runs hQ xv st hx (acc + 1)
    have he : acc + 1 + statementWeight st = acc + (CollisionRecord.statement st n).weight := by
      simp only [CollisionRecord.weight]; ring
    rw [he] at hr1 hc1
    refine ⟨_, RunsBody.intro (hQ 8 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
        RunsList.nil)) hr1)), fun K L hL hK ↦ ?_⟩
    have h1 := hc1 K L hL hK
    simp only [CollisionRecord.weight] at hL h1 ⊢
    have hm := add_price_le (x := acc) (y := 1) (b := acc + (statementWeight st + 1)) (by omega) hL
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · refine ⟨_, RunsBody.intro (hQ 8 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)),
      fun K L hL hK ↦ ?_⟩
    simp only [CollisionRecord.weight] at hL ⊢
    have hm := add_price_le (x := acc) (y := 9) (b := acc + 9) le_rfl hL
    simp only [List.length_cons, List.length_nil]
    omega
  · refine ⟨_, RunsBody.intro (hQ 8 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)),
      fun K L hL hK ↦ ?_⟩
    simp only [CollisionRecord.weight] at hL ⊢
    have hm := add_price_le (x := acc) (y := 9) (b := acc + 9) le_rfl hL
    simp only [List.length_cons, List.length_nil]
    omega

/-- **The collision records' weight.** -/
theorem checkerCollisions_runs : ∀ (ys : List MachineValue) (records : List CollisionRecord),
    ys.mapM decodeValue = some records → ∀ acc, ∃ c,
    RunsBody Q (9 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + collisionsWeight records)) c ∧
      ∀ K L, limbCount (acc + collisionsWeight records) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * collisionsWeight records + 1)
  | [], records, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [collisionsWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 9 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, records, h, acc => by
    obtain ⟨r, rs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨c1, hr1, hc1⟩ := checkerCollision_runs hQ y r hy acc
    obtain ⟨c2, hr2, hc2⟩ := checkerCollisions_runs ys rs hys (acc + r.weight)
    have hw : collisionsWeight (r :: rs) = r.weight + collisionsWeight rs := by
      simp only [collisionsWeight, List.map_cons, List.sum_cons]
    have he : acc + r.weight + collisionsWeight rs = acc + collisionsWeight (r :: rs) := by
      rw [hw]; ring
    rw [he] at hr2 hc2
    refine ⟨_, RunsBody.intro (hQ 9 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr1)
        RunsList.nil)) hr2)), fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
    have h2 := hc2 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **The statements' and proofs' weight.** -/
theorem checkerPairs_runs : ∀ (ys : List MachineValue)
    (pairs : List (NodeStatement × ℕ × Proof)),
    ys.mapM decodeValue = some pairs → ∀ acc, ∃ c,
    RunsBody Q (10 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + pairsWeight pairs)) c ∧
      ∀ K L, limbCount (acc + pairsWeight pairs) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * pairsWeight pairs + 1)
  | [], pairs, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [pairsWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 10 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, pairs, h, acc => by
    obtain ⟨p, ps, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨sv, rv, rfl, hs, hr⟩ := pair_inv hy
    obtain ⟨nv, pv, rfl, -, hp⟩ := pair_inv hr
    obtain ⟨c1, hr1, hc1⟩ := checkerStatement_runs hQ sv p.1 hs acc
    obtain ⟨c2, hr2, hc2⟩ := checkerProof_runs hQ pv p.2.2 hp (acc + statementWeight p.1)
    obtain ⟨c3, hr3, hc3⟩ := checkerPairs_runs ys ps hys
      (acc + statementWeight p.1 + proofWeight p.2.2)
    have hw : pairsWeight (p :: ps) = statementWeight p.1 + proofWeight p.2.2 + pairsWeight ps := by
      simp only [pairsWeight, List.map_cons, List.sum_cons]
    have he : acc + statementWeight p.1 + proofWeight p.2.2 + pairsWeight ps =
        acc + pairsWeight (p :: ps) := by rw [hw]; ring
    rw [he] at hr3 hc3
    refine ⟨_, RunsBody.intro (hQ 10 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl)
      rfl (Runs.case (Runs.var rfl) rfl (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr1)
          RunsList.nil)) hr2) RunsList.nil)) hr3)))), fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
    have h2 := hc2 K L (limbs_le_of_le' (by omega) hL) hK
    have h3 := hc3 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **The proof records' weight**: the list's inputs' and the statements' and proofs'. -/
theorem checkerProofRecords_runs (v : MachineValue) (records : ProofRecords)
    (h : decodeValue v = some records) (acc : ℕ) : ∃ c,
    RunsBody Q (11 + k) [v, .nat acc]
      (.nat (acc + (inputsWeight records.list + pairsWeight records.proofs))) c ∧
      ∀ K L, limbCount (acc + (inputsWeight records.list + pairsWeight records.proofs)) ≤ L →
        L + 40 ≤ K →
        c ≤ K * (2 * (inputsWeight records.list + pairsWeight records.proofs) + 3) := by
  obtain ⟨lv, pv, rfl, hl, hp⟩ := proofRecords_inv h
  obtain ⟨ls, rfl, hls⟩ := list_inv hl
  obtain ⟨ps, rfl, hps⟩ := list_inv hp
  obtain ⟨c1, hr1, hc1⟩ := checkerInputs_runs hQ ls records.list hls acc
  obtain ⟨c2, hr2, hc2⟩ := checkerPairs_runs hQ ps records.proofs hps
    (acc + inputsWeight records.list)
  rw [Nat.add_assoc] at hr2 hc2
  refine ⟨_, RunsBody.intro (hQ 11 _ rfl) (Runs.case (Runs.var rfl) rfl
    (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr1)
      RunsList.nil)) hr2)), fun K L hL hK ↦ ?_⟩
  have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
  have h2 := hc2 K L hL hK
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-- **The children's weight.** -/
theorem checkerChildren_runs : ∀ (ys : List MachineValue) (children : List Child),
    ys.mapM decodeValue = some children → ∀ acc, ∃ c,
    RunsBody Q (12 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + childrenWeight children)) c ∧
      ∀ K L, limbCount (acc + childrenWeight children) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * childrenWeight children + 1)
  | [], children, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [childrenWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 12 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, children, h, acc => by
    obtain ⟨ch, chs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨sv, fv, pv, rfl, hs, hf⟩ := child_inv hy
    obtain ⟨fpv, fvv, rfl, hfp⟩ := bytecodeClaim_inv hf
    obtain ⟨cv, dv, rfl, -, hd⟩ := statement_inv hs
    obtain ⟨dpv, dvv, rfl, hdp⟩ := bytecodeClaim_inv hd
    obtain ⟨fps, rfl, hfl⟩ := length_of_list hfp
    obtain ⟨dps, rfl, hdl⟩ := length_of_list hdp
    obtain ⟨c1, hr1, hc1⟩ := checkerStatement_runs hQ _ ch.statement hs (acc + 12)
    obtain ⟨c2, hr2, hc2⟩ := checkerCount_runs hQ fps (acc + 12 + statementWeight ch.statement) 1
    obtain ⟨c3, hr3, hc3⟩ := checkerCount_runs hQ dps
      (acc + 12 + statementWeight ch.statement + 1 * fps.length) 1
    obtain ⟨c4, hr4, hc4⟩ := checkerChildren_runs ys chs hys
      (acc + 12 + statementWeight ch.statement + 1 * fps.length + 1 * dps.length)
    have hw : childrenWeight (ch :: chs) = statementWeight ch.statement + fps.length +
        dps.length + 12 + childrenWeight chs := by
      simp only [childrenWeight, List.map_cons, List.sum_cons]; rw [hfl, hdl]
    have he : acc + 12 + statementWeight ch.statement + 1 * fps.length + 1 * dps.length +
        childrenWeight chs = acc + childrenWeight (ch :: chs) := by rw [hw]; ring
    rw [he] at hr4 hc4
    refine ⟨_, RunsBody.intro (hQ 12 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl)
      rfl (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl) rfl
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
            (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
              (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
                (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil))
                  rfl) RunsList.nil)) hr1)
              (RunsList.cons (Runs.val _) RunsList.nil))) hr2)
            (RunsList.cons (Runs.val _) RunsList.nil))) hr3) RunsList.nil)) hr4)))))),
      fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have hm := add_price_le (x := acc) (y := 12) (b := acc + (statementWeight ch.statement +
      fps.length + dps.length + 12 + childrenWeight chs)) (by omega) hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
    have h2 := hc2 K L (limbs_le_of_le' (by omega) hL) hK le_rfl
    have h3 := hc3 K L (limbs_le_of_le' (by omega) hL) hK le_rfl
    have h4 := hc4 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **A batching record's weight**, a walk with a weight of its own. -/
theorem checkerBatching_runs (v : MachineValue) (record : BatchingRecord)
    (h : decodeValue v = some record) (acc : ℕ) : ∃ c,
    RunsBody Q (13 + k) [v, .nat acc] (.nat (acc + record.weight)) c ∧
      ∀ K L, limbCount (acc + record.weight) ≤ L → L + 40 ≤ K →
        c + K ≤ K * (2 * record.weight) := by
  obtain ⟨cv, nv, hv, rfl, hc, hh⟩ := batchingRecord_inv h
  obtain ⟨mv, fv, rfl, hm⟩ := hints_inv hh
  obtain ⟨ms, rfl, hml⟩ := length_of_list hm
  obtain ⟨cs, rfl, hcs⟩ := list_inv hc
  obtain ⟨c1, hr1, hc1⟩ := checkerCount_runs hQ ms (acc + 16) 2
  obtain ⟨c2, hr2, hc2⟩ := checkerChildren_runs hQ cs record.children hcs
    (acc + 16 + 2 * ms.length)
  have he : acc + 16 + 2 * ms.length + childrenWeight record.children = acc + record.weight := by
    rw [batchingRecord_weight_eq, hml]; ring
  rw [he] at hr2 hc2
  refine ⟨_, RunsBody.intro (hQ 13 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl)
    rfl (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
        (RunsList.cons (Runs.val _) RunsList.nil))) hr1) RunsList.nil)) hr2))),
    fun K L hL hK ↦ ?_⟩
  have hL0 := hL
  rw [batchingRecord_weight_eq, ← hml] at hL ⊢
  have hm := add_price_le (x := acc) (y := 16) (b := acc + (childrenWeight record.children +
    2 * ms.length + 16)) (by omega) hL
  have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK (by norm_num)
  have h2 := hc2 K L hL0 hK
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-- **The batching records' weight.** -/
theorem checkerBatchings_runs : ∀ (ys : List MachineValue) (records : List BatchingRecord),
    ys.mapM decodeValue = some records → ∀ acc, ∃ c,
    RunsBody Q (14 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + batchingsWeight records)) c ∧
      ∀ K L, limbCount (acc + batchingsWeight records) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * batchingsWeight records + 1)
  | [], records, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [batchingsWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 14 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, records, h, acc => by
    obtain ⟨r, rs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨c1, hr1, hc1⟩ := checkerBatching_runs hQ y r hy acc
    obtain ⟨c2, hr2, hc2⟩ := checkerBatchings_runs ys rs hys (acc + r.weight)
    have hw : batchingsWeight (r :: rs) = r.weight + batchingsWeight rs := by
      simp only [batchingsWeight, List.map_cons, List.sum_cons]
    have he : acc + r.weight + batchingsWeight rs = acc + batchingsWeight (r :: rs) := by
      rw [hw]; ring
    rw [he] at hr2 hc2
    refine ⟨_, RunsBody.intro (hQ 14 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr1)
        RunsList.nil)) hr2)), fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
    have h2 := hc2 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **The matrix records' weight.** -/
theorem checkerMatrices_runs : ∀ (ys : List MachineValue) (records : List MatrixRecord),
    ys.mapM decodeValue = some records → ∀ acc, ∃ c,
    RunsBody Q (15 + k) [MachineValue.ofList ys, .nat acc] (.nat (acc + matricesWeight records)) c ∧
      ∀ K L, limbCount (acc + matricesWeight records) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * matricesWeight records + 1)
  | [], records, h, acc => by
    obtain rfl := mapM_nil_inv h
    simp only [matricesWeight, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨_, RunsBody.intro (hQ 15 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      fun K L _ hK ↦ by simp only [List.length_nil]; omega⟩
  | y :: ys, records, h, acc => by
    obtain ⟨r, rs, hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨rv, mv, rfl, hm⟩ := matrixRecord_inv hy
    obtain ⟨rowsv, rfl, hrows⟩ := matrixWitness_inv hm
    obtain ⟨rows, rfl, hrl⟩ := length_of_list hrows
    obtain ⟨c1, hr1, hc1⟩ := checkerCount_runs hQ rows (acc + 8192) 6144
    obtain ⟨c2, hr2, hc2⟩ := checkerMatrices_runs ys rs hys (acc + 8192 + 6144 * rows.length)
    have hw : matricesWeight (r :: rs) = 6144 * rows.length + 8192 + matricesWeight rs := by
      simp only [matricesWeight, List.map_cons, List.sum_cons, MatrixRecord.weight]; rw [hrl]
    have he : acc + 8192 + 6144 * rows.length + matricesWeight rs =
        acc + matricesWeight (r :: rs) := by rw [hw]; ring
    rw [he] at hr2 hc2
    refine ⟨_, RunsBody.intro (hQ 15 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.case (Runs.var rfl)
      rfl (Runs.case (Runs.var rfl) rfl (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) rfl)
          (RunsList.cons (Runs.val _) RunsList.nil))) hr1) RunsList.nil)) hr2)))),
      fun K L hL hK ↦ ?_⟩
    have hL0 := hL
    rw [hw] at hL
    have hm := add_price_le (x := acc) (y := 8192) (b := acc + (6144 * rows.length + 8192 +
      matricesWeight rs)) (by omega) hL
    have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK (by norm_num)
    have h2 := hc2 K L hL0 hK
    rw [hw]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- **The records' weight**, but for the `1` the entry starts from. -/
theorem checkerRecords_runs (v : MachineValue) (records : Records)
    (h : decodeValue v = some records) (acc : ℕ) : ∃ c,
    RunsBody Q (1 + k) [v, .nat acc] (.nat (acc + partsWeight records)) c ∧
      ∀ K L, limbCount (acc + partsWeight records) ≤ L → L + 40 ≤ K →
        c ≤ K * (2 * partsWeight records + 7) := by
  obtain ⟨cv, pv, bv, mv, rfl, hc, hp, hb, hm⟩ := records_inv h
  obtain ⟨cs, rfl, hcs⟩ := list_inv hc
  obtain ⟨bs, rfl, hbs⟩ := list_inv hb
  obtain ⟨ms, rfl, hms⟩ := list_inv hm
  obtain ⟨c1, hr1, hc1⟩ := checkerCollisions_runs hQ cs records.collisions hcs acc
  obtain ⟨c2, hr2, hc2⟩ := checkerProofRecords_runs hQ pv records.proofs hp
    (acc + collisionsWeight records.collisions)
  obtain ⟨c3, hr3, hc3⟩ := checkerBatchings_runs hQ bs records.batchings hbs
    (acc + collisionsWeight records.collisions +
      (inputsWeight records.proofs.list + pairsWeight records.proofs.proofs))
  obtain ⟨c4, hr4, hc4⟩ := checkerMatrices_runs hQ ms records.matrices hms
    (acc + collisionsWeight records.collisions +
      (inputsWeight records.proofs.list + pairsWeight records.proofs.proofs) +
      batchingsWeight records.batchings)
  have he : acc + collisionsWeight records.collisions +
      (inputsWeight records.proofs.list + pairsWeight records.proofs.proofs) +
      batchingsWeight records.batchings + matricesWeight records.matrices =
      acc + partsWeight records := by simp only [partsWeight]; ring
  rw [he] at hr4 hc4
  refine ⟨_, RunsBody.intro (hQ 1 _ rfl) (Runs.case (Runs.var rfl) rfl
    (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
          (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr1)
          RunsList.nil)) hr2) RunsList.nil)) hr3) RunsList.nil)) hr4)), fun K L hL hK ↦ ?_⟩
  have hp' : acc + partsWeight records = acc + collisionsWeight records.collisions +
      (inputsWeight records.proofs.list + pairsWeight records.proofs.proofs) +
      batchingsWeight records.batchings + matricesWeight records.matrices := he.symm
  have h1 := hc1 K L (limbs_le_of_le' (by omega) hL) hK
  have h2 := hc2 K L (limbs_le_of_le' (by omega) hL) hK
  have h3 := hc3 K L (limbs_le_of_le' (by omega) hL) hK
  have h4 := hc4 K L hL hK
  simp only [partsWeight]
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-! ## The entry -/

omit hQ in
theorem lessThan_false {bound w : ℕ} (h : w ≤ bound) :
    PrimitiveOperation.apply .lessThan [.nat bound, .nat w] =
      some (.constructor 0 [], max (limbCount bound) (limbCount w)) := by
  simp [PrimitiveOperation.apply, MachineValue.ofBool, Nat.not_lt.mpr h]

/-- **The checker returns records of weight at most the bound**, within `checkerBudget bound`. -/
theorem checker_runs (v : MachineValue) (records : Records) (h : decodeValue v = some records)
    (bound : ℕ) (hw : records.weight ≤ bound) : ∃ c,
    RunsBody Q (0 + k) [v, .nat bound] v c ∧ c ≤ checkerBudget bound := by
  obtain ⟨c1, hr1, hc1⟩ := checkerRecords_runs hQ v records h 1
  have he : 1 + partsWeight records = records.weight := by rw [records_weight_eq]; ring
  rw [he] at hr1 hc1
  refine ⟨_, RunsBody.intro (hQ 0 _ rfl) (Runs.letIn
    (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.val _) RunsList.nil)) hr1)
    (Runs.case (Runs.op (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))
      (lessThan_false hw)) rfl (Runs.var rfl))), ?_⟩
  set L := limbCount bound
  have hL : limbCount records.weight ≤ L := limbs_mono hw
  have hL1 : 1 ≤ L := one_le_limbs bound
  have h1 := hc1 (32 * (L + 1)) L hL (by omega)
  have hm : max (limbCount bound) (limbCount records.weight) ≤ L := by omega
  rw [records_weight_eq] at hw
  unfold checkerBudget
  simp only [List.length_nil]
  nlinarith

/-- **What the checker returns is its first argument**, and records it parses as have weight at
most the bound. -/
theorem checker_output {x out : MachineValue} {bound c : ℕ}
    (h : RunsBody Q (0 + k) [x, .nat bound] out c) :
    out = x ∧ ∀ records : Records, decodeValue x = some records → records.weight ≤ bound := by
  have hb : Runs Q [x, .nat bound] (.letIn (.call (1 + k) [.position 0, .literal (.nat 1)])
      (.case (.primitive .lessThan [.position 2, .position 0])
        [.position 1, .field 0 (.constructor 0 [])])) out c :=
    RunsBody.inv (hQ 0 _ rfl) h
  obtain ⟨m, c₁, c₂, hcall, hcase⟩ := Runs.letIn_inv hb
  obtain ⟨vs, c₃, c₄, hargs, hbody⟩ := Runs.call_inv hcall
  obtain ⟨a₁, vs₁, c₅, c₆, rfl, ha₁, hrest⟩ := RunsList.cons_inv hargs
  obtain ⟨a₂, vs₂, c₇, c₈, rfl, ha₂, hrest₂⟩ := RunsList.cons_inv hrest
  obtain rfl := RunsList.nil_inv hrest₂
  have e₁ := Runs.var_inv ha₁
  have e₂ := Runs.val_inv ha₂
  simp only [List.getElem?_cons_zero, Option.some.injEq] at e₁
  subst e₁ e₂
  obtain ⟨tag, fs, alt, c₉, c₁₀, hop, halt, hrun⟩ := Runs.case_inv hcase
  obtain ⟨us, c₁₁, c₁₂, hus, happ⟩ := Runs.op_inv hop
  obtain ⟨u₁, us₁, c₁₃, c₁₄, rfl, hu₁, husr⟩ := RunsList.cons_inv hus
  obtain ⟨u₂, us₂, c₁₅, c₁₆, rfl, hu₂, husr₂⟩ := RunsList.cons_inv husr
  obtain rfl := RunsList.nil_inv husr₂
  have f₁ := Runs.var_inv hu₁
  have f₂ := Runs.var_inv hu₂
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at f₁ f₂
  subst f₁ f₂
  rcases m with w | _ | _ | _ <;> simp [PrimitiveOperation.apply] at happ
  obtain ⟨hv, -⟩ := happ
  have hweight : ∀ records : Records, decodeValue x = some records → records.weight ≤ bound := by
    intro records hr
    obtain ⟨c', hr', -⟩ := checkerRecords_runs hQ x records hr 1
    obtain ⟨hwv, -⟩ := RunsBody.unique hbody hr'
    have hw : w = records.weight := by
      rw [records_weight_eq]; cases hwv; ring
    by_contra hlt
    have hlt' : bound < w := by omega
    simp only [MachineValue.ofBool, decide_eq_true hlt', ↓reduceIte,
      MachineValue.constructor.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
    rw [← halt] at hrun
    exact Runs.field_constructor_nil_inv hrun
  refine ⟨?_, hweight⟩
  by_cases hlt : bound < w
  · simp only [MachineValue.ofBool, decide_eq_true hlt, ↓reduceIte,
      MachineValue.constructor.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
    rw [← halt] at hrun
    exact (Runs.field_constructor_nil_inv hrun).elim
  · simp only [MachineValue.ofBool, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
      MachineValue.constructor.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [List.getElem?_cons_zero, Option.some.injEq] at halt
    rw [← halt] at hrun
    have := Runs.var_inv hrun
    simpa using this.symm

end
end Recursion.Salted

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashBytes
public import LeanVmSecurity.Recursion.Guest.DeferredAdvice

/-! Actual canonical source reads supply ordered claim decoding and its exact serialized bytes. -/

set_option autoImplicit false
set_option maxRecDepth 2048
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimWords
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An actual guarded source field read discharges the corresponding semantic-memory access. -/
private theorem field_cell {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (offset : Nat) (value : E)
    (accessed : readField image.read (pointer * ofK (gpow offset)) = some value) :
    (Memory.mk (imageBytes image) κ).cellAt pointer offset = .ok value := by
  unfold readField at accessed
  by_cases inside : IsInK (pointer * ofK (gpow offset))
  · simp only [guard, inside, ↓reduceIte] at accessed
    exact DeferredAdvice.cellAt_of_access image small pointer offset value inside accessed
  · simp only [guard, inside, ↓reduceIte] at accessed
    contradiction

/-- Canonical source cells serialize to byte arrays of exactly sixteen bytes. -/
private theorem canonical_bytes (value : E) (canonical : IsCanonical128 value) :
    ∃ bytes, cellBytes value = .ok bytes ∧ bytes.size = 16 :=
  ⟨_, HashBytes.cell_serialized value canonical,
    cellBytes_size value _ (HashBytes.cell_serialized value canonical)⟩

/-- Four actual canonical cells decode as one claim with their exact ordered byte concatenation. -/
theorem claim_of_cells (memory : Memory) (pointer : E) (slot : Nat) (a b c d : E)
    (r0 : memory.cellAt pointer (4 * slot) = .ok a)
    (r1 : memory.cellAt pointer (4 * slot + 1) = .ok b)
    (r2 : memory.cellAt pointer (4 * slot + 2) = .ok c)
    (r3 : memory.cellAt pointer (4 * slot + 3) = .ok d)
    (ca : IsCanonical128 a) (cb : IsCanonical128 b) (cc : IsCanonical128 c) (cd : IsCanonical128 d) :
    ∃ claim, readClaim memory pointer slot = .ok claim ∧
      (([a,b,c,d].foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok ⟨claim.bytes.toArray⟩) := by
  have cells : memory.cellsAt pointer (4 * slot) 4 = .ok #[a,b,c,d] := by
    have actual := DeferredAdvice.cellsAt_ofFn memory pointer (4 * slot) 4 ![a,b,c,d] (by
      intro i
      fin_cases i
      · change memory.cellAt pointer (4 * slot + 0) = .ok a
        simpa only [Nat.add_zero] using r0
      · exact r1
      · exact r2
      · exact r3)
    exact actual
  obtain ⟨ba, ea, la⟩ := canonical_bytes a ca
  obtain ⟨bb, eb, lb⟩ := canonical_bytes b cb
  obtain ⟨bc, ec, lc⟩ := canonical_bytes c cc
  obtain ⟨bd, ed, ld⟩ := canonical_bytes d cd
  let pk := ba ++ bb
  let msg := bc ++ bd
  let claim : SignatureClaim := ⟨Vector.ofFn (fun i : Fin 32 => pk[i.val]!),
    Vector.ofFn (fun i : Fin 32 => msg[i.val]!)⟩
  have pkBytes := digestView_bytes pk (by simp only [pk, ByteArray.size_append, la, lb])
  have msgBytes := digestView_bytes msg (by simp only [msg, ByteArray.size_append, lc, ld])
  refine ⟨claim, ?_, ?_⟩
  · unfold readClaim
    change (memory.cellsAt pointer (4 * slot) 4 >>= _) = _
    rw [cells]
    change (cellBytes a >>= fun left => cellBytes b >>= fun right =>
      cellBytes c >>= fun first => cellBytes d >>= fun second =>
        Except.ok (SignatureClaim.mk (Vector.ofFn (fun i : Fin 32 => (left ++ right)[i.val]!))
          (Vector.ofFn (fun i : Fin 32 => (first ++ second)[i.val]!)))) = _
    rw [ea, eb, ec, ed]
    rfl
  · simp only [List.foldlM_cons, List.foldlM_nil, ea, eb, ec, ed]
    change Except.ok ((((ByteArray.empty ++ ba) ++ bb) ++ bc) ++ bd) = _
    rw [ByteArray.empty_append, ByteArray.append_assoc]
    apply congrArg Except.ok
    apply ByteArray.ext
    change (pk ++ msg).data = (claim.bytes).toArray
    rw [ByteArray.data_append]
    change pk.data ++ msg.data = (claim.publicKey.toList ++ claim.message.toList).toArray
    rw [← List.append_toArray claim.publicKey.toList claim.message.toList,
      Vector.toArray_toList, Vector.toArray_toList]
    exact congrArg₂ Array.append pkBytes.symm msgBytes.symm

/-- Consecutive reader slots expose the first claim before the remaining ordered suffix. -/
private theorem claims_succ (memory : Memory) (pointer : E) (start count : Nat) :
    readClaims memory pointer start (count + 1) = (do
      let claim ← readClaim memory pointer start
      let rest ← readClaims memory pointer (start + 1) count
      pure (claim :: rest)) := by
  simp only [readClaims, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, Function.comp_def,
    Nat.add_zero, Nat.succ_eq_add_one]
  have same : (fun i => readClaim memory pointer (start + (i + 1))) =
      (fun i => readClaim memory pointer (start + 1 + i)) := by
    funext i
    congr 1
    omega
  rw [same]

/-- Successful optional traversal of a nonempty input fixes its first output and remaining traversal. -/
private theorem map_cons {α β : Type} (f : α → Option β) (x : α) (xs : List α) (ys : List β)
    (checked : (x :: xs).mapM f = some ys) :
    ∃ y tail, f x = some y ∧ xs.mapM f = some tail ∧ ys = y :: tail := by
  rw [List.mapM_cons] at checked
  obtain ⟨y, first, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨tail, last, same⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨y, tail, first, last, (Option.some.inj same).symm⟩

/-- Appending a decoded claim retains exactly its bytes before the remaining ordered list. -/
private theorem claim_bytes_cons (claim : SignatureClaim) (claims : List SignatureClaim) :
    (⟨claim.bytes.toArray⟩ : ByteArray) ++ claimListBytes claims = claimListBytes (claim :: claims) := by
  apply ByteArray.ext
  simp only [ByteArray.data_append, claimListBytes, List.flatMap_cons, List.append_toArray]

/-- A serialized canonical four-cell prefix composes with the decoded claim-list suffix. -/
private theorem encode_cons (a b c d : E) (tail : List E) (claim : SignatureClaim) (claims : List SignatureClaim)
    (head : ([a,b,c,d].foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok ⟨claim.bytes.toArray⟩)
    (rest : (tail.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok (claimListBytes claims)) :
    ((a :: b :: c :: d :: tail).foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok (claimListBytes (claim :: claims)) := by
  change (([a,b,c,d] ++ tail).foldlM _ _ : Except String ByteArray) = _
  rw [List.foldlM_append, head]
  change (tail.foldlM _ (⟨claim.bytes.toArray⟩ : ByteArray) : Except String ByteArray) = _
  rw [cellBytes_foldlM_prefix, rest]
  exact congrArg Except.ok (claim_bytes_cons claim claims)

/-- Actual source reads of consecutive canonical claim cells materialize the reader's ordered list and bytes. -/
theorem range_claims {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (start count : Nat) (cells : List E)
    (accessed : (List.range' (4 * start) (4 * count)).mapM
      (fun i => readField image.read (pointer * ofK (gpow i))) = some cells)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) pointer start count = .ok claims ∧
      claims.length = count ∧
      (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok (claimListBytes claims) := by
  induction count generalizing start cells with
  | zero =>
    change some [] = some cells at accessed
    cases Option.some.inj accessed
    exact ⟨[], rfl, rfl, rfl⟩
  | succ count ih =>
    rw [show 4 * (count + 1) = 4 * count + 1 + 1 + 1 + 1 by omega] at accessed
    simp only [List.range'_succ] at accessed
    obtain ⟨a, tailA, ra, remainingA, rfl⟩ := map_cons _ _ _ _ accessed
    obtain ⟨b, tailB, rb, remainingB, rfl⟩ := map_cons _ _ _ _ remainingA
    obtain ⟨c, tailC, rc, remainingC, rfl⟩ := map_cons _ _ _ _ remainingB
    obtain ⟨d, tail, rd, remaining, rfl⟩ := map_cons _ _ _ _ remainingC
    have ca := canonical a (List.mem_cons_self ..)
    have cb := canonical b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have cc := canonical c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have cd := canonical d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have tailCanonical : ∀ cell ∈ tail, IsCanonical128 cell := by
      intro cell member
      exact canonical cell (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))))
    rw [show 4 * start + 1 + 1 + 1 + 1 = 4 * (start + 1) by omega] at remaining
    obtain ⟨claims, decoded, length, encoded⟩ := ih (start + 1) tail remaining tailCanonical
    have r2 : readField image.read (pointer * ofK (gpow (4 * start + 2))) = some c := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using rc
    have r3 : readField image.read (pointer * ofK (gpow (4 * start + 3))) = some d := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using rd
    obtain ⟨claim, first, firstEncoded⟩ := claim_of_cells _ pointer start a b c d
      (field_cell image small pointer _ _ ra) (field_cell image small pointer _ _ rb)
      (field_cell image small pointer _ _ r2) (field_cell image small pointer _ _ r3) ca cb cc cd
    refine ⟨claim :: claims, ?_, ?_, encode_cons a b c d tail claim claims firstEncoded encoded⟩
    · rw [claims_succ, first, decoded]
      rfl
    · simp only [List.length_cons, length]

/-- A source heap run beginning at an arbitrary claim slot supplies the reader's exact ordered bytes. -/
theorem source_claims_at {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (start count : Nat) (cells : List E)
    (accessed : words image.read (.heapRun (pointer * ofK (gpow (4 * start))) (4 * count)) = some cells)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) pointer start count = .ok claims ∧
      claims.length = count ∧
      (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok (claimListBytes claims) := by
  apply range_claims image small pointer start count cells _ canonical
  rw [List.range'_eq_map_range, List.mapM_map]
  simpa only [words, Function.comp_def, gpow, pow_add, ofK_mul, mul_assoc] using accessed

/-- A complete canonical source claim run decodes successfully with exactly the source's serialized bytes. -/
theorem source_claims {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (count : Nat) (cells : List E)
    (accessed : words image.read (.heapRun pointer (4 * count)) = some cells)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) pointer 0 count = .ok claims ∧
      claims.length = count ∧
      (cells.foldlM (fun bytes cell => do return bytes ++ (← cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok (claimListBytes claims) := by
  apply source_claims_at image small pointer 0 count cells _ canonical
  simpa only [Nat.mul_zero, gpow, pow_zero, show ofK 1 = 1 from map_one (algebraMap K E), mul_one] using accessed

/-- The exact ordered source-cell byte string is the decoded ordered claim-list preimage. -/
theorem source_bytes {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (start count : Nat) (cells : List E)
    (accessed : words image.read (.heapRun (pointer * ofK (gpow (4 * start))) (4 * count)) = some cells)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) pointer start count = .ok claims ∧
      claims.length = count ∧
      (⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩ : ByteArray) = claimListBytes claims := by
  obtain ⟨claims, decoded, length, encoded⟩ := source_claims_at image small pointer start count cells accessed canonical
  exact ⟨claims, decoded, length, Except.ok.inj ((HashBytes.cells_serialized cells canonical).symm.trans encoded)⟩

/-- Hashing the actual canonical source run yields the decoded claim list's ordered digest. -/
theorem source_digest {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (start count : Nat) (cells : List E)
    (accessed : words image.read (.heapRun (pointer * ofK (gpow (4 * start))) (4 * count)) = some cells)
    (canonical : ∀ cell ∈ cells, IsCanonical128 cell) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) pointer start count = .ok claims ∧
      claims.length = count ∧
      [sponge cells (some (16 * cells.length)) (fun _ => 0) 0,
       sponge cells (some (16 * cells.length)) (fun _ => 0) 1] = Commit.digestScalars (claimListDigest claims) := by
  obtain ⟨claims, decoded, length, bytes⟩ := source_bytes image small pointer start count cells accessed canonical
  refine ⟨claims, decoded, length, ?_⟩
  rw [HashBytes.sponge_digest, bytes]
  rfl

end LeanVmSecurity.Recursion.GuestReader.ClaimWords

/-
  Recursion.SecondDigest.Statements

  The verifier with a second public digest for every statement, as one program behind the
  statement's reads, and the seeding family the random-oracle theorem takes.
-/

module

public import LeanVM.SecondDigest.Claims
public import LeanVM.Protocol.EndToEnd.Sound.Statements

/-!
# Every statement of the verifier with a second public digest

As leanVM's `Statements.lean` does for its verifier:

* `Statement₂`: a leanISA program and a public input of two digests.
* `anyProgram₂`: the bytecode's length and words and the two digests' eight lanes, read as scalars,
  then the verifier program with a second public digest of that bytecode and those digests;
  `stmtHistory₂ x`, the reads of a statement, leads to its program (`after_stmtHistory₂`), and two
  statements' roots on one history are one statement's (`stmt₂_eq_of_prefix`).
* `leanVmSeeds₂`: the seedings of the statements (`leanVmSeed₂`), with the three conditions of
  leanVM's `Seeds`: the IV answer is referred to by the permutation input's first four lanes, the
  permutation input has zero capacity, and it names the statement (its lanes `4` to `7` the first
  digest, `8` to `11` the second).
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest publicDigest_injective)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/-- **A statement of the verifier with a second public digest**: a leanISA program and a public
input of two digests. -/
abbrev Statement₂ : Type := LeanIsaProgram × PublicInput₂

/-- **The verifier program with a second public digest of every statement**: the bytecode's length
and words and the two digests' lanes, read as scalars, then that bytecode's and those digests'
verifier program. -/
def anyProgram₂ : VerifierProgram Bool :=
  .read fun n ↦ readWords (kNat (n.limb 0)) fun ws ↦ readWords 4 fun ls ↦ readWords 4 fun ls' ↦
    leanVmVerifierProgram₂ ws (publicInputDigest ⟨fun i ↦ ls.getD i 0⟩)
      (publicInputDigest ⟨fun i ↦ ls'.getD i 0⟩)

/-- The scalars of a statement: the bytecode's length and words, and the two digests' lanes. -/
def stmtScalars₂ (x : Statement₂) : List E :=
  wordE (K.ofBits (bytecodeWords x.1).length) ::
    ((bytecodeWords x.1).map wordE ++ (List.ofFn x.2.first.lanes).map wordE ++
      (List.ofFn x.2.second.lanes).map wordE)

/-- **The root of a statement**: the history of its reads. -/
def stmtHistory₂ (x : Statement₂) : List Ev := (stmtScalars₂ x).map Ev.read

theorem publicInput_ofFn_lanes (p : PublicInput) :
    (⟨fun i ↦ (List.ofFn p.lanes).getD i 0⟩ : PublicInput) = p := by
  obtain ⟨lanes⟩ := p
  congr 1
  funext i
  fin_cases i <;> simp

/-- **The root of a statement leads to the statement's verifier program.** -/
theorem after_stmtHistory₂ (x : Statement₂) :
    anyProgram₂.after (stmtHistory₂ x) =
      some (leanVmVerifierProgram₂ (bytecodeWords x.1) (publicInputDigest x.2.first)
        (publicInputDigest x.2.second)) := by
  simp only [stmtHistory₂, stmtScalars₂, List.map_cons, anyProgram₂, VerifierProgram.after,
    limb_wordE, kNat_ofBits (length_bytecodeWords_lt x.1), List.map_append, List.append_assoc]
  rw [after_readWords, after_readWords' _ _ List.length_ofFn,
    ← List.append_nil ((List.map Ev.read (List.map wordE (List.ofFn x.2.second.lanes)))),
    after_readWords' _ _ List.length_ofFn, publicInput_ofFn_lanes, publicInput_ofFn_lanes]
  rfl

theorem nodeAt_stmtHistory₂ (x : Statement₂) :
    nodeAt anyProgram₂ (stmtHistory₂ x) = leanVmVerifierProgram₂ (bytecodeWords x.1)
      (publicInputDigest x.2.first) (publicInputDigest x.2.second) := by
  simp [nodeAt, after_stmtHistory₂]

theorem commits_stmtHistory₂ (x : Statement₂) : commits (stmtHistory₂ x) = [] :=
  commits_map_read _

/-- A statement's root is a root of `anyProgram₂`. -/
theorem rootOk_stmtHistory₂ (x : Statement₂) : RootOk anyProgram₂ (stmtHistory₂ x) := by
  have ha := after_stmtHistory₂ x
  exact ⟨reachable_of_after_reads _ ha, boundary_map_read (by simp [stmtScalars₂]),
    grindBits_map_read _, commits_map_read _, by simp [ha]⟩

theorem length_stmtHistory₂ (x : Statement₂) :
    (stmtHistory₂ x).length = (bytecodeWords x.1).length + 9 := by
  simp [stmtHistory₂, stmtScalars₂]

theorem grindBits_stmt₂ (x : Statement₂) (h' : List Ev) :
    grindBits (stmtHistory₂ x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

theorem lanes_injective : Function.Injective fun p : PublicInput ↦ List.ofFn p.lanes := by
  intro a b h
  obtain ⟨l⟩ := a
  obtain ⟨l'⟩ := b
  congr 1
  exact List.ofFn_injective h

/-- **Roots are prefix-free**: two roots on one history are one statement's. -/
theorem stmt₂_eq_of_prefix {x x' : Statement₂} {h : List Ev} (hx : stmtHistory₂ x <+: h)
    (hx' : stmtHistory₂ x' <+: h) : x = x' := by
  have hhead : ∀ {y y' : Statement₂}, stmtHistory₂ y <+: stmtHistory₂ y' →
      (bytecodeWords y.1).length = (bytecodeWords y'.1).length := by
    intro y y' hp
    have h0 := hp.getElem (i := 0) (by simp [length_stmtHistory₂])
    simp only [stmtHistory₂, stmtScalars₂, List.map_cons, List.getElem_cons_zero,
      Ev.read.injEq] at h0
    exact ofBits_injective (length_bytecodeWords_lt _) (length_bytecodeWords_lt _)
      (wordE_injective h0)
  have heq : stmtHistory₂ x = stmtHistory₂ x' := by
    rcases List.prefix_or_prefix_of_prefix hx hx' with hp | hp
    · exact hp.eq_of_length (by rw [length_stmtHistory₂, length_stmtHistory₂, hhead hp])
    · exact (hp.eq_of_length (by rw [length_stmtHistory₂, length_stmtHistory₂, hhead hp])).symm
  have hs : stmtScalars₂ x = stmtScalars₂ x' :=
    List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) heq
  simp only [stmtScalars₂, List.cons.injEq] at hs
  obtain ⟨hl, hs⟩ := hs
  have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length :=
    ofBits_injective (length_bytecodeWords_lt _) (length_bytecodeWords_lt _) (wordE_injective hl)
  obtain ⟨hw1, hp2⟩ := List.append_inj hs (by simp [hlen])
  obtain ⟨hw, hp1⟩ := List.append_inj hw1 (by simp [hlen])
  have hw' := List.map_injective_iff.mpr wordE_injective hw
  have hp1' := List.map_injective_iff.mpr wordE_injective hp1
  have hp2' := List.map_injective_iff.mpr wordE_injective hp2
  obtain ⟨prog, ⟨a, b⟩⟩ := x
  obtain ⟨prog', ⟨a', b'⟩⟩ := x'
  have h1 := bytecodeWords_injective hw'
  have ha : a = a' := lanes_injective hp1'
  have hb : b = b' := lanes_injective hp2'
  subst h1 ha hb
  rfl

/-! ## The seedings -/

/-- The second digest of a seeding's permutation input: its lanes `8 … 11`. -/
def sdOf (t : KeccakState) : Digest :=
  #v[Keccak.lane t 8, Keccak.lane t 9, Keccak.lane t 10, Keccak.lane t 11]

theorem laneDigest_seedInput₂ (iv pd sd : Digest) : laneDigest (seedInput₂ iv pd sd) = iv := by
  ext i hi
  simp only [laneDigest]
  interval_cases i <;> simp [seedInput₂, lane_ofFn]

theorem pdOf_seedInput₂ (iv pd sd : Digest) : pdOf (seedInput₂ iv pd sd) = pd := by
  ext i hi
  simp only [pdOf]
  interval_cases i <;> simp [seedInput₂, lane_ofFn]

theorem sdOf_seedInput₂ (iv pd sd : Digest) : sdOf (seedInput₂ iv pd sd) = sd := by
  ext i hi
  simp only [sdOf]
  interval_cases i <;> simp [seedInput₂, lane_ofFn]

theorem capOf_seedInput₂ (iv pd sd : Digest) : capOf (seedInput₂ iv pd sd) = 0 := by
  funext i
  rw [capOf, seedInput₂, lane_ofFn _ _ (by omega)]
  simp only [show ¬ (16 + (i : ℕ) < 4) by omega, show ¬ (16 + (i : ℕ) < 8) by omega,
    show ¬ (16 + (i : ℕ) < 12) by omega, ↓reduceDIte]
  rfl

/-- The seeding with a second public digest has one hash step, the IV's. -/
theorem length_leanVmSeed₂_hs (bytecode : List K) (pd sd : Digest) :
    (leanVmSeed₂ bytecode pd sd).hs.length = 1 := rfl

/-- **The seedings of the statements of the verifier with a second public digest**: the
statement's seeding (`leanVmSeed₂`) and root. -/
def leanVmSeeds₂ : Seeds Statement₂ where
  seed x := leanVmSeed₂ (bytecodeWords x.1) (publicInputDigest x.2.first)
    (publicInputDigest x.2.second)
  root := stmtHistory₂
  offs := []
  refs x ds hds i hi := by
    rw [length_leanVmSeed₂_hs] at hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hds]
    rw [hds] at hi
    interval_cases i
    left
    show laneDigest (seedInput₂ (ds.getD 0 default) (publicInputDigest x.2.first)
      (publicInputDigest x.2.second)) = ds[0]
    rw [laneDigest_seedInput₂, hd0]
  cap0 x ds := capOf_seedInput₂ _ _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [leanVmSeed₂, laneDigest_seedInput₂] using this
    have hpd : publicInputDigest x.2.first = publicInputDigest x'.2.first := by
      have := congrArg pdOf he
      simpa [leanVmSeed₂, pdOf_seedInput₂] using this
    have hsd : publicInputDigest x.2.second = publicInputDigest x'.2.second := by
      have := congrArg sdOf he
      simpa [leanVmSeed₂, sdOf_seedInput₂] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [leanVmSeed₂, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    have hb := List.append_cancel_left (hH _ _ _ hH0 hH0')
    have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length := by
      have := congrArg List.length hb
      rw [length_flatMap_kBytes, length_flatMap_kBytes] at this
      omega
    have hw := bytecodeWords_injective (flatMap_kBytes_inj hlen hb)
    obtain ⟨prog, ⟨a, b⟩⟩ := x
    obtain ⟨prog', ⟨a', b'⟩⟩ := x'
    have h1 : prog = prog' := hw
    have h2 : a = a' := publicDigest_injective hpd
    have h3 : b = b' := publicDigest_injective hsd
    subst h1 h2 h3
    rfl

end
end Recursion.SecondDigest

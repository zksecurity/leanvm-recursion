/-
  Recursion.NodeExtractor.MovesCost

  The prices of the verifier's moves, compiled.
-/

module

public import Recursion.NodeExtractor.MovesC
public import Recursion.TreeProgram.KeccakCost

/-!
# The prices of the verifier's moves

Prices of the compiled moves of `Recursion/NodeExtractor/Moves.lean` on a state whose sponge holds
at most four waiting scalars (`SpongeOk`, kept by every move: `absorbK_ok`, …):

* the sponge: a permutation `permKPrice` (leanVM's compiled Keccak-f[1600], `Bounds.keccakF_cost`,
  and the duplex input), an absorption `absorbKPrice`, a squeeze `squeezeKPrice`;
* a read, `n` reads, a sample, `n` samples.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The sponge's invariant -/

/-- **The sponge holds at most four waiting scalars**, their tags words. -/
def SpongeOk (sp : Sponge) : Prop := sp.pending.length ≤ 4 ∧ ∀ p ∈ sp.pending, p.2 < 2 ^ 64

theorem permK_ok (sp : Sponge) : SpongeOk (permK sp) := by
  simp [SpongeOk, permK]

theorem absorbK_ok {sp : Sponge} (h : SpongeOk sp) (x : E) {tag : ℕ} (ht : tag < 2 ^ 64) :
    SpongeOk (absorbK sp x tag) := by
  unfold absorbK
  by_cases hc : sp.pending.length = rateScalars
  · simp only [hc, ↓reduceIte]
    refine ⟨by simp [permK], fun p hp ↦ ?_⟩
    simp only [permK, List.nil_append, List.mem_singleton] at hp
    rw [hp]; exact ht
  · simp only [hc, ↓reduceIte]
    refine ⟨?_, fun p hp ↦ ?_⟩
    · simp only [List.length_append, List.length_singleton]
      have := h.1
      simp only [rateScalars] at hc
      omega
    · rcases List.mem_append.1 hp with hp | hp
      · exact h.2 p hp
      · rw [List.mem_singleton.1 hp]; exact ht

theorem squeezeK_ok (sp : Sponge) : SpongeOk (squeezeK sp).2 := permK_ok sp

/-! ## What the reads return -/

theorem readNS_length : ∀ (n : ℕ) (s : VerifierProgramState) {r : List E × VerifierProgramState},
    readNS n s = some r → r.1.length = n
  | 0, _, r, hr => by simp only [readNS, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, s, r, hr => by
    simp only [readNS] at hr
    obtain ⟨r1, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp [readNS_length n _ ht]

/-! ## The sponge's prices -/

variable (P : MachineProgram)

/-- **A permutation of the sponge**: leanVM's compiled Keccak-f[1600] and the duplex input. -/
def permKPrice : ℕ := 360000

/-- **A scalar absorbed.** -/
def absorbKPrice : ℕ := permKPrice + 110

/-- **A challenge squeezed.** -/
def squeezeKPrice : ℕ := permKPrice + 40

/-- **A scalar read.** -/
def readSPrice : ℕ := absorbKPrice + 30

/-- **A challenge sampled.** -/
def sampleSPrice : ℕ := squeezeKPrice + 30

/-- **A round polynomial of `c` coefficients**, in either mode. -/
def roundPrice (c : ℕ) : ℕ := (c + 1) * (readSPrice + 60) + 400 * c + 1300

theorem pendingLanes_cost (hP : Includes P Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.costDeps)
    (pending : List (E × ℕ)) (h : pending.length ≤ 4) (ht : ∀ p ∈ pending, p.2 < 2 ^ 64) :
    machineCost P Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.costIdx [encodeValue pending] ≤ 400 := by
  rw [Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.costEq P hP]
  have h1 := map_cost P (by includes) _
    (.closure Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.lam0.costSpec P (by includes) a))
    26 pending (fun a ha ↦ by
      rw [appCost_fn, List.nil_append, Auto.LeanVM.Protocol.Compile.pendingLanes.c1185.lam0.costEq P (by includes),
        List.length_nil]
      obtain ⟨x, t⟩ := a
      show limbCount t + 23 + 2 + 0 ≤ 26
      rw [limbs_of_lt (ht _ ha)])
  have h2 := flatten_map_cost P (by includes) 4
    (fun x : E × ℕ ↦ Prod.casesOn x fun fst snd ↦
      [(fst.limb 0).lane, (fst.limb 1).lane, (fst.limb 2).lane, snd.toUInt64]) pending
    (fun _ _ ↦ by simp)
  nlinarith

theorem duplexInput_cost (hP : Includes P Auto.LeanVM.Protocol.Compile.duplexInput.c1183.costDeps)
    (sp : Sponge) (h : SpongeOk sp) :
    machineCost P Auto.LeanVM.Protocol.Compile.duplexInput.c1183.costIdx [encodeValue sp] ≤ 17000 := by
  rw [Auto.LeanVM.Protocol.Compile.duplexInput.c1183.costEq P hP]
  have hpl := pendingLanes_cost P (by includes) sp.pending h.1 h.2
  have hlen : (pendingLanes sp.pending).length ≤ 16 := by
    simp only [pendingLanes, List.length_flatMap, List.length_cons, List.length_nil]
    have := h.1
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hof := ofFnFrom_cost P (by includes) (n := 25) (by norm_num) _
    (.closure Auto.LeanVM.Protocol.Compile.duplexInput.c1183.lam0.costIdx [encodeValue sp])
    (fun i ↦ RunsApp.of_spec (Auto.LeanVM.Protocol.Compile.duplexInput.c1183.lam0.costSpec P (by includes) sp i))
    660 (fun i ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append,
        Auto.LeanVM.Protocol.Compile.duplexInput.c1183.lam0.costEq P (by includes)]
      have hg := getD_cost P (by includes) (pendingLanes sp.pending) i.val 0 (by omega)
      simp only [List.length_cons, List.length_nil]
      rw [limbs_of_lt (by omega : i.val < 2 ^ 64)]
      split <;> omega) 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at hof
  rw [ofFnFrom_length]
  omega

theorem permKC_cost (hP : Includes P permKC.costDeps) (sp : Sponge) (h : SpongeOk sp) :
    machineCost P permKC.costIdx [encodeValue sp] ≤ permKPrice := by
  rw [permKC.costEq P hP]
  have h1 := duplexInput_cost P (by includes) sp h
  have h2 := keccakF_cost P (by includes) (by includes) (duplexInput sp)
  rw [Auto.LeanVM.Parameters.keccakRC.c295.costEq P (by includes)]
  unfold permKPrice
  omega

theorem absorbKC_cost (hP : Includes P absorbKC.costDeps) (sp : Sponge) (h : SpongeOk sp) (x : E)
    (tag : ℕ) : machineCost P absorbKC.costIdx [encodeValue sp, encodeValue x, encodeValue tag] ≤
      absorbKPrice := by
  rw [absorbKC.costEq P hP]
  have h1 := length_cost P (by includes) sp.pending (by have := h.1; omega)
  have hl := h.1
  have h3 := permKC_cost P (by includes) sp h
  simp only [rateScalars] at hl ⊢
  rw [limbs_of_lt (by omega : sp.pending.length < 2 ^ 64), limbs_of_lt (by norm_num : (4 : ℕ) < 2 ^ 64)]
  by_cases hc : sp.pending.length = 4
  · have h2 := append_cost P (by includes) (permK sp).pending [(x, tag)]
    simp only [hc, ↓reduceIte, permK, List.length_nil] at h2 ⊢
    unfold absorbKPrice
    omega
  · have h2 := append_cost P (by includes) sp.pending [(x, tag)]
    simp only [hc, ↓reduceIte] at h2 ⊢
    unfold absorbKPrice
    omega

theorem squeezeKC_cost (hP : Includes P squeezeKC.costDeps) (sp : Sponge) (h : SpongeOk sp) :
    machineCost P squeezeKC.costIdx [encodeValue sp] ≤ squeezeKPrice := by
  rw [squeezeKC.costEq P hP, Auto.LeanVM.Protocol.Compile.challengeOf.c1189.costEq P (by includes)]
  have := permKC_cost P (by includes) sp h
  unfold squeezeKPrice
  omega

/-! ## Reads and samples -/

/-- **The state's sponge holds at most four waiting scalars, their tags words.** -/
def StateOk (s : VerifierProgramState) : Prop := SpongeOk s.sponge

theorem readS_ok {s : VerifierProgramState} (h : StateOk s) {r : E × VerifierProgramState}
    (hr : readS s = some r) : StateOk r.2 := by
  unfold readS at hr
  split at hr
  · simp at hr
  · obtain rfl := Option.some.inj hr
    exact absorbK_ok h _ (by simp [dsObserve])

theorem readNS_ok : ∀ (n : ℕ) {s : VerifierProgramState}, StateOk s →
    ∀ {r : List E × VerifierProgramState}, readNS n s = some r → StateOk r.2
  | 0, s, h, r, hr => by simp only [readNS, Option.some.injEq] at hr; subst hr; exact h
  | n + 1, s, h, r, hr => by
    simp only [readNS] at hr
    obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact (readNS_ok n (readS_ok h h1) ht : StateOk t.2)

theorem sampleS_ok {s : VerifierProgramState} (_h : StateOk s) : StateOk (sampleS s).2 :=
  squeezeK_ok s.sponge

theorem sampleNS_ok : ∀ (n : ℕ) {s : VerifierProgramState}, StateOk s → StateOk (sampleNS n s).2
  | 0, _, h => h
  | n + 1, _, h => sampleNS_ok n (sampleS_ok h)

theorem readSC_cost (hP : Includes P readSC.costDeps) (s : VerifierProgramState) (h : StateOk s) :
    machineCost P readSC.costIdx [encodeValue s] ≤ readSPrice := by
  rw [readSC.costEq P hP]
  have := absorbKC_cost P (by includes) s.sponge h
  rcases s.stream with _ | ⟨x, xs⟩
  · simp only; unfold readSPrice; omega
  · simp only; have := this x dsObserve; unfold readSPrice; omega

theorem readNS_cost (hP : Includes P Auto.Recursion.NodeExtractor.readNS.c1194.costDeps) :
    ∀ (n : ℕ) (s : VerifierProgramState), n < 2 ^ 64 → StateOk s →
      machineCost P Auto.Recursion.NodeExtractor.readNS.c1194.costIdx [encodeValue n, encodeValue s] ≤
        (readSPrice + 60) * n + 11
  | 0, s, _, _ => by rw [Auto.Recursion.NodeExtractor.readNS.c1194.costEq_zero P hP]; omega
  | n + 1, s, hn, h => by
    rw [Auto.Recursion.NodeExtractor.readNS.c1194.costEq_succ P hP, limbs_of_lt hn]
    have h1 := readSC_cost P (by includes) s h
    rcases hr : readS s with _ | r
    · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
        (fun r ↦ RunsApp.of_spec (Auto.Recursion.NodeExtractor.readNS.c1194.lam0.costSpec P (by includes) n r))]
      nlinarith
    · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
        (fun r ↦ RunsApp.of_spec (Auto.Recursion.NodeExtractor.readNS.c1194.lam0.costSpec P (by includes) n r)),
        appCost_fn, List.cons_append, List.nil_append]
      erw [Auto.Recursion.NodeExtractor.readNS.c1194.lam0.costEq P (by includes)]
      have h2 := readNS_cost hP n r.2 (by omega) (readS_ok h hr)
      have h3 := optionMap_cost P (by includes) _ (.closure readNSC.lam0.lam0.costIdx [encodeValue r])
        (fun t ↦ RunsApp.of_spec (readNSC.lam0.lam0.costSpec P (by includes) r t)) 20 (readNS n r.2)
        (fun t _ ↦ by
          rw [appCost_fn, List.cons_append, List.nil_append, readNSC.lam0.lam0.costEq P (by includes)]
          simp)
      simp only [List.length_cons, List.length_nil]
      nlinarith

theorem sampleSC_cost (hP : Includes P sampleSC.costDeps) (s : VerifierProgramState) (h : StateOk s) :
    machineCost P sampleSC.costIdx [encodeValue s] ≤ sampleSPrice := by
  rw [sampleSC.costEq P hP]
  have := squeezeKC_cost P (by includes) s.sponge h
  unfold sampleSPrice
  omega

theorem sampleNS_cost (hP : Includes P Auto.Recursion.NodeExtractor.sampleNS.c1198.costDeps) :
    ∀ (n : ℕ) (s : VerifierProgramState), n < 2 ^ 64 → StateOk s →
      machineCost P Auto.Recursion.NodeExtractor.sampleNS.c1198.costIdx [encodeValue n, encodeValue s] ≤
        (sampleSPrice + 30) * n + 9
  | 0, s, _, _ => by rw [Auto.Recursion.NodeExtractor.sampleNS.c1198.costEq_zero P hP]; omega
  | n + 1, s, hn, h => by
    rw [Auto.Recursion.NodeExtractor.sampleNS.c1198.costEq_succ P hP, limbs_of_lt hn]
    have h1 := sampleSC_cost P (by includes) s h
    have h2 := sampleNS_cost hP n (sampleS s).2 (by omega) (sampleS_ok h)
    nlinarith

theorem sampleNSC_cost (hP : Includes P sampleNSC.costDeps) (n : ℕ) (s : VerifierProgramState)
    (hn : n < 2 ^ 64) (h : StateOk s) :
    machineCost P sampleNSC.costIdx [encodeValue n, encodeValue s] ≤ (sampleSPrice + 30) * n + 9 := by
  cases n with
  | zero => rw [sampleNSC.costEq_zero P hP]; omega
  | succ n =>
    rw [sampleNSC.costEq_succ P hP, limbs_of_lt hn]
    have h1 := sampleSC_cost P (by includes) s h
    have h2 := sampleNS_cost P (by includes) n (sampleS s).2 (by omega) (sampleS_ok h)
    nlinarith

/-! ## Round polynomials -/

theorem sumEC_cost (hP : Includes P sumEC.costDeps) (l : List E) :
    machineCost P sumEC.costIdx [encodeValue l] ≤ 41 * l.length + 13 := by
  rw [sumEC.costEq P hP]
  have := listFoldl_le P (by includes) (fun a b : E ↦ a + b) (.closure sumEC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (sumEC.lam0.costSpec P (by includes) a b)) 30 (fun _ ↦ True) l 0 trivial
    (fun acc _ b _ ↦ ⟨trivial, by
      rw [appCost_fn, List.nil_append, sumEC.lam0.costEq P (by includes)]
      simp⟩)
  omega

theorem roundPlainSC_cost (hP : Includes P roundPlainSC.costDeps) (count : ℕ) (claim : E)
    (s : VerifierProgramState) (hc : count < 2 ^ 64) (h : StateOk s) :
    machineCost P roundPlainSC.costIdx [encodeValue count, encodeValue claim, encodeValue s] ≤
      roundPrice count := by
  rw [roundPlainSC.costEq P hP]
  have h1 := readSC_cost P (by includes) s h
  rcases hr : readS s with _ | r
  · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
      (fun r ↦ RunsApp.of_spec (roundPlainSC.lam0.costSpec P (by includes) count claim r))]
    unfold roundPrice
    nlinarith
  · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
      (fun r ↦ RunsApp.of_spec (roundPlainSC.lam0.costSpec P (by includes) count claim r)),
      appCost_fn, List.cons_append, List.cons_append, List.nil_append,
      roundPlainSC.lam0.costEq P (by includes), limbs_of_lt hc]
    have h2 := readNS_cost P (by includes) (count - 2) r.2 (by omega) (readS_ok h hr)
    have h3 := optionMap_cost P (by includes) _
      (.closure roundPlainSC.lam0.lam0.costIdx [encodeValue claim, encodeValue r])
      (fun t ↦ RunsApp.of_spec (roundPlainSC.lam0.lam0.costSpec P (by includes) claim r t))
      (123 * (count - 2) + 100) (readNS (count - 2) r.2)
      (fun t ht ↦ by
        rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
          roundPlainSC.lam0.lam0.costEq P (by includes)]
        have := sumEC_cost P (by includes) t.1
        have hl : t.1.length = count - 2 := readNS_length (count - 2) r.2 ht
        simp only [List.length_cons, List.length_nil]
        omega)
    simp only [List.length_cons, List.length_nil]
    have h4 : (readSPrice + 60) * (count - 2) ≤ (readSPrice + 60) * count :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e : (count + 1) * (readSPrice + 60) = (readSPrice + 60) * count + (readSPrice + 60) := by ring
    unfold roundPrice
    omega

theorem roundEqSC_cost (hP : Includes P roundEqSC.costDeps) (count : ℕ) (claim eqFactor : E)
    (s : VerifierProgramState) (hc : count < 2 ^ 64) (h : StateOk s) :
    machineCost P roundEqSC.costIdx [encodeValue count, encodeValue claim, encodeValue eqFactor,
      encodeValue s] ≤ roundPrice count := by
  rw [roundEqSC.costEq P hP, limbs_of_lt hc]
  have h2 := readNS_cost P (by includes) (count - 1) s (by omega) h
  have h3 := optionMap_cost P (by includes) _
    (.closure roundEqSC.lam0.costIdx [encodeValue claim, encodeValue eqFactor])
    (fun t ↦ RunsApp.of_spec (roundEqSC.lam0.costSpec P (by includes) claim eqFactor t))
    (369 * (count - 1) + 1100) (readNS (count - 1) s)
    (fun t ht ↦ by
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        roundEqSC.lam0.costEq P (by includes)]
      have := sumEC_cost P (by includes) t.1
      have hl : t.1.length = count - 1 := readNS_length (count - 1) s ht
      simp only [List.length_cons, List.length_nil]
      omega)
  have h4 : (readSPrice + 60) * (count - 1) ≤ (readSPrice + 60) * count :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have e : (count + 1) * (readSPrice + 60) = (readSPrice + 60) * count + (readSPrice + 60) := by ring
  unfold roundPrice
  omega

theorem roundPolySC_cost (hP : Includes P roundPolySC.costDeps) (count : ℕ) (claim : E)
    (eq : Option E) (s : VerifierProgramState) (hc : count < 2 ^ 64) (h : StateOk s) :
    machineCost P roundPolySC.costIdx [encodeValue count, encodeValue claim, encodeValue eq,
      encodeValue s] ≤ roundPrice count + 8 := by
  rw [roundPolySC.costEq P hP]
  cases eq with
  | none => have := roundPlainSC_cost P (by includes) count claim s hc h; simp only; omega
  | some e => have := roundEqSC_cost P (by includes) count claim e s hc h; simp only; omega

theorem roundPlainS_ok {count : ℕ} {claim : E} {s : VerifierProgramState} (h : StateOk s)
    {r : List E × VerifierProgramState} (hr : roundPlainS count claim s = some r) : StateOk r.2 := by
  unfold roundPlainS at hr
  obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact (readNS_ok _ (readS_ok h h1) ht : StateOk t.2)

theorem roundEqS_ok {count : ℕ} {claim eqFactor : E} {s : VerifierProgramState} (h : StateOk s)
    {r : List E × VerifierProgramState} (hr : roundEqS count claim eqFactor s = some r) :
    StateOk r.2 := by
  unfold roundEqS at hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact (readNS_ok _ h ht : StateOk t.2)

theorem roundPolyS_ok {count : ℕ} {claim : E} {eq : Option E} {s : VerifierProgramState}
    (h : StateOk s) {r : List E × VerifierProgramState} (hr : roundPolyS count claim eq s = some r) :
    StateOk r.2 := by
  cases eq with
  | none => exact roundPlainS_ok h hr
  | some e => exact roundEqS_ok h hr

/-! ## Proofs of work and roots -/

/-- **A proof of work**: the nonce absorbed and a challenge squeezed. -/
def grindPrice : ℕ := absorbKPrice + squeezeKPrice + 100

theorem powOkC_cost (hP : Includes P powOkC.costDeps) (bits : ℕ) (hb : bits < 64) (c : E) :
    machineCost P powOkC.costIdx [encodeValue bits, encodeValue c] ≤ 9 := by
  rw [powOkC.costEq P hP]
  have h2 : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hb
  have h1 : 1 <<< bits < 2 ^ 64 := by rw [Nat.one_shiftLeft]; exact h2
  have h3 := (c.limb 0).lane.toNat_lt
  rw [limbs_of_lt h1, limbs_of_lt (by omega : bits < 2 ^ 64), limbs_of_lt h3, limbs_of_lt h2,
    limbs_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) h3)]
  norm_num

theorem grindSC_cost (hP : Includes P grindSC.costDeps) (bits : ℕ) (hb : bits < 64)
    (s : VerifierProgramState) (h : StateOk s) :
    machineCost P grindSC.costIdx [encodeValue bits, encodeValue s] ≤ grindPrice := by
  rw [grindSC.costEq P hP, limbs_of_lt (by omega : bits < 2 ^ 64)]
  split
  · unfold grindPrice; omega
  · rcases s.stream with _ | ⟨n, xs⟩
    · simp only; unfold grindPrice; omega
    · simp only
      have h1 := absorbKC_cost P (by includes) s.sponge h n dsPowNonce
      have h2 := squeezeKC_cost P (by includes) _ (absorbK_ok h n (tag := dsPowNonce) (by simp [dsPowNonce]))
      have h3 := powOkC_cost P (by includes) bits hb (squeezeK (absorbK s.sponge n dsPowNonce)).1
      rcases hq : squeezeK (absorbK s.sponge n dsPowNonce) with ⟨c, sp⟩
      rw [hq] at h3
      simp only at h3 ⊢
      unfold grindPrice
      split <;> omega

theorem grindS_ok {bits : ℕ} {s : VerifierProgramState} (h : StateOk s) {s' : VerifierProgramState}
    (hr : grindS bits s = some s') : StateOk s' := by
  unfold grindS at hr
  split at hr
  · obtain rfl := Option.some.inj hr; exact h
  · split at hr
    · simp at hr
    · rename_i n xs _
      rcases hq : squeezeK (absorbK s.sponge n dsPowNonce) with ⟨c, sp⟩
      simp only [hq] at hr
      split at hr
      · obtain rfl := Option.some.inj hr
        have := squeezeK_ok (absorbK s.sponge n dsPowNonce)
        rw [hq] at this
        exact this
      · simp at hr

/-- **A root read**, the state holding `r` roots. -/
def commitPrice (r : ℕ) : ℕ := 2 * absorbKPrice + 11 * r + 120

theorem commitSC_cost (hP : Includes P commitSC.costDeps) (height width : ℕ)
    (s : VerifierProgramState) (h : StateOk s) :
    machineCost P commitSC.costIdx [encodeValue height, encodeValue width, encodeValue s] ≤
      commitPrice s.roots.length := by
  rw [commitSC.costEq P hP]
  rcases s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
  · simp only; unfold commitPrice; omega
  · simp only; unfold commitPrice; omega
  · simp only
    have hd := digestOfScalars_cost P (by includes) (x0, x1)
    rcases digestFromHalves (x0, x1) with _ | root
    · simp only; unfold commitPrice; omega
    · simp only
      have h1 := absorbKC_cost P (by includes) s.sponge h x0 dsObserve
      have h2 := absorbKC_cost P (by includes) _ (absorbK_ok h x0 (tag := dsObserve) (by simp [dsObserve])) x1 dsObserve
      have h3 := append_cost P (by includes) s.roots [(root, height, width)]
      unfold commitPrice
      omega

theorem commitS_ok {height width : ℕ} {s : VerifierProgramState} (h : StateOk s)
    {s' : VerifierProgramState} (hr : commitS height width s = some s') : StateOk s' := by
  unfold commitS at hr
  split at hr
  · rename_i x0 x1 xs _
    split at hr
    · obtain rfl := Option.some.inj hr
      exact absorbK_ok (absorbK_ok h x0 (tag := dsObserve) (by simp [dsObserve])) x1 (tag := dsObserve) (by simp [dsObserve])
    · simp at hr
  · simp at hr

theorem commitS_roots {height width : ℕ} {s : VerifierProgramState} {s' : VerifierProgramState}
    (hr : commitS height width s = some s') :
    ∃ root, s'.roots = s.roots ++ [(root, height, width)] := by
  unfold commitS at hr
  split at hr
  · split at hr
    · rename_i root _
      obtain rfl := Option.some.inj hr
      exact ⟨root, rfl⟩
    · simp at hr
  · simp at hr

/-! ## Limbs -/

theorem limbs_le_three {x : ℕ} (h : x < 2 ^ 192) : limbCount x ≤ 3 := by
  unfold limbCount
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := (Nat.log2_lt (by omega)).2 h
    omega

theorem eToNat_lt (e : E) : eToNat e < 2 ^ 192 := by
  unfold eToNat kToNat
  have h0 := (e.limb 0).toBitVec.isLt
  have h1 := (e.limb 1).toBitVec.isLt
  have h2 := (e.limb 2).toBitVec.isLt
  omega

/-! ## The query positions -/

theorem eToNatC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.eToNat.c1211.costDeps) (e : E) :
    machineCost P Auto.LeanVM.Protocol.Verifier.eToNat.c1211.costIdx [encodeValue e] ≤ 40 := by
  rw [Auto.LeanVM.Protocol.Verifier.eToNat.c1211.costEq P hP]
  have h0 : kToNat (e.limb 0) < 2 ^ 64 := (e.limb 0).toBitVec.isLt
  have h1 : kToNat (e.limb 1) < 2 ^ 64 := (e.limb 1).toBitVec.isLt
  have h2 : kToNat (e.limb 2) < 2 ^ 64 := (e.limb 2).toBitVec.isLt
  have a1 := limbs_le_two (x := 1 <<< 64) (by norm_num)
  have a2 := limbs_le_two (x := 2 ^ 64 * kToNat (e.limb 1)) (by omega)
  have a3 := limbs_le_two (x := 2 ^ 64) (by norm_num)
  have a4 := limbs_le_two (x := kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1)) (by omega)
  have a5 := limbs_le_three (x := 1 <<< 128) (by norm_num)
  have a6 := limbs_le_three (x := 2 ^ 128 * kToNat (e.limb 2)) (by omega)
  have a7 := limbs_le_three (x := 2 ^ 128) (by norm_num)
  have a8 := limbs_le_three (x := kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1) +
    2 ^ 128 * kToNat (e.limb 2)) (by omega)
  rw [limbs_of_lt h0, limbs_of_lt h1, limbs_of_lt h2]
  omega

theorem sampleQueriesS_ok (depth : ℕ) : ∀ (n remaining : ℕ) {s : VerifierProgramState},
    StateOk s → StateOk (sampleQueriesS depth n remaining s).2
  | 0, _, _, h => h
  | n + 1, remaining, s, h => by
    unfold sampleQueriesS
    split
    · exact h
    · exact sampleQueriesS_ok depth n _ (sampleS_ok h)

/-- **The query positions**, `n` challenges at most. -/
def sampleQueriesPrice (n : ℕ) : ℕ := (sampleSPrice + 14000) * n + 9

theorem sampleQueriesS_cost (hP : Includes P Auto.Recursion.NodeExtractor.sampleQueriesS.c1213.costDeps)
    (depth : ℕ) (hd : depth < 64) :
    ∀ (n remaining : ℕ) (s : VerifierProgramState), n < 2 ^ 64 → remaining < 2 ^ 64 → StateOk s →
      machineCost P Auto.Recursion.NodeExtractor.sampleQueriesS.c1213.costIdx
        [encodeValue depth, encodeValue n, encodeValue remaining, encodeValue s] ≤ sampleQueriesPrice n
  | 0, _, _, _, _, _ => by
    rw [Auto.Recursion.NodeExtractor.sampleQueriesS.c1213.costEq_zero P hP]; unfold sampleQueriesPrice; omega
  | n + 1, remaining, s, hn, hr, h => by
    rw [Auto.Recursion.NodeExtractor.sampleQueriesS.c1213.costEq_succ P hP]
    rw [limbs_of_lt hn, limbs_of_lt hr]
    split
    · unfold sampleQueriesPrice; nlinarith
    · have hm : min (192 / depth) remaining ≤ 192 := le_trans (min_le_left _ _) (Nat.div_le_self _ _)
      have h1 := sampleSC_cost P (by includes) s h
      have h2 := eToNatC_cost P (by includes) (sampleS s).1
      have h3 := rangeLoop_cost P (by includes) (min (192 / depth) remaining) [] (by omega)
      have hlt := eToNat_lt (sampleS s).1
      have h4 := map_cost P (by includes) _
        (.closure sampleQueriesSC.lam0.costIdx [encodeValue depth, encodeValue (eToNat (sampleS s).1),
          encodeValue (sampleS s)])
        (fun c ↦ RunsApp.of_spec (sampleQueriesSC.lam0.costSpec P (by includes) depth _ _ c)) 30
        (List.range (min (192 / depth) remaining))
        (fun c hc ↦ by
          rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
            sampleQueriesSC.lam0.costEq P (by includes)]
          have hc' := List.mem_range.1 hc
          have hc2 : c < 192 := lt_of_lt_of_le hc' hm
          have e1 : c * depth < 2 ^ 64 := by nlinarith
          have e2 : 1 <<< depth < 2 ^ 64 := by
            rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hd
          have e3 : 2 ^ depth < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hd
          have e4 := limbs_le_three (x := eToNat (sampleS s).1 >>> (c * depth))
            (lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt)
          have e5 := limbs_le_three hlt
          rw [limbs_of_lt e1, limbs_of_lt (by omega : c < 2 ^ 64), limbs_of_lt (by omega : depth < 2 ^ 64),
            limbs_of_lt e2, limbs_of_lt e3]
          simp only [List.length_cons, List.length_nil]
          omega)
      have h5 := sampleQueriesS_cost hP depth hd n (remaining - min (192 / depth) remaining)
        (sampleS s).2 (by omega) (by omega) (sampleS_ok h)
      have h6 := append_cost P (by includes)
        ((List.range (min (192 / depth) remaining)).map
          fun c ↦ eToNat (sampleS s).1 >>> (c * depth) % 2 ^ depth)
        (sampleQueriesS depth n (remaining - min (192 / depth) remaining) (sampleS s).2).1
      rw [List.length_map, List.length_range] at h6
      rw [List.length_range] at h4
      have hdv : 192 / depth ≤ 192 := Nat.div_le_self _ _
      rw [limbs_of_lt (by omega : depth < 2 ^ 64), limbs_of_lt (by omega : 192 / depth < 2 ^ 64),
        limbs_of_lt (by omega : min (192 / depth) remaining < 2 ^ 64)]
      have e : (sampleSPrice + 14000) * (n + 1) = (sampleSPrice + 14000) * n + (sampleSPrice + 14000) := by
        ring
      unfold sampleQueriesPrice at h5 ⊢
      split <;> omega

/-! ## The openings -/

/-- Word lists compared (`List.beq`, `beq.c1226`): `16` per word of the first, `10` at the end. -/
theorem listBeqU64_cost (hP : Includes P Auto.List.beq.c1226.costDeps) :
    ∀ x y : List UInt64, machineCost P Auto.List.beq.c1226.costIdx [encodeValue x, encodeValue y] ≤
      16 * x.length + 10 := by
  intro x
  induction x with
  | nil => intro y; rw [Auto.List.beq.c1226.costEq P hP]; cases y <;> simp
  | cons a x ih =>
    intro y
    rw [Auto.List.beq.c1226.costEq_cons P hP]
    cases y with
    | nil => simp
    | cons b y =>
      have := ih y
      simp only [List.length_cons]
      split_ifs <;> omega

theorem lengthIs_cost (hP : Includes P Auto.Recursion.NodeExtractor.lengthIs.c1215.costDeps)
    {α : Type} [MachineEncoding α] :
    ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      machineCost P Auto.Recursion.NodeExtractor.lengthIs.c1215.costIdx [encodeValue n, encodeValue l] ≤
        15 * n + 10
  | 0, l, _ => by
    rw [Auto.Recursion.NodeExtractor.lengthIs.c1215.costEq_zero P hP]; cases l <;> simp
  | n + 1, l, hn => by
    rw [Auto.Recursion.NodeExtractor.lengthIs.c1215.costEq_succ P hP, limbs_of_lt hn]
    cases l with
    | nil => simp only; omega
    | cons x l => have := lengthIs_cost hP n l (by omega); simp only; omega

theorem shapeOkC_cost (hP : Includes P shapeOkC.costDeps) (height width : ℕ) (o : Opening)
    (hh : height < 2 ^ 64) (hw : width < 2 ^ 64) :
    machineCost P shapeOkC.costIdx [encodeValue height, encodeValue width, encodeValue o] ≤
      15 * width + 15 * height + 30 := by
  rw [shapeOkC.costEq P hP]
  have h1 := lengthIs_cost P (by includes) width o.leaf hw
  have h2 := lengthIs_cost P (by includes) height o.path hh
  split <;> omega

/-- **The openings at the positions**, a leaf index of at most `L` limbs. -/
theorem indicesAre_cost (hP : Includes P Auto.Recursion.NodeExtractor.indicesAre.c1218.costDeps) (L : ℕ) :
    ∀ (os : List Opening) (ps : List ℕ), (∀ o ∈ os, limbCount o.leafIndex ≤ L) →
      (∀ p ∈ ps, p < 2 ^ 64) →
      machineCost P Auto.Recursion.NodeExtractor.indicesAre.c1218.costIdx [encodeValue os, encodeValue ps] ≤
        (L + 20) * (ps.length + 1) + 7
  | [], ps, _, _ => by
    rw [Auto.Recursion.NodeExtractor.indicesAre.c1218.costEq_nil P hP]
    cases ps <;> simp only <;> nlinarith
  | o :: os, ps, hL, hps => by
    rw [Auto.Recursion.NodeExtractor.indicesAre.c1218.costEq_cons P hP]
    cases ps with
    | nil => simp only; nlinarith
    | cons p ps =>
      simp only
      have h1 := hL o List.mem_cons_self
      have h2 := indicesAre_cost hP L os ps (fun o' ho ↦ hL o' (List.mem_cons_of_mem _ ho))
        (fun p' hp ↦ hps p' (List.mem_cons_of_mem _ hp))
      rw [limbs_of_lt (hps p List.mem_cons_self)]
      simp only [List.length_cons]
      have : max (limbCount o.leafIndex) 1 ≤ L + 1 := by omega
      split <;> nlinarith

/-- **The openings at the positions, when they are**: a leaf index is a position. -/
theorem indicesAre_cost_true (hP : Includes P Auto.Recursion.NodeExtractor.indicesAre.c1218.costDeps) :
    ∀ (os : List Opening) (ps : List ℕ), indicesAre os ps = true → (∀ p ∈ ps, p < 2 ^ 64) →
      machineCost P Auto.Recursion.NodeExtractor.indicesAre.c1218.costIdx [encodeValue os, encodeValue ps] ≤
        21 * (ps.length + 1) + 7
  | [], ps, _, _ => by
    rw [Auto.Recursion.NodeExtractor.indicesAre.c1218.costEq_nil P hP]
    cases ps <;> simp only <;> omega
  | o :: os, ps, ht, hps => by
    rw [Auto.Recursion.NodeExtractor.indicesAre.c1218.costEq_cons P hP]
    cases ps with
    | nil => simp [indicesAre] at ht
    | cons p ps =>
      simp only [indicesAre, Bool.and_eq_true, beq_iff_eq] at ht ⊢
      obtain ⟨rfl, ht⟩ := ht
      have h2 := indicesAre_cost_true hP os ps ht (fun p' hp ↦ hps p' (List.mem_cons_of_mem _ hp))
      rw [limbs_of_lt (hps o.leafIndex List.mem_cons_self)]
      simp only [↓reduceIte, List.length_cons]
      omega

/-- **A digest's bytes**: its four words, eight bytes each. -/
theorem digestBytes_cost (hP : Includes P Auto.List.flatten.c159.costDeps)
    (hM : Includes P Auto.List.map.c30.costDeps)
    (hL : Includes P TreeProgram.statementBytesC.lam0.costDeps) (d : Digest) :
    machineCost P Auto.List.map.c30.costIdx [.closure TreeProgram.statementBytesC.lam0.costIdx [],
        encodeValue d.toList] +
      machineCost P Auto.List.flatten.c159.costIdx [encodeValue (d.toList.map wordBytes)] ≤ 1802 := by
  have h1 := map_cost P hM _ (.closure TreeProgram.statementBytesC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (TreeProgram.statementBytesC.lam0.costSpec P hL a)) 337 d.toList
    (fun w _ ↦ by
      rw [appCost_fn, List.nil_append, TreeProgram.statementBytesC.lam0.costEq P hL, List.length_nil]
      have := wordBytes_cost P (by includes) w
      omega)
  have h2 := flatten_map_cost P hP 8 wordBytes d.toList (fun w _ ↦ (Bounds.wordBytes_length w).le)
  simp only [Vector.length_toList] at h1 h2
  omega

/-- **A Merkle path climbed**, a hash of `64` bytes at most `Hc`: `Hc + 4200` a sibling. -/
theorem climbS_cost (hP : Includes P Auto.Recursion.NodeExtractor.climbS.c1221.costDeps)
    (H : Bytes → Option Digest) (hVal : MachineValue)
    (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length = 64 → appCost P hVal [encodeValue x] ≤ Hc) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest), q < 2 ^ 64 →
      machineCost P Auto.Recursion.NodeExtractor.climbS.c1221.costIdx
        [hVal, encodeValue node, encodeValue q, encodeValue path] ≤ path.length * (Hc + 4200) + 5
  | node, q, [], _ => by
    rw [Auto.Recursion.NodeExtractor.climbS.c1221.costEq_nil P hP H hVal hH]; omega
  | node, q, sib :: path, hq => by
    rw [Auto.Recursion.NodeExtractor.climbS.c1221.costEq_cons P hP H hVal hH, limbs_of_lt hq,
      limbs_of_lt (by omega : q % 2 < 2 ^ 64)]
    have d1 := digestBytes_cost P (by includes) (by includes) (by includes) node
    have d2 := digestBytes_cost P (by includes) (by includes) (by includes) sib
    have a1 := append_cost P (by includes) (digestBytes node) (digestBytes sib)
    have a2 := append_cost P (by includes) (digestBytes sib) (digestBytes node)
    have e1 := hHc (digestBytes node ++ digestBytes sib) (by simp [ErasureTree.length_digestBytes'])
    have e2 := hHc (digestBytes sib ++ digestBytes node) (by simp [ErasureTree.length_digestBytes'])
    rw [ErasureTree.length_digestBytes'] at a1 a2
    have e : (path.length + 1) * (Hc + 4200) = path.length * (Hc + 4200) + (Hc + 4200) := by ring
    have hrec : ∀ parent : Digest,
        machineCost P Auto.Recursion.NodeExtractor.climbS.c1221.costIdx
          [hVal, encodeValue parent, encodeValue (q / 2), encodeValue path] ≤
          path.length * (Hc + 4200) + 5 :=
      fun parent ↦ climbS_cost hP H hVal hH Hc hHc parent (q / 2) path (by omega)
    simp only [Vector.size_toArray, List.length_cons]
    by_cases hq2 : q % 2 = 0
    · simp only [hq2, ↓reduceIte]
      rcases hx : H (digestBytes node ++ digestBytes sib) with _ | parent
      · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
          (fun p ↦ RunsApp.of_spec
            (Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costSpec P (by includes) path H hVal hH q p))]
        omega
      · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
          (fun p ↦ RunsApp.of_spec
            (Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costSpec P (by includes) path H hVal hH q p)),
          appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
        erw [Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costEq P (by includes) path H hVal hH]
        rw [limbs_of_lt hq]
        have := hrec parent
        simp only [List.length_cons, List.length_nil]
        omega
    · simp only [hq2, ↓reduceIte]
      rcases hx : H (digestBytes sib ++ digestBytes node) with _ | parent
      · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
          (fun p ↦ RunsApp.of_spec
            (Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costSpec P (by includes) path H hVal hH q p))]
        omega
      · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
          (fun p ↦ RunsApp.of_spec
            (Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costSpec P (by includes) path H hVal hH q p)),
          appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
        erw [Auto.Recursion.NodeExtractor.climbS.c1221.lam0.costEq P (by includes) path H hVal hH]
        rw [limbs_of_lt hq]
        have := hrec parent
        simp only [List.length_cons, List.length_nil]
        omega

/-- **One opening**, a path of `h` siblings and a leaf of `w` words. -/
def openOnePrice (h w Hc : ℕ) : ℕ := (h + 1) * (Hc + 4200) + 500 * w + 15 * h + 400

theorem openOneSC_cost (hP : Includes P openOneSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (root : Digest) (height width q : ℕ) (o : Opening) (hh : height < 2 ^ 64) (hw : width ≤ 64)
    (hq : q < 2 ^ 64) :
    machineCost P openOneSC.costIdx
        [hVal, encodeValue root, encodeValue height, encodeValue width, encodeValue q, encodeValue o] ≤
      openOnePrice height width Hc := by
  rw [openOneSC.costEq P hP H hVal hH]
  have h1 := shapeOkC_cost P (by includes) height width o hh (by omega)
  split
  · rename_i hs
    have hs' := hs
    simp only [shapeOk, lengthIs_eq, Bool.and_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨hl, hp⟩ := hs'
    have h2 := map_cost P (by includes) _ (.closure openOneSC.lam1.costIdx [])
      (fun a ↦ RunsApp.of_spec (openOneSC.lam1.costSpec P (by includes) a)) 337 o.leaf
      (fun a _ ↦ by
        rw [appCost_fn, List.nil_append, openOneSC.lam1.costEq P (by includes), List.length_nil]
        have := wordBytes_cost P (by includes) a.lane
        omega)
    have h3 := flatten_map_cost P (by includes) 8 K.toBytes o.leaf
      (fun a _ ↦ (TreeProgram.wordBytes_toBytes_length a).le)
    have hlen : (o.leaf.flatMap K.toBytes).length ≤ 512 := by
      rw [List.length_flatMap]
      simp only [TreeProgram.wordBytes_toBytes_length, List.map_const', List.sum_replicate, smul_eq_mul]
      omega
    have h4 := hHc _ hlen
    have hb : machineCost P Auto.Option.bind.c154.costIdx
        [encodeValue (H (o.leaf.flatMap K.toBytes)),
          .closure openOneSC.lam0.costIdx [hVal, encodeValue root, encodeValue q, encodeValue o]] ≤
        height * (Hc + 4200) + 200 := by
      cases H (o.leaf.flatMap K.toBytes) with
      | none =>
        rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
          (fun ld ↦ RunsApp.of_spec (openOneSC.lam0.costSpec P (by includes) H hVal hH root q o ld))]
        omega
      | some ld =>
        rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
          (fun ld ↦ RunsApp.of_spec (openOneSC.lam0.costSpec P (by includes) H hVal hH root q o ld)),
          appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append, openOneSC.lam0.costEq P (by includes) H hVal hH]
        have c1 := climbS_cost P (by includes) H hVal hH Hc (fun x hx ↦ hHc x (by omega)) ld q o.path hq
        have c2 := optionMap_cost P (by includes) _ (.closure openOneSC.lam0.lam0.costIdx [encodeValue root])
          (fun t ↦ RunsApp.of_spec (openOneSC.lam0.lam0.costSpec P (by includes) root t)) 130
          (climbS H ld q o.path) (fun t _ ↦ by
            rw [appCost_fn, List.cons_append, List.nil_append,
              openOneSC.lam0.lam0.costEq P (by includes)]
            have := listBeqU64_cost P (by includes) t.toList root.toList
            simp only [Vector.size_toArray, Vector.length_toList, List.length_cons, List.length_nil] at this ⊢
            omega)
        rw [hp] at c1
        simp only [List.length_cons, List.length_nil]
        omega
    unfold openOnePrice
    have e : (height + 1) * (Hc + 4200) = height * (Hc + 4200) + (Hc + 4200) := by ring
    omega
  · unfold openOnePrice
    have := Nat.zero_le ((height + 1) * (Hc + 4200))
    omega

/-- **Every position opened**, one opening each. -/
theorem openAllS_cost (hP : Includes P Auto.Recursion.NodeExtractor.openAllS.c1231.costDeps)
    (H : Bytes → Option Digest) (hVal : MachineValue)
    (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (root : Digest) (height width : ℕ) (hh : height < 2 ^ 64) (hw : width ≤ 64) :
    ∀ (ps : List ℕ) (os : List Opening), (∀ p ∈ ps, p < 2 ^ 64) →
      machineCost P Auto.Recursion.NodeExtractor.openAllS.c1231.costIdx
        [hVal, encodeValue root, encodeValue height, encodeValue width, encodeValue ps, encodeValue os] ≤
        ps.length * (openOnePrice height width Hc + 100) + 5
  | [], os, _ => by
    rw [Auto.Recursion.NodeExtractor.openAllS.c1231.costEq_nil P hP H hVal hH]; omega
  | q :: ps, os, hps => by
    rw [Auto.Recursion.NodeExtractor.openAllS.c1231.costEq_cons P hP H hVal hH]
    cases os with
    | nil =>
      simp only [List.length_cons]
      have := Nat.le_mul_of_pos_left (openOnePrice height width Hc + 100) (by omega : 0 < ps.length + 1)
      omega
    | cons o os =>
      simp only [List.length_cons]
      have h1 := openOneSC_cost P (by includes) H hVal hH Hc hHc root height width q o hh hw
        (hps q List.mem_cons_self)
      have hrec := openAllS_cost hP H hVal hH Hc hHc root height width hh hw ps os
        (fun p hp ↦ hps p (List.mem_cons_of_mem _ hp))
      have e : (ps.length + 1) * (openOnePrice height width Hc + 100) =
          ps.length * (openOnePrice height width Hc + 100) + (openOnePrice height width Hc + 100) := by ring
      rcases hx : openOneS H root height width q o with _ | ok
      · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
          (fun b ↦ RunsApp.of_spec (Auto.Recursion.NodeExtractor.openAllS.c1231.lam0.costSpec P (by includes)
            o os ps H hVal hH root height width b))]
        omega
      · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
          (fun b ↦ RunsApp.of_spec (Auto.Recursion.NodeExtractor.openAllS.c1231.lam0.costSpec P (by includes)
            o os ps H hVal hH root height width b)), appCost_fn]
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        erw [Auto.Recursion.NodeExtractor.openAllS.c1231.lam0.costEq P (by includes) o os ps H hVal hH]
        have hm := optionMap_cost P (by includes) _
          (.closure openAllSC.lam0.lam0.costIdx [encodeValue o])
          (fun t ↦ RunsApp.of_spec (openAllSC.lam0.lam0.costSpec P (by includes) o t)) 10
          (openAllS H root height width ps os) (fun t _ ↦ by
            rw [appCost_fn, List.cons_append, List.nil_append, openAllSC.lam0.lam0.costEq P (by includes)]
            simp)
        split <;> omega

/-- **One phase of openings** at `n` positions, leaf indices of at most `L` limbs. -/
def openPhasePrice (L h w Hc n : ℕ) : ℕ :=
  (L + 20) * (n + 1) + n * (openOnePrice h w Hc + 15 * (w + h) + 160) + 40

theorem length_of_indicesAre : ∀ (os : List Opening) (ps : List ℕ), indicesAre os ps = true →
    os.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [indicesAre] at h
  | _ :: _, [], h => by simp [indicesAre] at h
  | o :: os, p :: ps, h => by
    simp only [indicesAre, Bool.and_eq_true] at h
    simp [length_of_indicesAre os ps h.2]

theorem openPhaseSC_cost (hP : Includes P openPhaseSC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (root : Digest) (height width : ℕ) (positions : List ℕ) (phase : List Opening) (L : ℕ)
    (hh : height < 2 ^ 64) (hw : width ≤ 64) (hps : ∀ p ∈ positions, p < 2 ^ 64)
    (hL : ∀ o ∈ phase, limbCount o.leafIndex ≤ L) :
    machineCost P openPhaseSC.costIdx [hVal, encodeValue root, encodeValue height, encodeValue width,
        encodeValue positions, encodeValue phase] ≤
      openPhasePrice L height width Hc positions.length := by
  rw [openPhaseSC.costEq P hP H hVal hH]
  have h1 := indicesAre_cost P (by includes) L phase positions hL hps
  have h3 := openAllS_cost P (by includes) H hVal hH Hc hHc root height width hh hw positions phase hps
  have e : positions.length * (openOnePrice height width Hc + 15 * (width + height) + 160) =
      positions.length * (openOnePrice height width Hc + 100) +
        positions.length * (15 * width + 15 * height + 60) := by ring
  unfold openPhasePrice
  split
  · rename_i hi
    have hlen := length_of_indicesAre phase positions hi
    have h2 := all_cost P (by includes) _ (.closure openPhaseSC.lam0.costIdx [encodeValue height,
      encodeValue width]) (fun o ↦ RunsApp.of_spec (openPhaseSC.lam0.costSpec P (by includes) height width o))
      (15 * width + 15 * height + 36) phase (fun o _ ↦ by
        rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
          openPhaseSC.lam0.costEq P (by includes)]
        have := shapeOkC_cost P (by includes) height width o hh (by omega)
        simp only [List.length_cons, List.length_nil]
        omega)
    rw [hlen] at h2
    have e2 : positions.length * (openOnePrice height width Hc + 15 * (width + height) + 160) =
        positions.length * (openOnePrice height width Hc + 100) +
          (15 * width + 15 * height + 36 + 11) * positions.length + 13 * positions.length := by ring
    split <;> omega
  · split
    · rename_i hi hb
      simp only [Bool.and_eq_true] at hb
      exact absurd hb.1 hi
    · omega

/-- **The opening of a commitment**, the state holding `r` roots. -/
def queryPrice (r L h w Hc n : ℕ) : ℕ := 15 * r + openPhasePrice L h w Hc n + 80

/-- **The roots have their shapes bounded**: heights at most `Hm`, widths at most `64`. -/
def RootsOk (Hm : ℕ) (s : VerifierProgramState) : Prop :=
  ∀ r ∈ s.roots, r.2.1 ≤ Hm ∧ r.2.2 ≤ 64

/-- **The leaf indices of the openings left have at most `L` limbs.** -/
def OpeningsOk (L : ℕ) (s : VerifierProgramState) : Prop :=
  ∀ ph ∈ s.openings, ∀ o ∈ ph, limbCount o.leafIndex ≤ L

theorem openPhasePrice_mono {L h h' w w' Hc n : ℕ} (hh : h ≤ h') (hw : w ≤ w') :
    openPhasePrice L h w Hc n ≤ openPhasePrice L h' w' Hc n := by
  unfold openPhasePrice openOnePrice
  have a := Nat.mul_le_mul_right (Hc + 4200) (Nat.add_le_add_right hh 1)
  have b : openOnePrice h w Hc + 15 * (w + h) + 160 ≤ openOnePrice h' w' Hc + 15 * (w' + h') + 160 := by
    unfold openOnePrice; omega
  unfold openOnePrice at b
  have := Nat.mul_le_mul_left n b
  omega

theorem querySC_cost (hP : Includes P querySC.costDeps) (H : Bytes → Option Digest)
    (hVal : MachineValue) (hH : ∀ x, RunsApp P hVal [encodeValue x] (encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → appCost P hVal [encodeValue x] ≤ Hc)
    (i : ℕ) (positions : List ℕ) (s : VerifierProgramState) (Hm L : ℕ) (hHm : Hm < 2 ^ 64)
    (hi : i < 2 ^ 64) (hps : ∀ p ∈ positions, p < 2 ^ 64) (hr : RootsOk Hm s) (hL : OpeningsOk L s) :
    machineCost P querySC.costIdx [hVal, encodeValue i, encodeValue positions, encodeValue s] ≤
      queryPrice s.roots.length L Hm 64 Hc positions.length := by
  rw [querySC.costEq P hP H hVal hH]
  have h1 := getInternal_cost P (by includes) s.roots i hi
  unfold queryPrice
  rcases hx : s.roots[i]? with _ | ⟨root, height, width⟩
  · simp only
    have := Nat.zero_le (openPhasePrice L Hm 64 Hc positions.length)
    omega
  · simp only
    have hm := List.mem_of_getElem? hx
    obtain ⟨hh, hw⟩ := hr _ hm
    simp only at hh hw
    rcases ho : s.openings with _ | ⟨phase, rest⟩
    · simp only
      have := Nat.zero_le (openPhasePrice L Hm 64 Hc positions.length)
      omega
    · simp only
      have h2 := openPhaseSC_cost P (by includes) H hVal hH Hc hHc root height width positions phase L
        (by omega) hw hps (hL phase (by rw [ho]; exact List.mem_cons_self))
      have h3 := openPhasePrice_mono (L := L) (Hc := Hc) (n := positions.length) hh hw
      have h4 := optionMap_cost P (by includes) _ (.closure querySC.lam0.costIdx [encodeValue rest,
        encodeValue s]) (fun rows ↦ RunsApp.of_spec (querySC.lam0.costSpec P (by includes) rest s rows)) 20
        (openPhaseS H root height width positions phase) (fun rows _ ↦ by
          rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
            querySC.lam0.costEq P (by includes)]
          simp)
      omega

end

end Recursion.NodeExtractor

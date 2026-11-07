/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Deferred
public import ArkLib.Interaction.Oracle.Security.CorrelationIntractable

/-! Explicit-message Fiat–Shamir accumulation. Each child contributes its freshly emitted
claim first and its carried claim second. The duplex binds the count and each child record
at whole rates before drawing lambda, then absorbs two coefficients per quadratic round. -/

set_option Elab.async false
set_option autoImplicit false
set_option smartUnfolding true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion.Batch

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open Interaction.Oracle.TypeTree
open scoped ENNReal


/-- One child's statement and the fresh claim produced by its deferred verification. -/
structure Input (setup : Setup) where
  /-- The child's entire statement, including its carried claim. -/
  statement : Statement setup
  /-- The separately emitted evaluation claim. -/
  fresh : Claim setup

/-- The `2n` evaluation claims in their transcript order. -/
def claims {setup : Setup} (inputs : List (Input setup)) : List (Claim setup) :=
  inputs.flatMap fun child => [child.fresh, child.statement.carried]

/-- No false evaluation claim occurs among the inputs. -/
def AllTrue {setup : Setup} (inputs : List (Input setup)) : Prop :=
  ∀ claim ∈ claims inputs, claim.True

/-- Four-scalar-rate zero padding; sent zeros retain the ordinary scalar domain tag. -/
def padRate (words : List E) : List E :=
  words ++ List.replicate ((4 - words.length % 4) % 4) 0

/-- Count and child records in the in-circuit batching transcript, including both statement words. -/
def seedWords {setup : Setup} (inputs : List (Input setup)) : List E :=
  padRate [ofK (gpow inputs.length)] ++ inputs.flatMap fun child =>
    padRate (Commit.digestScalars child.statement.digest ++ child.fresh.words ++
      child.statement.carried.words)

/-- The pinned aggregation domain label, hashed once as an IV with zero public-input lanes. -/
def initialState {setup : Setup} (inputs : List (Input setup)) : Transcript.State :=
  Transcript.absorbAll (Transcript.seedDigests
    (Commit.hash "leanvm/recursion-aggregation/v1".toUTF8) (Vector.replicate 32 0))
    ((seedWords inputs).map Transcript.Item.scalar)

/-- A compressed quadratic sumcheck polynomial `(g1, g∞)`, with `g0` fixed by the running sum. -/
abbrev Message := E × E

/-- Evaluation of the characteristic-two compressed quadratic used by the guest. -/
def evaluate (current : E) (message : Message) (challenge : E) : E :=
  let g0 := current + message.1
  (message.2 * challenge + (g0 + message.1 + message.2)) * challenge + g0

/-- Explicit round messages, scalar challenges, and the final hinted bytecode value. -/
def rounds : ℕ → Interaction.Oracle.Protocol
  | 0 => .public .sender E fun _ => .done
  | n + 1 => .public .sender Message fun _ => .public .receiver E fun _ => rounds n

/-- A random linear combination followed by all bytecode-variable sumcheck rounds. -/
def protocol (setup : Setup) : Interaction.Oracle.Protocol :=
  .public .receiver E fun _ => rounds setup.variables

/-- Every message is public data; no Merkle or hidden-message extraction occurs in batching. -/
def roundsCoin : (n : ℕ) → PublicCoin (rounds n)
  | 0 => .sender fun _ => .done
  | n + 1 => .sender fun _ => .challenge (roundsCoin n)

/-- The batching coefficient and every subsequent sumcheck challenge are field-valued moves. -/
def coin (setup : Setup) (_inputs : List (Input setup)) : PublicCoin (protocol setup) :=
  .challenge (roundsCoin setup.variables)

/-- Sum of the claimed values with successive powers of lambda. -/
def target {setup : Setup} (inputs : List (Input setup)) (lambda : E) : E :=
  ((claims inputs).zipIdx.map fun (claim, index) => lambda ^ index * claim.value).sum

/-- Evaluation of the corresponding sum of multilinear equality weights. -/
def weight {setup : Setup} (inputs : List (Input setup)) (lambda : E) (point : List E) : E :=
  ((claims inputs).zipIdx.map fun (claim, index) => lambda ^ index *
    ∏ k : Fin setup.variables, eqFactor (claim.point k) (point.getD k.val 0)).sum

/-- An unweighted sum over low-first Boolean coordinate lists. -/
def cubeSum (n : ℕ) (f : List E → E) : E :=
  ∑ i : Fin (2 ^ n), f (List.ofFn fun k : Fin n => bit i.val k.val)

/-- Honest residual Boolean sum after a fixed prefix of folding coordinates. -/
def residual {setup : Setup} (inputs : List (Input setup)) (lambda : E) (point : List E) : E :=
  cubeSum (setup.variables - point.length) fun tail =>
    let full := point ++ tail
    setup.bytecodeMle (fun k => full.getD k.val 0) * weight inputs lambda full

/-- Parse the actual round path, retaining its complete output point, running sum and hinted value. -/
def result : (n : ℕ) → List E → E → (rounds n).tree.ExecutionPath → List E × E × E
  | 0, point, current, path => (point, current, path.1)
  | n + 1, point, current, path =>
      let message : Message := path.1
      let challenge : E := path.2.1
      result n (point ++ [challenge]) (evaluate current message challenge) path.2.2

/-- The final evaluation claim, read from the extracted explicit messages and challenges. -/
def outputClaim {setup : Setup} (inputs : List (Input setup))
    (path : (protocol setup).tree.ExecutionPath) : Claim setup :=
  let parsed := result setup.variables [] (target inputs path.1) path.2
  ⟨fun k => parsed.1.getD k.val 0, parsed.2.2⟩

/-- The sumcheck terminal identity checked inside the guest, with no bytecode evaluation. -/
def accepts {setup : Setup} (inputs : List (Input setup))
    (path : (protocol setup).tree.ExecutionPath) : Prop :=
  let parsed := result setup.variables [] (target inputs path.1) path.2
  parsed.2.1 = parsed.2.2 * weight inputs path.1 parsed.1

/-- A false input is dangerous only when the accepted sumcheck's output claim is true. -/
def successfulOutput {setup : Setup} (inputs : List (Input setup))
    (path : (protocol setup).tree.ExecutionPath) : Prop :=
  accepts inputs path ∧ (outputClaim inputs path).True

/-- Residual truth at every sumcheck prefix; before a challenge it asserts polynomial identity. -/
def roundLabels {setup : Setup} (inputs : List (Input setup)) (lambda : E) :
    (n : ℕ) → List E → E → Retained.Labels PUnit (rounds n).tree
  | 0, point, current =>
      ⟨fun _ => current = residual inputs lambda point,
        fun _ _ => current = residual inputs lambda point⟩
  | n + 1, point, current =>
      ⟨fun _ => current = residual inputs lambda point, fun message =>
        ⟨fun _ => ∀ r, evaluate current message r = residual inputs lambda (point ++ [r]),
          fun r => roundLabels inputs lambda n (point ++ [r]) (evaluate current message r)⟩⟩

/-- The root asserts truth of every input; lambda may cancel discrepancies only at its own CI event. -/
def labels {setup : Setup} (inputs : List (Input setup)) :
    Retained.Labels PUnit (protocol setup).tree :=
  ⟨fun _ => AllTrue inputs,
    fun lambda => roundLabels inputs lambda setup.variables [] (target inputs lambda)⟩

/-- Prefix predicate obtained from the explicit residual labels, independently of any hash table. -/
def state {setup : Setup} (inputs : List (Input setup))
    (pfx : ExecutionPrefix (protocol setup).tree) : Prop :=
  ∃ witness, ((Retained.extractor PUnit.unit (labels inputs)).knowledgeState pfx).holds witness

/-- Low-first Boolean coordinate lists split at a contiguous cube boundary. -/
theorem cubeList_split (n m : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    (List.ofFn fun k : Fin (n + m) => bit (Algebra.cubeIndex i j).val k.val) =
      (List.ofFn fun k : Fin n => bit i.val k.val) ++
        List.ofFn fun k : Fin m => bit j.val k.val := by
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext k
    simp only [Fin.val_castLE, bit, Algebra.testBit_cubeIndex, k.isLt, ↓reduceIte]
  · apply congrArg List.ofFn
    funext k
    simp only [Fin.val_natAdd, bit, Algebra.testBit_cubeIndex,
      Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]

/-- Sum a Boolean cube by its first coordinate. -/
theorem sum_cube_cons (n : ℕ) (f : List E → E) :
    cubeSum (n + 1) f = cubeSum n (fun tail => f (0 :: tail)) +
      cubeSum n (fun tail => f (1 :: tail)) := by
  unfold cubeSum
  rw [show n + 1 = 1 + n by omega, Algebra.sum_cube_split (k := 1) (m := n)]
  simp_rw [cubeList_split]
  trans (∑ j : Fin (2 ^ n), (f (0 :: List.ofFn (fun k : Fin n => bit j.val k.val)) +
    f (1 :: List.ofFn (fun k : Fin n => bit j.val k.val))))
  · apply Finset.sum_congr rfl
    intro j _
    exact Fin.sum_univ_two (fun i : Fin 2 => f
      ((List.ofFn (fun k : Fin 1 => bit i.val k.val)) ++
        List.ofFn (fun k : Fin n => bit j.val k.val)))
  · exact Finset.sum_add_distrib

/-- A residual Boolean sum splits into its two next-coordinate residuals. -/
theorem residual_step {setup : Setup} (inputs : List (Input setup)) (lambda : E) (point : List E)
    (beforeEnd : point.length < setup.variables) :
    residual inputs lambda point = residual inputs lambda (point ++ [0]) +
      residual inputs lambda (point ++ [1]) := by
  have remain : setup.variables - point.length = (setup.variables - (point.length + 1)) + 1 := by omega
  unfold residual
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rw [remain, sum_cube_cons]
  simp only [List.append_assoc, List.cons_append, List.nil_append]


/-- The compressed quadratic's two Boolean evaluations sum to its current claim. -/
theorem evaluate_sum (current : E) (message : Message) :
    evaluate current message 0 + evaluate current message 1 = current := by
  simp only [evaluate, mul_zero, zero_add, mul_one]
  linear_combination CharTwo.add_self_eq_zero current +
    2 * CharTwo.add_self_eq_zero message.1 + CharTwo.add_self_eq_zero message.2

/-- Existential retained knowledge is exactly the authored predicate at the root. -/
theorem retained_root {tree : Interaction.Oracle.TypeTree} (labels : Retained.Labels PUnit tree) :
    (∃ witness, ((Retained.extractor PUnit.unit labels).knowledgeState (.root tree)).holds witness) ↔
      Retained.input labels PUnit.unit := by
  change (∃ witness : PUnit, witness = PUnit.unit ∧ Retained.input labels witness) ↔ _
  constructor
  · rintro ⟨witness, rfl, truth⟩
    exact truth
  · exact fun truth => ⟨PUnit.unit, rfl, truth⟩

/-- The recursive sumcheck state at an arbitrary prefix of its remaining rounds. -/
def roundState {setup : Setup} (inputs : List (Input setup)) (lambda : E) (n : ℕ)
    (point : List E) (current : E) (pfx : ExecutionPrefix (rounds n).tree) : Prop :=
  ∃ witness, ((Retained.extractor PUnit.unit
    (roundLabels inputs lambda n point current)).knowledgeState pfx).holds witness

/-- No public quadratic message can repair a false running residual. -/
theorem rounds_preserves {setup : Setup} (inputs : List (Input setup)) (lambda : E)
    (n : ℕ) (point : List E) (current : E) (length : point.length + n = setup.variables) :
    ProverPreserves (rounds n).tree (rounds n).roles (roundState inputs lambda n point current) := by
  induction n generalizing point current with
  | zero =>
      refine ⟨?_, fun _ => trivial⟩
      intro _ value known
      exact known
  | succ n ih =>
      refine ⟨?_, fun message => ⟨?_, fun r => ?_⟩⟩
      · intro _ message known
        have all : ∀ r, evaluate current message r = residual inputs lambda (point ++ [r]) :=
          (retained_root (show Retained.Labels PUnit (.public E fun _ => (rounds n).tree) from
            ⟨fun _ => ∀ r, evaluate current message r = residual inputs lambda (point ++ [r]),
              fun r => roundLabels inputs lambda n (point ++ [r]) (evaluate current message r)⟩)).mp known
        apply (retained_root _).mpr
        change current = residual inputs lambda point
        rw [residual_step inputs lambda point (by omega), ← all 0, ← all 1, evaluate_sum]
      · intro impossible
        cases impossible
      · exact ih (point ++ [r]) (evaluate current message r) (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)

/-- The parsed round point has exactly the number of coordinates already drawn plus the rounds. -/
theorem result_length (n : ℕ) (point : List E) (current : E)
    (path : (rounds n).tree.ExecutionPath) : (result n point current path).1.length = point.length + n := by
  induction n generalizing point current with
  | zero => rfl
  | succ n ih =>
      rw [result, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- The terminal retained predicate is the final residual equality. -/
theorem rounds_terminal {setup : Setup} (inputs : List (Input setup)) (lambda : E)
    (n : ℕ) (point : List E) (current : E) (path : (rounds n).tree.ExecutionPath) :
    roundState inputs lambda n point current (.ofExecutionPath path) ↔
      (result n point current path).2.1 = residual inputs lambda (result n point current path).1 := by
  induction n generalizing point current with
  | zero =>
      change (∃ w : PUnit, w = PUnit.unit ∧ current = residual inputs lambda point) ↔ _
      exact ⟨fun h => h.choose_spec.2, fun h => ⟨PUnit.unit, rfl, h⟩⟩
  | succ n ih =>
      let message : Message := path.1
      let r : E := path.2.1
      exact ih (point ++ [r]) (evaluate current message r) path.2.2

/-- At the last coordinate no Boolean sum remains. -/
theorem residual_last {setup : Setup} (inputs : List (Input setup)) (lambda : E) (point : List E)
    (length : point.length = setup.variables) :
    residual inputs lambda point = setup.bytecodeMle (fun k => point.getD k.val 0) * weight inputs lambda point := by
  unfold residual
  rw [length, Nat.sub_self]
  simp only [cubeSum, Nat.reducePow, Fin.sum_univ_one, List.ofFn_zero, List.append_nil]

/-- Root falsity, prover preservation and terminal truth for the batching sumcheck. -/
theorem state_laws (setup : Setup) (inputs : List (Input setup)) :
    (¬ AllTrue inputs → ¬ state inputs (.root _)) ∧
    ProverPreserves (protocol setup).tree (protocol setup).roles (state inputs) ∧
    (∀ path, successfulOutput inputs path → state inputs (.ofExecutionPath path)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro falseInput known
    exact falseInput ((retained_root _).mp known)
  · refine ⟨?_, fun lambda => rounds_preserves inputs lambda setup.variables [] (target inputs lambda) (Nat.zero_add _)⟩
    intro impossible
    cases impossible
  · intro path successful
    apply (rounds_terminal inputs path.1 setup.variables [] (target inputs path.1) path.2).mpr
    have length : (result setup.variables [] (target inputs path.1) path.2).1.length = setup.variables :=
      (result_length _ _ _ _).trans (Nat.zero_add _)
    rw [residual_last inputs path.1 _ length]
    exact successful.1.trans (congrArg (fun x : E => x * weight inputs path.1
      (result setup.variables [] (target inputs path.1) path.2).1) successful.2.symm)


/-- Ordinary soundness certificate with a concrete, hash-independent prefix predicate. -/
noncomputable def certificate (setup : Setup) (inputs : List (Input setup)) :
    OrdinaryState (protocol setup) (AllTrue inputs) (successfulOutput inputs) where
  state := state inputs
  initial := (state_laws setup inputs).1
  prover := (state_laws setup inputs).2.1
  terminal := (state_laws setup inputs).2.2

/-- Public-message observation; earlier verifier moves contribute their actual squeeze events. -/
def roundsObserver : (n : ℕ) → Compiled.WireObserver (roundsCoin n)
  | 0 => ⟨fun value => [Transcript.Event.absorb (.scalar value)], fun _ => PUnit.unit⟩
  | n + 1 => ⟨fun message =>
      [.absorb (.scalar message.1), .absorb (.scalar message.2)],
      fun _ => ⟨Compiled.scalarDraw, roundsObserver n⟩⟩

/-- The sumcheck's observer starts with the batching coefficient squeeze. -/
def observer (setup : Setup) (inputs : List (Input setup)) : Compiled.WireObserver (coin setup inputs) :=
  ⟨Compiled.scalarDraw, roundsObserver setup.variables⟩

/-- In-circuit duplex replay at each challenge-erased key, seeded by all batching inputs. -/
def challengeTable (setup : Setup) : StateRestoration.Table (List (Input setup)) PUnit (coin setup) :=
  fun key => Compiled.WireObserver.decode _ (observer setup key.1) key.2
    (Transcript.replay (initialState key.1)
      (Compiled.WireObserver.encode (observer setup) key).2)

/-- Count verifier edges in a structural spine, ignoring prover messages and oracle payloads. -/
def spineRank : {tree residual : Interaction.Oracle.TypeTree} → tree.RoleDecoration →
    PFunctor.FreeM.Cursor.Spine tree residual → ℕ
  | _, _, _, .root _ => 0
  | .public _ _, _, roles, .down move tail =>
      (match roles.1 with | .sender => 0 | .receiver => 1) + spineRank (roles.2 move) tail
  | .oracle _ _, _, roles, .down _ tail => spineRank (roles.2 PUnit.unit) tail

/-- Normalized rank: lambda has rank zero, then the bytecode-variable rounds in order. -/
def rank (setup : Setup) (_inputs : List (Input setup))
    (pfx : ExecutionPrefix (protocol setup).tree) : ℕ :=
  spineRank (protocol setup).roles pfx.cursor.spine

/-- A remaining block of rounds has one verifier edge per coordinate. -/
theorem rounds_schedule (n offset cap : ℕ) (room : offset + n ≤ cap) :
    ChallengeSchedule (rounds n).tree (rounds n).roles
      (fun pfx => offset + spineRank (rounds n).roles pfx.cursor.spine) cap := by
  induction n generalizing offset with
  | zero => exact ⟨fun _ => rfl, fun _ => room⟩
  | succ n ih =>
      refine ⟨fun _ => rfl, fun _ => ⟨⟨?_, fun _ => ?_⟩, fun _ => ?_⟩⟩
      · change offset + 0 < cap
        omega
      · change offset + (0 + (1 + 0)) = offset + 0 + 1
        omega
      · change ChallengeSchedule (rounds n).tree (rounds n).roles
          (fun pfx => offset + (0 + (1 + spineRank (rounds n).roles pfx.cursor.spine))) cap
        simpa only [Nat.zero_add, Nat.add_assoc] using ih (offset + 1) (by omega)

/-- Exactly one batching draw and one sumcheck draw per bytecode variable. -/
theorem challenge_schedule (setup : Setup) :
    (∀ inputs, ChallengeSchedule (protocol setup).tree (protocol setup).roles
      (rank setup inputs) (setup.variables + 1)) ∧
    (∀ inputs, rank setup inputs (.root _) = 0) := by
  refine ⟨fun _ => ⟨⟨by change 0 < setup.variables + 1; omega, fun _ => rfl⟩, fun _ => ?_⟩,
    fun _ => rfl⟩
  change ChallengeSchedule (rounds setup.variables).tree (rounds setup.variables).roles
    (fun pfx => 1 + spineRank (rounds setup.variables).roles pfx.cursor.spine) (setup.variables + 1)
  exact rounds_schedule setup.variables 1 (setup.variables + 1) (by omega)


/-- Rank-local false-to-true escape, with a fixed residual predicate and explicit table argument. -/
def Bad (setup : Setup)
    (h : StateRestoration.Table (List (Input setup)) PUnit (coin setup)) (r : ℕ) :=
  CorrelationIntractable.Bad h (fun inputs => state inputs) (rank setup) r

/-- The batching bad relation reads the hash table only at strict ancestor keys. -/
theorem Bad_congr (setup : Setup)
    (h other : StateRestoration.Table (List (Input setup)) PUnit (coin setup))
    (r : ℕ) (key : StateRestoration.Key (List (Input setup)) PUnit (coin setup))
    (value : key.Challenge)
    (agree : ∀ ancestor ∈ CorrelationIntractable.strictAncestors (coin setup key.1) key.2,
      h ⟨key.1, ancestor⟩ = other ⟨key.1, ancestor⟩) :
    Bad setup h r key value ↔ Bad setup other r key value := by
  exact CorrelationIntractable.Bad_congr h other _ _ r key value agree

/-- Strict ancestor dependence on complete batching keys, with the input statement retained. -/
def Ancestor (setup : Setup)
    (ancestor key : StateRestoration.Key (List (Input setup)) PUnit (coin setup)) : Prop :=
  ancestor ∈ (CorrelationIntractable.strictAncestors (coin setup key.1) key.2).map (Sigma.mk key.1)

/-- Ancestor dependence is well founded by the number of earlier challenges, before hashing. -/
theorem ancestor_wellFounded (setup : Setup) : WellFounded (Ancestor setup) := by
  apply (measure (fun key : StateRestoration.Key (List (Input setup)) PUnit (coin setup) =>
    (CorrelationIntractable.strictAncestors (coin setup key.1) key.2).length)).wf.mono
  intro ancestor key member
  change ancestor ∈ (CorrelationIntractable.strictAncestors (coin setup key.1) key.2).map
    (Sigma.mk key.1) at member
  obtain ⟨pre, preMember, equal⟩ := List.mem_map.mp member
  cases equal
  exact CorrelationIntractable.strictAncestors_length_lt (coin setup key.1) key.2 pre preMember

/-- An extracted batching transcript includes its input statement and all explicit protocol moves. -/
abbrev Transcript (setup : Setup) :=
  CorrelationIntractable.FSProof (List (Input setup)) (fun _ => protocol setup)

/-- Exact adversary-dependent CI cost, at the rank-selected reductions of the batching producer. -/
noncomputable def ciError (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Transcript setup) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (setup.variables + 1),
    CorrelationIntractable.ciWinProb (challengeTable setup) (Bad setup (challengeTable setup) r)
      (CorrelationIntractable.reductionAdversary (coin setup) r (A <$> ($ᵗ Coins : ProbComp Coins)))

/-- Plain CI assumption for the fixed batching relation, with a proof-producer-dependent budget. -/
def BatchCI (setup : Setup) {Coins : Type} [SampleableType Coins]
    (εb : (Coins → Transcript setup) → ℝ≥0∞) : Prop :=
  ∀ A, ciError setup A ≤ εb A

/-- Accepted batching with a true output and a false input is bounded by plain explicit-message CI. -/
theorem accumulationSoundness (setup : Setup) {Coins : Type} [SampleableType Coins]
    (A : Coins → Transcript setup) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[
      CorrelationIntractable.verify (coin setup) (challengeTable setup) successfulOutput (A c) ∧
        ¬ AllTrue (A c).1] ≤ ciError setup A := by
  simpa only [ciError, Bad, certificate, CorrelationIntractable.fsSuccessProb, prEvent_map] using
    (CorrelationIntractable.soundness (coin setup) (challengeTable setup) AllTrue successfulOutput
      (certificate setup) (rank setup) (setup.variables + 1)
      (challenge_schedule setup).1 (challenge_schedule setup).2 (A <$> ($ᵗ Coins : ProbComp Coins)))

end LeanVmSecurity.Recursion.Batch

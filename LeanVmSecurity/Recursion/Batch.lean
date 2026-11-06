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
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion.Batch

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open Interaction.Oracle.TypeTree
open scoped ENNReal

noncomputable section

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

/-- Honest residual Boolean sum after a fixed prefix of folding coordinates. -/
def residual {setup : Setup} (inputs : List (Input setup)) (lambda : E) (point : List E) : E :=
  ∑ i : Fin (2 ^ (setup.variables - point.length)),
    let full := point ++ List.ofFn (fun k : Fin (setup.variables - point.length) => bit i.val k.val)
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

/-- Root falsity, prover preservation and terminal truth for the batching sumcheck. -/
theorem state_laws (setup : Setup) (inputs : List (Input setup)) :
    (¬ AllTrue inputs → ¬ state inputs (.root _)) ∧
    ProverPreserves (protocol setup).tree (protocol setup).roles (state inputs) ∧
    (∀ path, successfulOutput inputs path → state inputs (.ofExecutionPath path)) := by
  sorry

/-- Ordinary soundness certificate with a concrete, hash-independent prefix predicate. -/
def certificate (setup : Setup) (inputs : List (Input setup)) :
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

/-- Exactly one batching draw and one sumcheck draw per bytecode variable. -/
theorem challenge_schedule (setup : Setup) :
    (∀ inputs, ChallengeSchedule (protocol setup).tree (protocol setup).roles
      (rank setup inputs) (setup.variables + 1)) ∧
    (∀ inputs, rank setup inputs (.root _) = 0) := by
  sorry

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
def ciError (setup : Setup) {Coins : Type} [SampleableType Coins]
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

end
end LeanVmSecurity.Recursion.Batch

/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6:
LeanerVM.Protocol.ToArkLib.GrandProduct and GrandProductSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Protocol.Retained

/-! Three batched product trees. Normalized sumcheck messages contain the cofactor of the known equality factor, of degree four in radix four. The final layer progressively restricts the constraint riders on its own challenges; intermediate layers retain their full zeroness. -/

@[expose] public section

namespace LeanVmSecurity.Protocol.GrandProduct

open LeanVmSecurity.Field LeanVmSecurity.Semantics
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- A point shared by the three sides, with one value per side. -/
structure Claim where
  /-- Low-variable-first coordinates. -/
  point : List E
  /-- Push, pull, and count claims. -/
  values : Fin 3 → E

/-- Odd root-most binary contraction followed by radix-four contractions. -/
def layers (μ : ℕ) : List ℕ :=
  (if μ % 2 = 1 then [1] else []) ++ List.replicate (μ / 2) 2

/-- Products below each node of the layer with `m` variables. -/
def level (μ m : ℕ) (leaves : Fin 3 → ℕ → E) (side : Fin 3) (i : ℕ) : E :=
  ∏ j : Fin (2 ^ (μ - m)), leaves side (i * 2 ^ (μ - m) + j.val)

/-- Truth of a three-sided layer claim. -/
def Claim.Holds (μ m : ℕ) (leaves : Fin 3 → ℕ → E) (c : Claim) : Prop :=
  c.point.length = m ∧ ∀ side, c.values side = mle m (level μ m leaves side) c.point

/-- Batching by three successive powers at each layer. -/
def batch (lam : E) (v : Fin 3 → E) : E := ∑ s : Fin 3, lam ^ s.val * v s

/-- Child values at a point in the parent variables. -/
def childValue (μ m ρ : ℕ) (leaves : Fin 3 → ℕ → E) (side : Fin 3)
    (child : ℕ) (z : List E) : E :=
  mle m (fun i ↦ level μ (m + ρ) leaves side (child + 2 ^ ρ * i)) z

/-- Degree-`2^ρ` cofactor of the known equality weight in one batched layer. -/
def cofactor (μ m ρ : ℕ) (leaves : Fin 3 → ℕ → E) (lam : E) (z : List E) : E :=
  ∑ s : Fin 3, lam ^ s.val * ∏ a : Fin (2 ^ ρ), childValue μ m ρ leaves s a.val z

/-- A normalized partial sum; already sampled equality factors are divided out algebraically. -/
def weightedPartial (m : ℕ) (f : List E → E) (point χ : List E) : E :=
  ∑ i : Fin (2 ^ (m - χ.length)),
    f (χ ++ List.ofFn (fun k : Fin (m - χ.length) ↦ bit i.val k.val)) *
      ∏ k : Fin (m - χ.length), eqFactor (point.getD (χ.length + k.val) 0) (bit i.val k.val)

/-- Coefficients of the bounded cofactor polynomial, constant term first. -/
abbrev Message (d : ℕ) := Fin (d + 1) → E

/-- Evaluate a degree-bounded coefficient message. -/
def evaluate (d : ℕ) (q : Message d) (x : E) : E :=
  ∑ i : Fin (d + 1), q i * x ^ i.val

/-- Known-equality-factor round check, retaining a degree-four rather than degree-five cofactor. -/
def check (d : ℕ) (r current : E) (q : Message d) : Bool :=
  decide ((1 - r) * evaluate d q 0 + r * evaluate d q 1 = current)

/-- Evaluation oracle for cofactor coefficient messages. -/
@[reducible] def messageInterface (d : ℕ) : OracleInterface (Message d) :=
  Sumcheck.Interaction.Knowledge.messageInterface
    { evaluate := fun _ q x ↦ evaluate d q x, accept := fun _ _ ↦ true }

/-- Normalized sumcheck with public rejection; no rejected branch exports leaf claims. -/
def roundsProtocol (d : ℕ) (tail : Protocol) : ℕ → Protocol
  | 0 => tail
  | n + 1 => .oracleWith (Message d) (messageInterface d)
      (.public .receiver (Option E) fun
        | none => .done
        | some _ => roundsProtocol d tail n)

/-- One fresh scalar for each child coordinate. -/
def interpolationProtocol (tail : Protocol) : ℕ → Protocol
  | 0 => tail
  | n + 1 => .public .receiver E fun _ ↦ interpolationProtocol tail n

/-- A layer combiner, a normalized sumcheck, the descendants, and their multilinear combination. -/
def layerProtocol (ρ m : ℕ) (tail : Protocol) : Protocol :=
  .public .receiver E fun _ ↦ roundsProtocol (2 ^ ρ)
    (.public .sender (Fin 3 → Fin (2 ^ ρ) → E) fun _ ↦ interpolationProtocol tail ρ) m

/-- The complete product-tree descent, with a specified terminal protocol. -/
def protocol (tail : Protocol) : List ℕ → ℕ → Protocol
  | [], _ => tail
  | ρ :: rest, m => layerProtocol ρ m (protocol tail rest (m + ρ))

/-- All padded table residuals vanish on Boolean rows. -/
def RidersZero {prog : Program} (l : Layout) (q : Stack prog) : Prop :=
  ∀ t, ∀ C ∈ constraints t, ∀ i : Fin (2 ^ l.height t),
    MvPolynomial.eval (fun c ↦ ofK (((q.rows t)[i.val]?.getD #[])[c]?.getD 0)) C = 0

/-- Extension of one fixed committed constraint-residual table. -/
def rider {prog : Program} (l : Layout) (q : Stack prog) (t : Fin 6)
    (C : MvPolynomial ℕ E) (z : List E) : E :=
  mle (l.height t) (fun i ↦ MvPolynomial.eval
    (fun c ↦ ofK (((q.rows t)[i]?.getD #[])[c]?.getD 0)) C) z

/-- A rider restricted at exactly the coordinates already sampled in the final layer. -/
def RidersRestricted {prog : Program} (l : Layout) (q : Stack prog)
    (σ : ℕ → Option E) : Prop :=
  ∀ t, ∀ C ∈ constraints t, ∀ z : List E, z.length = l.height t →
    (∀ k, ∀ a, σ k = some a → k < l.height t → z[k]?.getD 0 = a) → rider l q t C z = 0

/-- Partial point of the final layer: child coordinates first, followed by sumcheck coordinates. -/
def partialPoint (ρ : ℕ) (χ u : List E) (k : ℕ) : Option E :=
  if k < u.length then u[k]? else if ρ ≤ k then χ[k - ρ]? else none

/-- Intermediate layers preserve full riders; the last layer restricts them on the actual sampled coordinates. -/
def riderState {prog : Program} (l : Layout) (last : Bool) (ρ : ℕ)
    (χ u : List E) (q : Stack prog) : Prop :=
  if last then RidersRestricted l q (partialPoint ρ χ u) else RidersZero l q

/-- Knowledge before each normalized sumcheck round. -/
def roundRelation {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (point : List E)
    (lam current : E) (χ : List E) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ q.Fits l ∧ point.length = m ∧ riderState l last ρ χ [] q ∧
    current = weightedPartial m (cofactor μ m ρ (leaves q) lam) point χ

/-- Interpolating the supplied descendant tables at a partial child point. -/
def interpolated (ρ : ℕ) (children : Fin 3 → Fin (2 ^ ρ) → E)
    (u : List E) (side : Fin 3) (rest : ℕ) : E :=
  mle u.length (fun a ↦ children side
    ⟨(a + 2 ^ u.length * rest) % 2 ^ ρ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) u

/-- All remaining Boolean child assignments agree, while riders follow the same partial point. -/
def interpolationRelation {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (χ u : List E)
    (children : Fin 3 → Fin (2 ^ ρ) → E) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ q.Fits l ∧ riderState l last ρ χ u q ∧
    ∀ s, ∀ a : Fin (2 ^ (ρ - u.length)),
      interpolated ρ children u s a.val =
        mle u.length (fun b ↦ childValue μ m ρ (leaves q) s (b + 2 ^ u.length * a.val) χ) u

/-- Identity-witness annotations on interpolation challenges. -/
def interpolationLabels {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (χ : List E)
    (children : Fin 3 → Fin (2 ^ ρ) → E) (active : Bool) (tail : Protocol)
    (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree) :
    (n : ℕ) → List E → Retained.Labels (Stack prog) (interpolationProtocol tail n).tree
  | 0, u => out ⟨u ++ χ, fun s ↦ interpolated ρ children u s 0⟩ active
  | n + 1, u => ⟨interpolationRelation l μ m ρ leaves last χ u children active,
      fun r ↦ interpolationLabels l μ m ρ leaves last χ children active tail out n (u ++ [r])⟩

/-- Labels after the sumcheck: supplied descendants must reproduce its last cofactor claim. -/
def childrenLabels {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (point χ : List E)
    (lam current : E) (active : Bool) (tail : Protocol)
    (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree) :
    Retained.Labels (Stack prog)
      (Protocol.public .sender (Fin 3 → Fin (2 ^ ρ) → E) fun _ ↦ interpolationProtocol tail ρ).tree :=
  ⟨roundRelation l μ m ρ leaves last point lam current χ active, fun children ↦
    interpolationLabels l μ m ρ leaves last χ children
      (active && decide (current = ∑ s : Fin 3, lam ^ s.val * ∏ a : Fin (2 ^ ρ), children s a))
      tail out ρ []⟩

/-- Every normalized round keeps the same stack, including rejected branches. -/
def roundsLabels {prog : Program} (l : Layout) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (point : List E)
    (lam : E) (tail : Protocol) (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree) :
    (n : ℕ) → List E → E → Bool →
    Retained.Labels (Stack prog)
      (roundsProtocol (2 ^ ρ)
        (.public .sender (Fin 3 → Fin (2 ^ ρ) → E) fun _ ↦ interpolationProtocol tail ρ) n).tree
  | 0, χ, current, active => childrenLabels l μ m ρ leaves last point χ lam current active tail out
  | n + 1, χ, current, active =>
    ⟨roundRelation l μ m ρ leaves last point lam current χ active, fun message ↦
      ⟨roundRelation l μ m ρ leaves last point lam current χ active, fun
        | none => fun _ ↦ False
        | some r => roundsLabels l μ m ρ leaves last point lam tail out n (χ ++ [r])
            (evaluate (2 ^ ρ) message r)
            (active && check (2 ^ ρ) (point.getD χ.length 0) current message)⟩⟩

/-- Layer-boundary predicate before the batching scalar. -/
def layerRelation {prog : Program} (l : Layout) (μ m : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (c : Claim) (active : Bool) (q : Stack prog) : Prop :=
  active = true ∧ q.Fits l ∧ RidersZero l q ∧ c.Holds μ m (leaves q)

/-- All GKR prefix predicates, with the final layer using progressive rider restrictions. -/
def labels {prog : Program} (l : Layout) (μ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (tail : Protocol)
    (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree) :
    (steps : List ℕ) → (m : ℕ) → Claim → Bool →
    Retained.Labels (Stack prog) (protocol tail steps m).tree
  | [], _, c, active => out c active
  | ρ :: rest, m, c, active =>
    ⟨layerRelation l μ m leaves c active, fun lam ↦
      roundsLabels l μ m ρ leaves rest.isEmpty c.point lam (protocol tail rest (m + ρ))
        (fun next nextActive ↦ labels l μ leaves tail out rest (m + ρ) next nextActive) m [] (batch lam c.values) active⟩

/-- Uniform fresh challenge, or explicit public rejection if the round check fails. -/
def roundSample (d : ℕ) (r current : E) (message : Message d) : ProbComp (Option E) :=
  if check d r current message then some <$> ($ᵗ E) else pure none

/-- Uniform interpolation samplers, carrying the actual next layer point into its schedule. -/
def interpolationSchedule (ρ : ℕ) (χ : List E) (children : Fin 3 → Fin (2 ^ ρ) → E)
    (tail : Protocol) (next : Claim → RoundExtractor.ChallengeSchedule tail.tree tail.roles) :
    (n : ℕ) → List E → RoundExtractor.ChallengeSchedule (interpolationProtocol tail n).tree
      (interpolationProtocol tail n).roles
  | 0, u => next ⟨u ++ χ, fun s ↦ interpolated ρ children u s 0⟩
  | n + 1, u => ⟨⟨$ᵗ E, overE 1⟩, fun r ↦ interpolationSchedule ρ χ children tail next n (u ++ [r])⟩

/-- Normalized round samplers and errors at every authored message prefix. -/
def roundsSchedule (d : ℕ) (point : List E) (tail : Protocol)
    (next : List E → E → RoundExtractor.ChallengeSchedule tail.tree tail.roles) :
    (n : ℕ) → List E → E → RoundExtractor.ChallengeSchedule (roundsProtocol d tail n).tree
      (roundsProtocol d tail n).roles
  | 0, χ, current => next χ current
  | n + 1, χ, current => fun message ↦
    ⟨⟨roundSample d (point.getD χ.length 0) current message, overE d⟩, fun
      | none => PUnit.unit
      | some r => roundsSchedule d point tail next n (χ ++ [r]) (evaluate d message r)⟩

/-- Complete GKR challenge schedule; batching three trees costs two roots per combiner. -/
def challenges (tail : Protocol) (next : RoundExtractor.ChallengeSchedule tail.tree tail.roles) :
    (steps : List ℕ) → (m : ℕ) → Claim →
    RoundExtractor.ChallengeSchedule (protocol tail steps m).tree (protocol tail steps m).roles
  | [], _, _ => next
  | ρ :: rest, m, c =>
    ⟨⟨$ᵗ E, overE 2⟩, fun lam ↦ roundsSchedule (2 ^ ρ) c.point
      (.public .sender (Fin 3 → Fin (2 ^ ρ) → E) fun _ ↦ interpolationProtocol (protocol tail rest (m + ρ)) ρ)
      (fun χ _ ↦ ⟨PUnit.unit, fun children ↦
        interpolationSchedule ρ χ children (protocol tail rest (m + ρ))
          (challenges tail next rest (m + ρ)) ρ []⟩) m [] (batch lam c.values)⟩

/-- Parse interpolation messages while keeping the exact terminal protocol path. -/
def interpolationResult (ρ : ℕ) (χ : List E) (children : Fin 3 → Fin (2 ^ ρ) → E)
    (tail : Protocol) : (n : ℕ) → List E →
    (interpolationProtocol tail n).tree.ExecutionPath → Claim × tail.tree.ExecutionPath
  | 0, u, path => (⟨u ++ χ, fun s ↦ interpolated ρ children u s 0⟩, path)
  | n + 1, u, path =>
      let r : E := path.1
      interpolationResult ρ χ children tail n (u ++ [r]) path.2

/-- Parse normalized rounds; public rejection has no terminal claim. -/
def roundsResult (d : ℕ) (point : List E) (tail : Protocol) : (n : ℕ) → List E → E → Bool →
    (roundsProtocol d tail n).tree.ExecutionPath → Option (List E × E × Bool × tail.tree.ExecutionPath)
  | 0, χ, current, active, path => some (χ, current, active, path)
  | n + 1, χ, current, active, path => match path with
    | ⟨_, none, _⟩ => none
    | ⟨message, some r, rest⟩ => roundsResult d point tail n (χ ++ [r]) (evaluate d message r)
        (active && check d (point.getD χ.length 0) current message) rest

/-- Parse the actual shared leaf point and retain all check results. -/
def result (tail : Protocol) : (steps : List ℕ) → (m : ℕ) → Claim → Bool →
    (protocol tail steps m).tree.ExecutionPath → Option (Claim × Bool × tail.tree.ExecutionPath)
  | [], _, c, active, path => some (c, active, path)
  | ρ :: rest, m, c, active, path => do
      let lam : E := path.1
      let (χ, current, good, descendants) ← roundsResult (2 ^ ρ) c.point
        (.public .sender (Fin 3 → Fin (2 ^ ρ) → E) fun _ ↦
          interpolationProtocol (protocol tail rest (m + ρ)) ρ)
        m [] (batch lam c.values) active path.2
      let children : Fin 3 → Fin (2 ^ ρ) → E := descendants.1
      let (next, finalPath) := interpolationResult ρ χ children
        (protocol tail rest (m + ρ)) ρ [] descendants.2
      result tail rest (m + ρ) next
        (good && decide (current = ∑ s : Fin 3, lam ^ s.val * ∏ a : Fin (2 ^ ρ), children s a)) finalPath

/-- Sum of the local GKR error numerators, including the root-most binary layer when present. -/
def errorNumerator : List ℕ → ℕ → ℕ
  | [], _ => 0
  | ρ :: rest, m => 2 + m * 2 ^ ρ + ρ + errorNumerator rest (m + ρ)

/-- The three-tree combiner's actual existential bad-witness event, at one fixed layer prefix. -/
theorem combiner_badChallenge_le {prog : Program} (l : Layout) (q₀ : Stack prog) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (rest : List ℕ) (c : Claim) (active : Bool)
    (tail : Protocol) (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (hc : c.point.length = m) (hdepth : m + ρ ≤ μ) :
    Pr{let lam ← ($ᵗ E)}[RoundExtractor.badChallenge
      (Retained.extractor q₀ (labels l μ leaves tail out (ρ :: rest) m c active)) lam] ≤ overE 2 := by sorry

/-- A normalized round's actual bad-witness event, including riders restricted on this same challenge. -/
theorem normalized_round_badChallenge_le {prog : Program} (l : Layout) (q₀ : Stack prog)
    (μ m ρ n : ℕ) (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool)
    (point χ : List E) (lam current : E) (active : Bool) (message : Message (2 ^ ρ))
    (tail : Protocol) (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (hρ : ρ = 1 ∨ ρ = 2) (hc : point.length = m) (hχ : χ.length + (n + 1) = m) :
    Pr{let r ← roundSample (2 ^ ρ) (point.getD χ.length 0) current message}[
      RoundExtractor.badChallenge
        ((Retained.extractor q₀ (roundsLabels l μ m ρ leaves last point lam tail out
          (n + 1) χ current active) message).2.2) r] ≤ overE (2 ^ ρ) := by sorry

/-- A child-coordinate's actual bad-witness event, with the progressive rider restriction included. -/
theorem interpolation_badChallenge_le {prog : Program} (l : Layout) (q₀ : Stack prog)
    (μ m ρ n : ℕ) (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool)
    (χ u : List E) (children : Fin 3 → Fin (2 ^ ρ) → E) (active : Bool)
    (tail : Protocol) (out : Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (hχ : χ.length = m) (hu : u.length + (n + 1) = ρ)
    (hcover : last = true → l.maxHeight ≤ m + ρ)
    (hout : ∀ c good q, Retained.input (out c good) q ↔
      good = true ∧ q.Fits l ∧ c.Holds μ (m + ρ) (leaves q) ∧
        (if last then ∀ t, ∀ C ∈ constraints t, rider l q t C (c.point.take (l.height t)) = 0
          else RidersZero l q)) :
    Pr{let r ← ($ᵗ E)}[RoundExtractor.badChallenge
      (Retained.extractor q₀ (interpolationLabels l μ m ρ leaves last χ children active
        tail out (n + 1) u)) r] ≤ overE 1 := by sorry

/-- At a fixed prefix, a three-tree batch has at most two roots. -/
theorem combiner_local_le (truth claims : Fin 3 → E) (hne : truth ≠ claims) :
    Pr{let lam ← ($ᵗ E)}[batch lam truth = batch lam claims] ≤ overE 2 := by sorry

/-- A fixed nonzero constraint rider can disappear at at most one value of a newly fixed coordinate. -/
theorem rider_coordinate_local_le {prog : Program} (l : Layout) (q₀ : Stack prog)
    (σ : ℕ → Option E) (k : ℕ) (hfresh : σ k = none) (hne : ¬ RidersRestricted l q₀ σ) :
    Pr{let r ← ($ᵗ E)}[RidersRestricted l q₀ (Function.update σ k (some r))] ≤ overE 1 := by sorry

/-- A wrong descendant table agrees after a fresh multilinear coordinate at at most one root. -/
theorem interpolation_local_le (n : ℕ) (P Q : ℕ → E) (u : List E)
    (hne : ∃ a : Fin (2 ^ n), mle u.length (fun b ↦ P (b + 2 ^ u.length * a.val)) u ≠
      mle u.length (fun b ↦ Q (b + 2 ^ u.length * a.val)) u) :
    Pr{let r ← ($ᵗ E)}[∀ a : Fin (2 ^ (n - 1)),
      mle (u.length + 1) (fun b ↦ P (b + 2 ^ (u.length + 1) * a.val)) (u ++ [r]) =
      mle (u.length + 1) (fun b ↦ Q (b + 2 ^ (u.length + 1) * a.val)) (u ++ [r])] ≤ overE 1 := by sorry

/-- Distinct normalized degree-four (or binary degree-two) messages coincide at at most their degree many fresh challenges. -/
theorem round_local_le (d : ℕ) (p q : Message d) (hne : p ≠ q) :
    Pr{let r ← ($ᵗ E)}[evaluate d p r = evaluate d q r] ≤ overE d := by sorry

end
end LeanVmSecurity.Protocol.GrandProduct

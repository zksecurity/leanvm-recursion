/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.TableRefinement
public import LeanVmSecurity.Protocol.BusBadEvents

/-! Executable local schemas for the normalized bus product-tree presentation. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs OracleComp
open scoped ENNReal

/-- All prefix-fixed data for one concrete normalized product-tree draw. -/
structure NormalizedInput (prog : Program) (ρ : ℕ) where
  /-- Announced logical layout. -/
  layout : Layout
  /-- Product tree's full variable count. -/
  depth : ℕ
  /-- Number of parent variables at this layer. -/
  parent : ℕ
  /-- Candidate leaf-table interpretation. -/
  leaves : Stack prog → Fin 3 → ℕ → E
  /-- Final-layer rider restrictions are progressive. -/
  last : Bool
  /-- Retained equality point. -/
  point : List E
  /-- Already sampled normalized coordinates. -/
  history : List E
  /-- Entering layer batching scalar. -/
  batch : E
  /-- Running scalar claim. -/
  current : E
  /-- Public verifier activity. -/
  active : Bool
  /-- Transmitted positive-degree coefficients. -/
  message : GrandProduct.Message (2 ^ ρ)
  /-- Retained decoded candidate. -/
  candidate : Stack prog
  /-- The production product tree uses binary or radix-four layers. -/
  radix : ρ = 1 ∨ ρ = 2
  /-- Equality point width agrees with the layer. -/
  point_length : point.length = parent
  /-- This draw has an unassigned parent coordinate. -/
  history_length : history.length < parent

/-- The normalized schema checks the cofactor and all progressive riders on one candidate. -/
def normalizedSchema (prog : Program) (ρ : ℕ) : BadSchema E where
  Input := NormalizedInput prog ρ
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad data := GrandProduct.BadNormalizedCandidate data.layout data.depth data.parent ρ data.leaves
    data.last data.point data.history data.batch data.current data.active data.message data.candidate
  check data r := decide (GrandProduct.BadNormalizedCandidate data.layout data.depth data.parent ρ data.leaves
    data.last data.point data.history data.batch data.current data.active data.message data.candidate r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE (2 ^ ρ))
  bad_bound data _ := by
    have bound := GrandProduct.prob_badNormalizedCandidate_le data.layout data.depth
      data.parent ρ data.leaves data.last data.point data.history data.batch data.current data.active
      data.message data.candidate data.radix data.point_length data.history_length
    rw [SampleableType.prEvent_uniformSample_inst_irrel
      LeanVmSecurity.Protocol.instSampleableTypeE RingSwitch.sampleableE] at bound
    simpa only [Erased.out_mk] using bound

/-- All prefix-fixed data for one child-coordinate interpolation draw. -/
structure InterpolationInput (prog : Program) where
  /-- Announced logical layout. -/
  layout : Layout
  /-- Full product-tree variable count. -/
  depth : ℕ
  /-- Parent variable count. -/
  parent : ℕ
  /-- Child variable count. -/
  lanes : ℕ
  /-- Candidate leaf-table interpretation. -/
  leaves : Stack prog → Fin 3 → ℕ → E
  /-- Progressive riders are used in the final layer. -/
  last : Bool
  /-- Full sampled parent point. -/
  parentPoint : List E
  /-- Already sampled child coordinates. -/
  history : List E
  /-- Transmitted child values. -/
  children : Fin 3 → Fin (2 ^ lanes) → E
  /-- Public verifier activity. -/
  active : Bool
  /-- Retained decoded candidate. -/
  candidate : Stack prog
  /-- Parent point has the announced dimension. -/
  parent_length : parentPoint.length = parent
  /-- A child coordinate remains to be drawn. -/
  history_length : history.length < lanes
  /-- The final layer covers every constraint table. -/
  cover : last = true → layout.maxHeight ≤ parent + lanes

/-- A child-coordinate schema retains the one-root cost for both interpolation and riders. -/
def interpolationSchema (prog : Program) : BadSchema E where
  Input := InterpolationInput prog
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad data := GrandProduct.BadInterpolationCandidate data.layout data.depth data.parent data.lanes
    data.leaves data.last data.parentPoint data.history data.children data.active data.candidate
  check data r := decide (GrandProduct.BadInterpolationCandidate data.layout data.depth data.parent data.lanes
    data.leaves data.last data.parentPoint data.history data.children data.active data.candidate r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE 1)
  bad_bound data _ := by
    have bound := GrandProduct.prob_badInterpolationCandidate_le data.layout data.depth
      data.parent data.lanes data.leaves data.last data.parentPoint data.history data.children data.active
      data.candidate data.parent_length data.history_length data.cover
    rw [SampleableType.prEvent_uniformSample_inst_irrel
      LeanVmSecurity.Protocol.instSampleableTypeE RingSwitch.sampleableE] at bound
    simpa only [Erased.out_mk] using bound

/-- Normalized parent rounds reveal one cofactor message before each algebraic draw. -/
def grandRoundSchemas (prog : Program) (ρ : ℕ) {tail : Protocol} (suffix : Presentation tail)
    (schemas : BadSchemas suffix.coin) : (count : ℕ) → BadSchemas (grandRounds (2 ^ ρ) suffix count).coin
  | 0 => schemas
  | count + 1 => fun _ => ⟨normalizedSchema prog ρ, grandRoundSchemas prog ρ suffix schemas count⟩

/-- Child-coordinate schemas preserve the suffix and mark every interpolation draw algebraic. -/
def interpolationSchemas (prog : Program) {tail : Protocol} (suffix : Presentation tail)
    (schemas : BadSchemas suffix.coin) : (count : ℕ) → BadSchemas (interpolation suffix count).coin
  | 0 => schemas
  | count + 1 => ⟨interpolationSchema prog, interpolationSchemas prog suffix schemas count⟩

/-- Child-coordinate annotations retain the exact prefix and the continuation's endpoint law. -/
def interpolationAnnotation {prog : Program} (l : Layout) (fixed : Stack prog) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (χ : List E)
    (children : Fin 3 → Fin (2 ^ ρ) → E) (active : Bool)
    {tail : Protocol} (suffix : Presentation tail) (schemas : BadSchemas suffix.coin)
    (out : GrandProduct.Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (annotation : ∀ claim good, claim.point.length = m + ρ → BadAnnotation suffix.coin schemas
      (suffix.extractor (Retained.extractor fixed (out claim good))))
    (sum_length : χ.length = m) (cover : last = true → l.maxHeight ≤ m + ρ)
    (endpoint : ∀ claim good q, Retained.input (out claim good) q ↔
      good = true ∧ q.Fits l ∧ claim.Holds μ (m + ρ) (leaves q) ∧
        (if last then ∀ t, ∀ C ∈ constraints t,
          GrandProduct.rider l q t C (claim.point.take (l.height t)) = 0 else GrandProduct.RidersZero l q)) :
    (count : ℕ) → (history : List E) → history.length + count = ρ →
    BadAnnotation (interpolation suffix count).coin (interpolationSchemas prog suffix schemas count)
      ((interpolation suffix count).extractor (Retained.extractor fixed
        (GrandProduct.interpolationLabels l μ m ρ leaves last χ children active tail out count history)))
  | 0, history, length => annotation
      ⟨history ++ χ, fun side => GrandProduct.interpolated ρ children history side 0⟩ active
      (by simp only [List.length_append]; omega)
  | count + 1, history, length =>
      ⟨⟨l, μ, m, ρ, leaves, last, χ, history, children, active, fixed, sum_length,
          (by omega), cover⟩,
        (fun r _ escape => by
          have bad := GrandProduct.interpolation_escape_subset_badInterpolation l fixed μ m ρ count
            leaves last χ history children active tail out sum_length length cover endpoint
            [fixed] (List.mem_singleton_self _) r escape
          obtain ⟨candidate, member, bad⟩ := bad
          cases List.mem_singleton.mp member
          exact bad),
        fun r => interpolationAnnotation l fixed μ m ρ leaves last χ children active suffix schemas
          out annotation sum_length cover endpoint count (history ++ [r])
          (by simp only [List.length_append, List.length_singleton]; omega)⟩

/-- Normalized-round annotations check the actual message and fixed candidate at each draw. -/
def grandRoundAnnotation {prog : Program} (l : Layout) (fixed : Stack prog) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (last : Bool) (point : List E) (lam : E)
    {tail : Protocol} (out : GrandProduct.Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (child : Presentation (.public .sender (Fin 3 → Fin (2 ^ ρ) → E)
      (fun _ => GrandProduct.interpolationProtocol tail ρ)))
    (schemas : BadSchemas child.coin)
    (suffix : ∀ history current active, history.length = m → BadAnnotation child.coin schemas
      (child.extractor (Retained.extractor fixed
        (GrandProduct.childrenLabels l μ m ρ leaves last point history lam current active tail out))))
    (radix : ρ = 1 ∨ ρ = 2) (point_length : point.length = m) :
    (count : ℕ) → (history : List E) → (current : E) → (active : Bool) → history.length + count = m →
    BadAnnotation (grandRounds (2 ^ ρ) child count).coin (grandRoundSchemas prog ρ child schemas count)
      ((grandRounds (2 ^ ρ) child count).extractor (Retained.extractor fixed
        (GrandProduct.roundsLabels l μ m ρ leaves last point lam tail out count history current active)))
  | 0, history, current, active, length => suffix history current active (by omega)
  | count + 1, history, current, active, length => fun message =>
      ⟨⟨l, μ, m, leaves, last, point, history, lam, current, active, message, fixed,
          radix, point_length, (by omega)⟩,
        (fun r _ escape => by
          have bad := GrandProduct.normalized_escape_subset_badNormalizedRound l fixed μ m ρ count
            leaves last point history lam current active message tail out [fixed]
            (List.mem_singleton_self _) r escape
          obtain ⟨candidate, member, bad⟩ := bad
          cases List.mem_singleton.mp member
          exact bad),
        fun r => grandRoundAnnotation l fixed μ m ρ leaves last point lam out child schemas suffix
          radix point_length count (history ++ [r])
          (GrandProduct.evaluate (2 ^ ρ) (point.getD history.length 0) current message r)
          (active && GrandProduct.check (2 ^ ρ) (point.getD history.length 0) current message)
          (by simp only [List.length_append, List.length_singleton]; omega)⟩

/-- Three unequal fixed tree values collide under the fresh quadratic combiner. -/
def combinerSchema : BadSchema E where
  Input := (Fin 3 → E) × (Fin 3 → E)
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad data lam := data.1 ≠ data.2 ∧ GrandProduct.batch lam data.1 = GrandProduct.batch lam data.2
  check data lam := decide (data.1 ≠ data.2 ∧ GrandProduct.batch lam data.1 = GrandProduct.batch lam data.2)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE 2)
  bad_bound data _ := by
    simp only [Erased.out_mk]
    by_cases unequal : data.1 ≠ data.2
    · have bound := GrandProduct.combiner_local_le data.1 data.2 unequal
      rw [SampleableType.prEvent_uniformSample_inst_irrel
        LeanVmSecurity.Protocol.instSampleableTypeE RingSwitch.sampleableE] at bound
      exact (prEvent_mono _ _ _ (fun _ bad => bad.2)).trans bound
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ bad => unequal bad.1)).le.trans zero_le

/-- A layer transmits its child values before sampling the child interpolation coordinates. -/
def grandChild {tail : Protocol} (suffix : Presentation tail) (lanes : ℕ) :
    Presentation (.public .sender (Fin 3 → Fin (2 ^ lanes) → E)
      (fun _ => GrandProduct.interpolationProtocol tail lanes)) :=
  .sender (fun values : Fin 3 → Fin (2 ^ lanes) → E => fieldEvents fun i : Fin (3 * 2 ^ lanes) =>
    values ⟨i.val / 2 ^ lanes, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr i.isLt⟩
      ⟨i.val % 2 ^ lanes, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    (fun _ => interpolation suffix lanes)

/-- Each layer contributes its combiner, normalized parent rounds, and child coordinates. -/
def grandProductSchemas (prog : Program) {tail : Protocol} (suffix : Presentation tail)
    (schemas : BadSchemas suffix.coin) : (steps : List ℕ) → (used : ℕ) →
    BadSchemas (grandProduct suffix steps used).coin
  | [], _ => schemas
  | lanes :: rest, used =>
      ⟨combinerSchema, grandRoundSchemas prog lanes
        (grandChild (grandProduct suffix rest (used + lanes)) lanes)
        (fun _ => interpolationSchemas prog (grandProduct suffix rest (used + lanes))
          (grandProductSchemas prog suffix schemas rest (used + lanes)) lanes) used⟩

/-- The bus fingerprint uses the executable scalar sampler of the compiled presentation. -/
def busFingerprintSchema (prog : Program) (l : Layout) : BadSchema ((Fin 4 → E) × E) where
  Input := Stack prog
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad := Bus.BadFingerprintCandidate l
  check q ab := decide (Bus.BadFingerprintCandidate l q ab)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE (4 * 2 ^ l.busDepth prog))
  bad_bound q _ := by
    have bound := Bus.prob_badFingerprintCandidate_le l q
    rw [SampleableType.prEvent_uniformSample_inst_irrel _
      (inferInstance : SampleableType ((Fin 4 → E) × E))] at bound
    simpa only [Erased.out_mk] using bound

/-- The bus schema starts with the joint fingerprint and retains all product-tree rounds. -/
def busSchemas (prog : Program) (layout : Layout) : BadSchemas (busPresentation prog layout).coin :=
  ⟨busFingerprintSchema prog layout, fun _ =>
    grandProductSchemas prog
      (.sender (fun values : BoundaryValues => fieldEvents fun i : Fin 5 =>
        values (![BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize,
          .bytecodeFinalize] i)) (fun _ => .done)) (fun _ => PUnit.unit)
      (GrandProduct.layers (layout.busDepth prog)) 0⟩

/-- A layer-combiner escape supplies the concrete unequal tree-value vectors. -/
theorem combiner_escape {prog : Program} (l : Layout) (fixed : Stack prog) (μ m ρ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) (rest : List ℕ) (claim : GrandProduct.Claim) (active : Bool)
    (tail : Protocol) (out : GrandProduct.Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (point_length : claim.point.length = m) (depth : m + ρ ≤ μ) (lam : E)
    (escape : RoundExtractor.badChallenge
      (Retained.extractor fixed (GrandProduct.labels l μ leaves tail out (ρ :: rest) m claim active)) lam) :
    combinerSchema.Bad (fun side => mle m (GrandProduct.level μ m (leaves fixed) side) claim.point,
      claim.values) lam := by
  change ∃ q, ¬ (q = fixed ∧ GrandProduct.layerRelation l μ m leaves claim active q) ∧ q = fixed ∧
    Retained.input (GrandProduct.roundsLabels l μ m ρ leaves rest.isEmpty claim.point lam
      (GrandProduct.protocol tail rest (m + ρ))
      (fun next good => GrandProduct.labels l μ leaves tail out rest (m + ρ) next good)
      m [] (GrandProduct.batch lam claim.values) active) q at escape
  obtain ⟨q, absent, same, good⟩ := escape
  subst q
  rw [GrandProduct.roundsLabels_input] at good
  obtain ⟨ha, hf, _, hr, hvalue⟩ := good
  have riders := (GrandProduct.riderState_empty_iff l rest.isEmpty ρ fixed).mp hr
  constructor
  · intro equal
    exact absent ⟨rfl, ha, hf, riders, point_length, fun side => congrFun equal.symm side⟩
  · rw [GrandProduct.weightedPartial_initial μ m ρ (leaves fixed) lam claim.point depth] at hvalue
    exact hvalue.symm

/-- Complete product-tree annotations retain the exact parsed claim and progressive-rider endpoint. -/
def grandProductAnnotation {prog : Program} (l : Layout) (fixed : Stack prog) (μ : ℕ)
    (leaves : Stack prog → Fin 3 → ℕ → E) {tail : Protocol} (suffix : Presentation tail)
    (schemas : BadSchemas suffix.coin)
    (out : GrandProduct.Claim → Bool → Retained.Labels (Stack prog) tail.tree)
    (annotation : ∀ claim active, claim.point.length = μ →
      BadAnnotation suffix.coin schemas (suffix.extractor (Retained.extractor fixed (out claim active))))
    (cover : l.maxHeight ≤ μ)
    (endpoint : ∀ claim active q, Retained.input (out claim active) q ↔
      active = true ∧ q.Fits l ∧ claim.Holds μ μ (leaves q) ∧
        ∀ t, ∀ C ∈ constraints t, GrandProduct.rider l q t C (claim.point.take (l.height t)) = 0) :
    (steps : List ℕ) → (m : ℕ) → (claim : GrandProduct.Claim) → (active : Bool) →
    (∀ ρ ∈ steps, ρ = 1 ∨ ρ = 2) → claim.point.length = m → m + steps.sum = μ →
    BadAnnotation (grandProduct suffix steps m).coin (grandProductSchemas prog suffix schemas steps m)
      ((grandProduct suffix steps m).extractor
        (Retained.extractor fixed (GrandProduct.labels l μ leaves tail out steps m claim active)))
  | [], m, claim, active, _, length, finish =>
      annotation claim active (by simp only [List.sum_nil, Nat.add_zero] at finish; omega)
  | ρ :: rest, m, claim, active, radices, length, finish =>
      ⟨(fun side => mle m (GrandProduct.level μ m (leaves fixed) side) claim.point, claim.values),
        (fun lam _ escape => combiner_escape l fixed μ m ρ leaves rest claim active tail out length
          (by simp only [List.sum_cons] at finish; omega) lam escape),
        fun lam => grandRoundAnnotation l fixed μ m ρ leaves rest.isEmpty claim.point lam
          (fun next nextActive => GrandProduct.labels l μ leaves tail out rest (m + ρ) next nextActive)
          (grandChild (grandProduct suffix rest (m + ρ)) ρ)
          (fun _ => interpolationSchemas prog (grandProduct suffix rest (m + ρ))
            (grandProductSchemas prog suffix schemas rest (m + ρ)) ρ)
          (fun history current good history_length children =>
            interpolationAnnotation l fixed μ m ρ leaves rest.isEmpty history children
              (good && decide (current = ∑ side : Fin 3, lam ^ side.val * ∏ a : Fin (2 ^ ρ), children side a))
              (grandProduct suffix rest (m + ρ)) (grandProductSchemas prog suffix schemas rest (m + ρ))
              (fun next nextActive => GrandProduct.labels l μ leaves tail out rest (m + ρ) next nextActive)
              (fun next nextActive next_length => grandProductAnnotation l fixed μ leaves suffix schemas out annotation
                cover endpoint rest (m + ρ) next nextActive
                (fun σ member => radices σ (List.mem_cons_of_mem _ member)) next_length
                (by simpa only [List.sum_cons, Nat.add_assoc] using finish))
              history_length
              (by intro empty; have := List.isEmpty_iff.mp empty; subst rest
                  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at finish; omega)
              (by
                intro next nextActive q
                cases rest with
                | nil =>
                    have equal : m + ρ = μ := by simpa using finish
                    subst μ
                    exact endpoint next nextActive q
                | cons σ rest =>
                    change GrandProduct.layerRelation l μ (m + ρ) leaves next nextActive q ↔ _
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, GrandProduct.layerRelation]
                    exact and_congr_right fun _ => and_congr_right fun _ => and_comm)
              ρ [] (by simp only [List.length_nil, Nat.zero_add]))
          (radices ρ List.mem_cons_self) length m [] (GrandProduct.batch lam claim.values) active
          (by simp only [List.length_nil, Nat.zero_add])⟩

/-- The complete bus annotation retains its candidate through fingerprinting and every tree layer. -/
def busAnnotation {prog : Program} (layout : Layout) (fixed : Stack prog) :
    BadAnnotation (busPresentation prog layout).coin (busSchemas prog layout)
      ((busPresentation prog layout).extractor (Bus.extractor prog layout fixed)) :=
  ⟨fixed, (fun ab _ escape => by
    obtain ⟨q, member, bad⟩ := Bus.fingerprint_escape_subset_badFingerprint layout fixed [fixed]
      (List.mem_singleton_self _) ab escape
    cases List.mem_singleton.mp member
    exact bad),
    fun ab roots => grandProductAnnotation layout fixed (layout.busDepth prog)
      (Bus.leaves layout ab.1 ab.2)
      (.sender (fun values : BoundaryValues => fieldEvents fun i : Fin 5 =>
        values (![BoundaryColumn.memory 0, .memory 1, .memory 2, .memoryFinalize,
          .bytecodeFinalize] i)) (fun _ => .done)) (fun _ => PUnit.unit)
      (fun claim active => ⟨Bus.leafRelation layout ab.1 ab.2 claim active,
        fun values => Bus.Terminal layout (Bus.output prog layout ab.1 ab.2 claim values active)⟩)
      (fun _ _ _ _ => PUnit.unit) (Bus.maxHeight_le_depth layout prog)
      (fun _ _ _ => Iff.rfl) (GrandProduct.layers (layout.busDepth prog)) 0
      ⟨[], ![roots.1, roots.1, roots.2]⟩ (decide (roots.2 ≠ 0))
      (fun ρ member => GrandProduct.mem_layers (layout.busDepth prog) ρ member) rfl
      (by rw [Nat.zero_add, GrandProduct.layers_sum])⟩

end LeanVmSecurity.Compiled

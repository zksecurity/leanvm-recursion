/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.InitialBadEvents
public import LeanVmSecurity.Keccak.Gkr.FastClaims
public import LeanVmSecurity.Keccak.Gkr.PointBadEvents
public import LeanVmSecurity.Compiled.TableRefinement

/-! Executable prefix refinements along the actual Keccak wire schedule. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction.Oracle.Security.StandardBcs OracleComp
open scoped ENNReal

/-- A GKR challenge tests either its finite initial restriction or its bounded scalar discrepancy. -/
def gkrSchema [SampleableType E] (p : ℕ) (kind : Challenge) : BadSchema E where
  Input := InitialInput p ⊕ RootEvaluator kind.numerator
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad data r := match data with
    | .inl initial => initial.Bad r
    | .inr root => root.Bad r
  check data r := match data with
    | .inl initial => decide (initial.Bad r)
    | .inr root => decide (root.Bad r)
  check_iff data r := by cases data <;> exact decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk (overE kind.numerator)
  bad_bound data _ := by
    simp only [Erased.out_mk]
    cases data with
    | inl initial =>
        refine ((initialSchema p).bad_bound initial rfl).trans ?_
        simp only [initialSchema, Erased.out_mk, overE]
        apply ENNReal.div_le_div_right
        have positive : 1 ≤ kind.numerator := by cases kind <;> simp only [Challenge.numerator] <;> omega
        exact_mod_cast positive
    | inr root =>
        have bound := root.bad_bound
        rw [SampleableType.prEvent_uniformSample_inst_irrel _
          (inferInstance : SampleableType E)] at bound
        exact bound

/-- An authored challenge's computable input contains every accepting fixed-prefix escape. -/
structure PrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (offset : ℕ) (kind : Challenge) (before after : Cut) where
  /-- Prefix-fixed finite input for this scheduled challenge. -/
  input : List (List E) → (gkrSchema p kind).Input
  /-- Every same-prefix escape is in the executable event. -/
  escape : ∀ history, history.length = offset →
    (cuts p)[history.length]? = some before → (cuts p)[history.length + 1]? = some after →
    ∀ r, ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q →
      (gkrSchema p kind).Bad (input history) r

/-- A challenge retains its concrete successor cut and executable containment proof. -/
structure PrefixChallenge {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (offset : ℕ) (kind : Challenge) (before : Cut) (rest : List (WireStep × Cut)) where
  /-- Semantic cut after this scalar. -/
  after : Cut
  /-- The next authored node starts at this cut. -/
  head : rest.head?.map Prod.snd = some after
  /-- Executable input and escape containment for this challenge. -/
  refinement : PrefixRefinement x output q offset kind before after

/-- Executable refinements follow the concrete message-and-challenge schedule. -/
def PrefixRefinementChain {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p) :
    ℕ → List (WireStep × Cut) → Type
  | _, [] => PUnit
  | offset, (.message _, _) :: rest => PrefixRefinementChain x output q (offset + 1) rest
  | offset, (.challenge kind, before) :: rest =>
      PrefixChallenge x output q offset kind before rest × PrefixRefinementChain x output q (offset + 1) rest

/-- Any accepting successor supplies a well-shaped prefix for the canonical completion. -/
theorem canonical_authored_of_escape {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (history : List (List E)) (r : E) (good : prefixClaim x output (history ++ [[r]]) q) :
    history <+: transcriptMessages (LeanVmSecurity.Compose.prefixTranscript p history) := by
  obtain ⟨_, _, t, authored, _, _⟩ := good
  apply LeanVmSecurity.Compose.prefix_prefixTranscript
  exact LeanVmSecurity.Compose.prefix_shape_of_completion history t
    ((List.prefix_append history _).trans authored)

/-- Canonical completion computes the input while an accepting successor proves its authorship. -/
def canonicalRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (offset : ℕ) (kind : Challenge) (before after : Cut)
    (data : Transcript E p → (gkrSchema p kind).Input)
    (subset : ∀ history, history.length = offset →
      (cuts p)[history.length]? = some before → (cuts p)[history.length + 1]? = some after →
      ∀ t, history <+: transcriptMessages t → ∀ r,
      ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q →
        (gkrSchema p kind).Bad (data t) r) : PrefixRefinement x output q offset kind before after where
  input history := data (LeanVmSecurity.Compose.prefixTranscript p history)
  escape history length source target r bad := subset history length source target _
    (canonical_authored_of_escape x output q history r bad.2) r bad

/-- One initial coordinate uses its direct finite affine restriction event. -/
def initialPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (i : Fin (p + 10)) (kind : Challenge) :
    PrefixRefinement x output q i.val kind (.start i.val) (.start (i.val + 1)) :=
  canonicalRefinement x output q _ kind _ _ (fun t => .inl (initialInput q x output t i))
    (fun history length source target t authored r bad =>
      initial_escape_subset x output q i history length source target t authored r bad)

/-- A product-point prefix uses the degree-forty-six executable discrepancy. -/
def productPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p) (d : Fin 12) :
    PrefixRefinement x output q (layerOffset p d + 1) (.productPoint d.val) (.product d) (.pack d 0) :=
  canonicalRefinement x output q _ _ _ _
    (fun t => .inr ((productEvaluator q d (claimAt x output t d.castSucc)).sub
      (messageEvaluator 46 (t.layers d).product)))
    (fun history length source target t authored r bad =>
      prefix_product_escape_subset x output q d history length source target t authored r bad)

/-- Pack-prefix containment discharges the concrete cofactor coefficient premises. -/
def packPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (i : Fin (p + 1)) (after : Cut)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.pack d (i.val + 1))) :
    PrefixRefinement x output q (layerOffset p d + 2 + 2 * i.val + 1)
      (.packSegment d.val i.val) (.pack d i.val) after :=
  canonicalRefinement x output q _ _ _ _ (fun t => .inr (packDiscrepancy x output q d t i))
    (fun history length source target t authored r bad =>
      prefix_pack_escape_subset x output q d i history after length source target boundary t authored r bad)

/-- Position-prefix containment uses the concrete cubic summand coefficients. -/
def positionPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p) (d : Fin 12) (i : Fin 11) :
    PrefixRefinement x output q (layerOffset p d + (2 * p + 4) + 2 * i.val + 1)
      (.position d.val i.val) (.position d i.val) (.position d (i.val + 1)) :=
  canonicalRefinement x output q _ _ _ _ (fun t => .inr (positionDiscrepancy x output q d t i))
    (fun history length source target t authored r bad =>
      prefix_position_escape_subset x output q d i history length source target t authored r bad)

/-- Beta-prefix containment retains the three shifted-value discrepancy coefficients. -/
def betaPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p) (d : Fin 12) :
    PrefixRefinement x output q (layerOffset p d + (2 * p + 27))
      (.beta d.val) (.batch d) (betaNextCut d) :=
  canonicalRefinement x output q _ _ _ _ (fun t => .inr (betaEvaluator q d (t.layers d)))
    (fun history length source target t authored r bad =>
      prefix_beta_escape_subset x output q d history length source target t authored r bad)

/-- Middle-word opening prefixes use their concrete quadratic residual coefficients. -/
def wordPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (i : Fin 6) (after : Cut)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.word (i.val + 1))) :
    PrefixRefinement x output q (wordOffset p + 2 * i.val + 1) (.outputSlot i.val) (.word i.val) after :=
  canonicalRefinement x output q _ _ _ _ (fun t => .inr (wordDiscrepancy x q t i))
    (fun history length source target t authored r bad =>
      prefix_word_escape_subset x output q i history after length source target boundary t authored r bad)

/-- Input opening prefixes use the quadratic slice residual at their authored coordinate. -/
def inputPrefixRefinement {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (i : Fin 10) (kind : Challenge) (degree : kind.numerator = 2) (after : Cut)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.input (i.val + 1))) :
    PrefixRefinement x output q (inputOffset p + 2 * i.val + 1) kind (.input i.val) after := by
  apply canonicalRefinement x output q _ _ _ _
    (fun t => .inr (degree.symm ▸ inputDiscrepancy x output q t i))
  intro history length source target t authored r bad
  apply (RootEvaluator.bad_cast degree.symm _ r).mpr
  exact prefix_input_escape_subset x output q i history after length source target boundary t authored r bad

/-- Round blocks compose their per-coordinate bounds with the continuation's bound chain. -/
def prefixRefinementChain_rounds {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (count degree offset : Nat) (kind : Nat → Challenge) (cut : Nat → Cut)
    (tail : List (WireStep × Cut)) (last : Cut)
    (head : tail.head?.map Prod.snd = some last)
    (valid : PrefixRefinementChain x output q (offset+2*count) tail)
    (bounds : ∀ i, i < count → PrefixRefinement x output q (offset+2*i+1) (kind i) (cut i)
      (if i+1 < count then cut (i+1) else last)) :
    PrefixRefinementChain x output q offset (roundNodes count degree kind cut ++ tail) := by
  induction count generalizing offset kind cut with
  | zero => exact valid
  | succ n ih =>
    have he : roundNodes (n+1) degree kind cut =
        [(.message (degree+1), cut 0), (.challenge (kind 0), cut 0)] ++
          roundNodes n degree (fun i => kind (i+1)) (fun i => cut (i+1)) := by
      simp only [roundNodes, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [he, List.append_assoc]
    refine ⟨⟨if 1 < n+1 then cut 1 else last, ?_, ?_⟩, ?_⟩
    · change (roundNodes n degree (fun i => kind (i+1)) (fun i => cut (i+1)) ++ tail).head?.map
        Prod.snd = _
      rw [roundNodes_head, head]
      by_cases hn : n = 0
      · simp only [hn, ite_true, Nat.lt_irrefl, ite_false]
      · simp only [hn, ite_false, show 1 < n+1 by omega, ite_true, Nat.zero_add]
    · exact bounds 0 (by omega)
    · apply ih (offset+1+1) (fun i => kind (i+1)) (fun i => cut (i+1))
      · rw [show offset+1+1+2*n = offset+2*(n+1) by omega]
        exact valid
      · intro i hi
        have hb := bounds (i+1) (by omega)
        simp only [Nat.add_lt_add_iff_right] at hb
        have hoff : offset+1+1+2*i+1 = offset+2*(i+1)+1 := by omega
        rw [hoff]
        exact hb


/-- Consecutive initial coordinates compose their affine collision bounds. -/
def prefixRefinementChain_initial {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (count offset : Nat) (kind : Nat → Challenge) (tail : List (WireStep × Cut))
    (head : tail.head?.map Prod.snd = some (.start (offset+count)))
    (valid : PrefixRefinementChain x output q (offset+count) tail)
    (limit : offset+count ≤ p+10) :
    PrefixRefinementChain x output q offset
      ((List.range count).map (fun i => (.challenge (kind i), .start (offset+i))) ++ tail) := by
  induction count generalizing offset kind with
  | zero => simpa only [Nat.add_zero, List.range_zero, List.map_nil, List.nil_append] using valid
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append, Function.comp_def, Nat.add_zero]
    refine ⟨⟨.start (offset+1), ?_, ?_⟩, ?_⟩
    · cases n with
      | zero => simpa only [List.range_zero, List.map_nil, List.nil_append] using head
      | succ n => simp only [List.range_succ_eq_map, List.map_cons, List.cons_append,
          List.head?_cons, Option.map_some]
    · exact initialPrefixRefinement x output q ⟨offset, by omega⟩ (kind 0)
    · have he : (fun i => (WireStep.challenge (kind i.succ), Cut.start (offset+i.succ))) =
          (fun i => (WireStep.challenge (kind (i+1)), Cut.start (offset+1+i))) := by
        funext i
        congr 2
        omega
      rw [he]
      apply ih (offset+1) (fun i => kind (i+1))
      · rw [show offset+1+n = offset+(n+1) by omega]
        exact head
      · rw [show offset+1+n = offset+(n+1) by omega]
        exact valid
      · omega


/-- One layer composes its product, two cubic sumchecks, and beta bounds. -/
def prefixRefinementChain_layer {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (tail : List (WireStep × Cut))
    (head : tail.head?.map Prod.snd = some (betaNextCut d))
    (valid : PrefixRefinementChain x output q (layerOffset p d+(2*p+28)) tail) :
    PrefixRefinementChain x output q (layerOffset p d) (layerNodes p d ++ tail) := by
  simp only [layerNodes, List.append_assoc, List.cons_append, List.nil_append]
  rw [PrefixRefinementChain, PrefixRefinementChain]
  refine ⟨⟨.pack d 0, ?_, ?_⟩, ?_⟩
  · rw [roundNodes_head]
    simp only [Nat.add_one_ne_zero, ite_false]
  · exact productPrefixRefinement x output q d
  · apply prefixRefinementChain_rounds x output q (p+1) 1 (layerOffset p d+1+1)
      (.packSegment d.val) (.pack d) _ (.position d 0)
    · rw [roundNodes_head]
      rfl
    · have hoff : layerOffset p d+1+1+2*(p+1) = layerOffset p d+(2*p+4) := by omega
      rw [hoff]
      apply prefixRefinementChain_rounds x output q 11 2 (layerOffset p d+(2*p+4))
        (.position d.val) (.position d) _ (.position d 11)
      · rfl
      · rw [PrefixRefinementChain, PrefixRefinementChain]
        refine ⟨⟨betaNextCut d, head, ?_⟩, ?_⟩
        · exact betaPrefixRefinement x output q d
        · simpa only [show layerOffset p d + (2 * p + 4) + 2 * 11 + 1 + 1 =
            layerOffset p d + (2 * p + 28) by omega] using valid
      · intro i hi
        have result := positionPrefixRefinement x output q d ⟨i, hi⟩
        by_cases h : i + 1 < 11
        · simpa only [h, ite_true] using result
        · have equal : i + 1 = 11 := by omega
          simpa only [equal, Nat.lt_irrefl, ite_false] using result
    · intro i hi
      apply packPrefixRefinement x output q d ⟨i, hi⟩
      intro t good
      by_cases h : i+1 < p+1
      · simpa only [h, ite_true] using good
      · have he : i+1 = p+1 := by omega
        rw [he]
        exact pack_end_preserving x output q d t (by simpa only [h, ite_false] using good)


/-- The two opening sumchecks compose their quadratic bounds and deterministic message suffixes. -/
def prefixRefinementChain_openings {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p) :
    PrefixRefinementChain x output q (wordOffset p)
      (roundNodes 6 1 .outputSlot .word ++ [(.message 1, .wordEnd)] ++
        roundNodes 4 1 .inputLow .input ++ roundNodes 6 1 .inputSlot (fun i => .input (4+i)) ++
        [(.message 64, .inputEnd)]) := by
  simp only [List.append_assoc]
  apply prefixRefinementChain_rounds x output q 6 1 (wordOffset p) .outputSlot .word _ .wordEnd
  · rfl
  · rw [List.singleton_append, PrefixRefinementChain]
    have hoff : wordOffset p+2*6+1 = inputOffset p := rfl
    rw [hoff]
    apply prefixRefinementChain_rounds x output q 4 1 (inputOffset p) .inputLow .input _ (.input 4)
    · rw [roundNodes_head]
      rfl
    · apply prefixRefinementChain_rounds x output q 6 1 (inputOffset p+2*4) .inputSlot
        (fun i => .input (4+i)) _ .inputEnd
      · rfl
      · exact PUnit.unit
      · intro i hi
        have offset : inputOffset p + 2 * 4 + 2 * i + 1 = inputOffset p + 2 * (4 + i) + 1 := by omega
        rw [offset]
        apply inputPrefixRefinement x output q ⟨4 + i, by omega⟩ (.inputSlot i) rfl
        intro t good
        by_cases h : i+1 < 6
        · simpa only [h, ite_true, Nat.add_assoc] using good
        · have he : 4+i+1 = 10 := by omega
          simpa only [h, ite_false, cutHolds, he] using good
    · intro i hi
      apply inputPrefixRefinement x output q ⟨i, by omega⟩ (.inputLow i) rfl
      intro t good
      by_cases h : i+1 < 4
      · simpa only [h, ite_true] using good
      · have he : i+1 = 4 := by omega
        simpa only [cutHolds, he, Nat.lt_irrefl, ite_false] using good
  · intro i hi
    apply wordPrefixRefinement x output q ⟨i, hi⟩
    intro t good
    by_cases h : i+1 < 6
    · simpa only [h, ite_true] using good
    · have he : i+1 = 6 := by omega
      simpa only [cutHolds, he, Nat.lt_irrefl, ite_false] using good


/-- A consecutive suffix of layers composes with the fixed opening continuation. -/
def prefixRefinementChain_layers {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (count start : Nat) (finish : start+count = 12) (tail : List (WireStep × Cut))
    (head : tail.head?.map Prod.snd = some (.word 0))
    (valid : PrefixRefinementChain x output q (wordOffset p) tail) :
    PrefixRefinementChain x output q (p+11+(2*p+28)*start)
      ((List.ofFn fun i : Fin count => layerNodes p ⟨start+i.val, by omega⟩).flatten ++ tail) := by
  induction count generalizing start with
  | zero =>
    have hs : start = 12 := by omega
    subst start
    simpa only [List.ofFn_zero, List.flatten_nil, List.nil_append, wordOffset, Nat.mul_comm] using valid
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    apply prefixRefinementChain_layer x output q ⟨start, by omega⟩
    · cases n with
      | zero =>
        have hs : start = 11 := by omega
        simpa only [List.ofFn_zero, List.flatten_nil, List.nil_append, betaNextCut,
          show ¬ start+1 < 12 by omega, dite_false] using head
      | succ n =>
        simp only [List.ofFn_succ, List.flatten_cons, layerNodes, List.cons_append,
          List.head?_cons, Option.map_some, betaNextCut, show start+1 < 12 by omega, dite_true,
          Fin.val_zero, Fin.val_succ]
    · have he : (fun i : Fin n => layerNodes p ⟨start+i.succ.val, by omega⟩) =
          (fun i : Fin n => layerNodes p ⟨(start+1)+i.val, by omega⟩) := by
        funext i
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [he]
      have h := ih (start+1) (by omega)
      convert h using 1
      dsimp only [layerOffset]
      simp only [Nat.mul_add, Nat.mul_one]
      omega


/-- Every authored challenge in the complete annotated schedule has its local bound. -/
def scheduleNodes_prefixRefinementChain {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p) :
    PrefixRefinementChain x output q 0 (scheduleNodes p) := by
  unfold scheduleNodes
  simp only [List.append_assoc]
  have start : (fun i => (WireStep.challenge (.initialInstance i), Cut.start i)) =
      (fun i => (WireStep.challenge (.initialInstance i), Cut.start (0+i))) := by
    simp only [Nat.zero_add]
  rw [start]
  apply prefixRefinementChain_initial x output q (p+4) 0 .initialInstance
  · simp only [List.cons_append, List.nil_append, List.head?_cons, Option.map_some, Nat.zero_add]
  · simp only [Nat.zero_add, List.cons_append, List.nil_append]
    rw [PrefixRefinementChain]
    refine ⟨⟨.start (p+5), ?_, ?_⟩, ?_⟩
    · simp only [List.range_succ_eq_map, List.map_cons, List.cons_append,
        List.head?_cons, Option.map_some, Nat.add_zero]
    · exact initialPrefixRefinement x output q ⟨p + 4, by omega⟩ .segment
    · have offset : p + 4 + 1 = p + 5 := by omega
      rw [offset]
      apply prefixRefinementChain_initial x output q 5 (p+5) .lane
      · rfl
      · rw [PrefixRefinementChain]
        have hoff : p+5+5+1 = p+11+(2*p+28)*0 := by omega
        rw [hoff]
        apply prefixRefinementChain_layers x output q 12 0 rfl
        · rw [roundNodes_head]
          rfl
        · exact prefixRefinementChain_openings x output q
      · omega
  · omega

end LeanVmSecurity.Keccak.Gkr

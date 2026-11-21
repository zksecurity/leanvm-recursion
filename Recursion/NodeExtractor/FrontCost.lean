/-
  Recursion.NodeExtractor.FrontCost

  What the front's phases keep of the state and return, and the front's price.
-/

module

public import Recursion.NodeExtractor.FrontC
public import Recursion.NodeExtractor.KeccakCost
public import Recursion.NodeExtractor.RingCost
public import Recursion.NodeExtractor.BusCost
public import Recursion.NodeExtractor.TableCost
public import Recursion.NodeExtractor.LayoutCost

/-!
# The front's phases: what they keep, what they return

* `Keeps s s'`: from `s` to `s'` the state's invariant holds on (`Inv L`, at every `L`) and the
  roots stay. Every phase after the stack's commitment keeps it (`*_keeps`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Keeping the state -/

/-- **From `s` to `s'` the invariant holds on and the roots stay.** -/
def Keeps (s s' : VerifierProgramState) : Prop :=
  ∀ L, Inv L s → Inv L s' ∧ s'.roots = s.roots

theorem Keeps.refl (s : VerifierProgramState) : Keeps s s := fun _ h ↦ ⟨h, rfl⟩

theorem Keeps.trans {s1 s2 s3 : VerifierProgramState} (h1 : Keeps s1 s2) (h2 : Keeps s2 s3) :
    Keeps s1 s3 := fun L h ↦
  let ⟨i, e⟩ := h1 L h
  let ⟨i', e'⟩ := h2 L i
  ⟨i', e'.trans e⟩

theorem readS_keeps {s : VerifierProgramState} {r : E × VerifierProgramState}
    (hr : readS s = some r) : Keeps s r.2 := fun _ h ↦ readS_inv h hr

theorem readNS_keeps {n : ℕ} {s : VerifierProgramState} {r : List E × VerifierProgramState}
    (hr : readNS n s = some r) : Keeps s r.2 := fun _ h ↦ readNS_inv n h hr

theorem sampleS_keeps (s : VerifierProgramState) : Keeps s (sampleS s).2 := fun _ h ↦ sampleS_inv h

theorem sampleNS_keeps (n : ℕ) (s : VerifierProgramState) : Keeps s (sampleNS n s).2 :=
  fun _ h ↦ sampleNS_inv n h

theorem roundPolyS_keeps {count : ℕ} {claim : E} {eq : Option E} {s : VerifierProgramState}
    {r : List E × VerifierProgramState} (hr : roundPolyS count claim eq s = some r) :
    Keeps s r.2 := by
  cases eq with
  | none => exact fun _ h ↦ roundPlainS_inv h hr
  | some e =>
    unfold roundPolyS roundEqS at hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact readNS_keeps (r := t) ht

theorem roundEqS_keeps {count : ℕ} {claim e : E} {s : VerifierProgramState}
    {r : List E × VerifierProgramState} (hr : roundEqS count claim e s = some r) : Keeps s r.2 :=
  roundPolyS_keeps (eq := some e) hr

theorem sumcheckS_keeps (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E)
    (s : VerifierProgramState) {r : (List E × E) × VerifierProgramState},
    sumcheckS claim count eqs s = some r → Keeps s r.2
  | [], _, s, r, hr => by
    simp only [sumcheckS, Option.some.injEq] at hr; subst hr; exact Keeps.refl s
  | eq :: eqs, claim, s, r, hr => by
    simp only [sumcheckS] at hr
    rcases h1 : roundPolyS count claim eq s with _ | ⟨message, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ((roundPolyS_keeps h1).trans (sampleS_keeps s1)).trans (sumcheckS_keeps count eqs _ _ (r := t) ht)

/-! ## The bus -/

theorem gkrStepS_keeps (step : ℕ) (gs : GkrState) {s : VerifierProgramState}
    {r : GkrState × VerifierProgramState} (hr : gkrStepS step gs s = some r) : Keeps s r.2 := by
  unfold gkrStepS at hr
  split at hr
  rename_i combiner s1 e1
  try dsimp only at hr
  split at hr
  · simp at hr
  rename_i x claim' s2 e2
  split at hr
  · simp at hr
  rename_i c0 s3 e3
  split at hr
  · simp at hr
  rename_i c1 s4 e4
  split at hr
  · simp at hr
  rename_i c2 s5 e5
  split at hr
  · obtain rfl := Option.some.inj hr
    have k1 : Keeps s s1 := by have := sampleS_keeps s; rw [e1] at this; exact this
    exact ((((k1.trans (sumcheckS_keeps _ _ _ s1 e2)).trans (readNS_keeps e3)).trans
      (readNS_keeps e4)).trans (readNS_keeps e5)).trans (sampleNS_keeps step s5)
  · simp at hr

theorem gkrLayersS_keeps : ∀ (n : ℕ) (gs : GkrState) (s : VerifierProgramState)
    {r : GkrState × VerifierProgramState}, gkrLayersS n gs s = some r → Keeps s r.2
  | 0, _, s, r, hr => by
    simp only [gkrLayersS, Option.some.injEq] at hr; subst hr; exact Keeps.refl s
  | 1, gs, s, r, hr => by
    simp only [gkrLayersS] at hr
    rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    exact (gkrStepS_keeps 1 gs h1).trans (gkrLayersS_keeps 0 g1 s1 hr)
  | n + 2, gs, s, r, hr => by
    simp only [gkrLayersS] at hr
    split at hr
    · rcases h1 : gkrStepS 1 gs s with _ | ⟨g1, s1⟩
      · simp [h1] at hr
      simp only [h1] at hr
      exact (gkrStepS_keeps 1 gs h1).trans (gkrLayersS_keeps (n + 1) g1 s1 hr)
    · rcases h1 : gkrStepS 2 gs s with _ | ⟨g1, s1⟩
      · simp [h1] at hr
      simp only [h1] at hr
      exact (gkrStepS_keeps 2 gs h1).trans (gkrLayersS_keeps n g1 s1 hr)

theorem gkrS_keeps (d : ℕ) {s : VerifierProgramState}
    {r : (E × List E × List E) × VerifierProgramState} (hr : gkrS d s = some r) : Keeps s r.2 := by
  unfold gkrS at hr
  split at hr
  · simp at hr
  rename_i shared s1 e1
  split at hr
  · simp at hr
  rename_i count s2 e2
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact ((readS_keeps e1).trans (readS_keeps e2)).trans (gkrLayersS_keeps d _ s2 (r := t) ht)

theorem accumulate3_ok (push pull count : List BusBlock) (l1 l2 l3 : BusLayout) (p1 p2 w : List E)
    (beta : E) (point : List E) (t0 t1 t2 : E) (hp : ∀ b ∈ push, BlockOk b)
    (hq : ∀ b ∈ pull, BlockOk b) (hc : ∀ b ∈ count, BlockOk b) :
    FormsOk (81 * (push.length + pull.length + count.length))
      (accumulateSideD (accumulateSideD (accumulateSideD (List.replicate 6 [{}, {}, {}]) 0 push l1
        p1 w beta point t0).1 1 pull l2 p2 w beta point t1).1 2 count l3 [] [1] 0 point t2).1 := by
  have hf0 : FormRowsOk 0 (List.replicate 6 [{}, {}, {}]) := by
    intro row hr
    rw [List.eq_of_mem_replicate hr]
    refine ⟨by simp, fun f hf ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact ⟨le_rfl, fun t ht ↦ by simp at ht⟩
  have f1 := accumulateSideD_ok _ 0 push l1 p1 w beta point t0 0 hf0 hp
  have f2 := accumulateSideD_ok _ 1 pull l2 p2 w beta point t1 _ f1 hq
  have f3 := accumulateSideD_ok _ 2 count l3 [] [1] 0 point t2 _ f2 hc
  intro fs hfs
  obtain ⟨h1, h2⟩ := f3 fs hfs
  exact ⟨h1, fun f hf ↦ ⟨by have := (h2 f hf).1; omega, (h2 f hf).2⟩⟩

/-- **What the bus returns**: the state kept, forms of at most `81` terms per block, a point of at
most `36` coordinates, at most five claims, on the framework's columns, at points of at most `30`
coordinates. -/
theorem busS_spec {layout : Layout} {s : VerifierProgramState} {L : ℕ}
    {r : BusResult × VerifierProgramState} (h : Inv L s) (hl : BusOk layout)
    (hr : busS layout s = some r) :
    Keeps s r.2 ∧
      FormsOk (81 * (layout.push.length + layout.pull.length + layout.count.length)) r.1.forms ∧
      r.1.point.length ≤ 36 ∧ r.1.claims.length ≤ 5 ∧
      ∀ c ∈ r.1.claims, c.column < 5 ∧ c.point.length ≤ 30 := by
  obtain ⟨hm, hb, hpu, hpl, hco, hblocks⟩ := hl
  have hbp : ∀ b ∈ layout.push, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hbq : ∀ b ∈ layout.pull, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hbc : ∀ b ∈ layout.count, BlockOk b := fun b h ↦ hblocks b (by simp [h])
  have hfr : ∀ x ∈ [0, layout.logMemory, layout.logBytecode], x ≤ 30 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hdep := busLayout_depth [0, layout.logMemory, layout.logBytecode] layout.push (by simp) hfr
    hpu (fun b h ↦ (hbp b h).1)
  unfold busS at hr
  split at hr
  rename_i alphas s1 e1
  try dsimp only at hr
  split at hr
  · simp at hr
  rename_i countRoot point treeValues s3 e3
  split at hr
  · simp at hr
  split at hr
  · simp at hr
  rename_i memory s4 e4
  split at hr
  · simp at hr
  rename_i memoryFinal s5 e5
  split at hr
  · simp at hr
  rename_i bytecodeFinal s6 e6
  obtain rfl := Option.some.inj hr
  have k1 : Keeps s s1 := by have := sampleNS_keeps 4 s; rw [e1] at this; exact this
  have k2 := sampleS_keeps s1
  have hp := (gkrS_spec _ ((k1.trans k2) L h).1 e3).2
  refine ⟨((((k1.trans k2).trans (gkrS_keeps _ e3)).trans (readNS_keeps e4)).trans
    (readS_keeps e5)).trans (readS_keeps e6), ?_, ?_, ?_, ?_⟩
  · dsimp only
    exact accumulate3_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbp hbq hbc
  · simp only at hp ⊢; omega
  · have l4 := readNS_length _ _ e4
    simp only [List.length_append, List.length_zipWith, List.length_cons, List.length_nil]
    omega
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl | rfl
    · obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hc
      simp only [List.get_eq_getElem, List.getElem_zipWith, List.length_take]
      refine ⟨?_, by omega⟩
      simp only [List.length_zipWith, List.length_cons, List.length_nil] at hi
      have : i < 3 := by omega
      interval_cases i <;> simp
    · simp only [List.length_take]; omega
    · simp only [List.length_take]; omega

/-! ## The table phase -/

/-- **What a table's terms return**: the claims so far, then one claim per column of each table at
the point's first `height` coordinates. -/
theorem tableTermsS_spec (cp fp point : List E) :
    ∀ (rows : List ((ℕ × ℕ × ℕ) × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim) (s : VerifierProgramState)
      {r : (E × List ColumnClaim) × VerifierProgramState},
      tableTermsS cp fp point rows cursor final claims s = some r →
      Keeps s r.2 ∧ ∃ new, r.1.2 = claims ++ new ∧ new.length = (rows.map (·.1.2.1)).sum ∧
        ∀ c ∈ new, ∃ row ∈ rows, globalColumnBasesD.getD row.1.1 0 ≤ c.column ∧
          c.column < globalColumnBasesD.getD row.1.1 0 + row.1.2.1 ∧ c.point.length ≤ row.2.1
  | [], _, _, claims, s, r, hr => by
    simp only [tableTermsS, Option.some.injEq] at hr
    subst hr
    exact ⟨Keeps.refl s, [], by simp⟩
  | ((opcode, width, nC), height, forms, weight) :: rest, cursor, final, claims, s, r, hr => by
    simp only [tableTermsS] at hr
    rcases h1 : readNS width s with _ | ⟨evaluations, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    obtain ⟨k2, new, e2, l2, m2⟩ := tableTermsS_spec cp fp point rest _ _ _ s1 hr
    have l1 := readNS_length _ _ h1
    simp only at l1
    refine ⟨(readNS_keeps h1).trans k2, (evaluations.zipIdx.map fun x ↦
      (⟨globalColumnBasesD.getD opcode 0 + x.2, point.take height, x.1⟩ : ColumnClaim)) ++ new,
      by rw [e2, List.append_assoc], ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_zipIdx, l1, l2, List.map_cons,
        List.sum_cons]
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨⟨value, column⟩, hm, rfl⟩ := List.mem_map.1 hc
        have := List.snd_lt_of_mem_zipIdx hm
        simp only [l1, Nat.add_zero] at this
        refine ⟨_, List.mem_cons_self, ?_, ?_, ?_⟩
        · simp only; omega
        · simp only; omega
        · simp only [List.length_take]; omega
      · obtain ⟨row, hrow, hrow'⟩ := m2 c hc
        exact ⟨row, List.mem_cons_of_mem _ hrow, hrow'⟩

theorem tablesD_zip_keccak (heights : List ℕ) {α : Type} (X : List α)
    {row : (ℕ × ℕ × ℕ) × ℕ × α} (h : row ∈ tablesD.zip (heights.zip X)) (h5 : row.1.1 = 5) :
    row.2.1 = heights.getD 5 0 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.getElem_zip] at h5 ⊢
  simp only [List.length_zip] at hk
  have hk6 : k < 6 := by have : tablesD.length = 6 := rfl; omega
  have : k = 5 := by
    interval_cases k <;> simp_all [tablesD]
  subst this
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- **What the table phase returns**: the bus's claims, then one claim per table column; a
`KECCAK` output lane's at a point of at most `KECCAK`'s log-height coordinates. -/
theorem tablePhaseS_spec {heights : List ℕ} {bus : BusResult} {s : VerifierProgramState}
    {r : List ColumnClaim × VerifierProgramState} (hr : tablePhaseS heights bus s = some r) :
    Keeps s r.2 ∧ r.1.length ≤ bus.claims.length + 159 ∧
      ∀ c ∈ r.1, c ∈ bus.claims ∨ (c.column < 165 ∧
        (113 ≤ c.column → c.point.length ≤ heights.getD 5 0)) := by
  unfold tablePhaseS at hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  unfold tableSumcheckS at ht
  split at ht
  · simp at ht
  rename_i challenges claim s1 e1
  try dsimp only at ht
  split at ht
  · simp at ht
  rename_i final claims s2 e2
  split at ht
  · obtain rfl := Option.some.inj ht
    obtain ⟨k2, new, n2, l2, m2⟩ := tableTermsS_spec _ _ _ _ 0 0 [] _ e2
    simp only [List.nil_append] at n2
    have hsum : ∀ (Y : List (ℕ × List Form × E)),
        ((tablesD.zip Y).map (·.1.2.1)).sum ≤ 159 := by
      intro Y
      have key : ∀ (T : List (ℕ × ℕ × ℕ)) (Y : List (ℕ × List Form × E)),
          ((T.zip Y).map (·.1.2.1)).sum ≤ (T.map (·.2.1)).sum := by
        intro T
        induction T with
        | nil => intro Y; simp
        | cons t T ih =>
          intro Y
          cases Y with
          | nil => simp
          | cons y Y => simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; have := ih Y; omega
      exact (key tablesD Y).trans (by decide)
    refine ⟨((sampleS_keeps s).trans (sumcheckS_keeps _ _ _ _ e1)).trans k2, ?_, ?_⟩
    · simp only [List.length_append, n2, l2]; have := hsum (heights.zip (bus.forms.zip (tableWeights heights bus.point challenges.reverse))); omega
    · intro c hc
      simp only [n2] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact Or.inl hc
      · right
        obtain ⟨row, hrow, b1, b2, b3⟩ := m2 c hc
        have ht := List.of_mem_zip hrow
        have hd : ∀ t ∈ tablesD, globalColumnBasesD.getD t.1 0 + t.2.1 ≤ 165 ∧
            (globalColumnBasesD.getD t.1 0 + t.2.1 > 113 → t.1 = 5) := by decide
        obtain ⟨d1, d2⟩ := hd _ ht.1
        refine ⟨by omega, fun h113 ↦ ?_⟩
        rw [← tablesD_zip_keccak heights _ hrow (d2 (by omega))]
        exact b3
  · simp at ht


/-! ## The layout -/

theorem tableBus_counts : (tableBusD.map (·.2.1.push.length)).sum ≤ 57 ∧
    (tableBusD.map (·.2.1.pull.length)).sum ≤ 57 ∧ (tableBusD.map (·.2.2.length)).sum ≤ 57 := by
  decide +kernel

theorem tableBus_ok : ∀ y ∈ tableBusD, y.1 < 6 ∧ (∀ c ∈ y.2.1.push ++ y.2.1.pull, c.length ≤ 16 ∧
    ∀ f ∈ c, f.terms.length ≤ 5 ∧ ∀ t ∈ f.terms, t.1.length ≤ 2 ∧ ∀ i ∈ t.1, i < 2 ^ 64) ∧
    ∀ l ∈ y.2.2, l < 2 ^ 64 := by
  decide +kernel

theorem sum_zip_le {α β : Type} (G : α × β → ℕ) (g : α → ℕ) (hG : ∀ p, G p = g p.1) :
    ∀ (l : List α) (m : List β), ((l.zip m).map G).sum ≤ (l.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: m => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hG]
    have := sum_zip_le G g hG l m
    omega

/-- **The bus blocks of tables of log-heights at most `30` and at most `2^30` rows**: at most `57`
a side, each block within the bus's bounds. -/
theorem busBlocksD_ok (heights rows : List ℕ) (hh : ∀ x ∈ heights, x ≤ 30)
    (hr : ∀ x ∈ rows, x ≤ 2 ^ 30) :
    (busBlocksD heights rows).1.length ≤ 57 ∧ (busBlocksD heights rows).2.1.length ≤ 57 ∧
      (busBlocksD heights rows).2.2.length ≤ 57 ∧
      ∀ b ∈ (busBlocksD heights rows).1 ++ (busBlocksD heights rows).2.1 ++
        (busBlocksD heights rows).2.2, BlockOk b := by
  obtain ⟨n1, n2, n3⟩ := tableBus_counts
  unfold busBlocksD
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_flatMap]
    refine le_trans (sum_zip_le _ (fun y ↦ y.2.1.push.length) ?_ _ _) n1
    rintro ⟨⟨o, f, cs⟩, h, n⟩; simp
  · rw [List.length_flatMap]
    refine le_trans (sum_zip_le _ (fun y ↦ y.2.1.pull.length) ?_ _ _) n2
    rintro ⟨⟨o, f, cs⟩, h, n⟩; simp
  · rw [List.length_flatMap]
    refine le_trans (sum_zip_le _ (fun y ↦ y.2.2.length) ?_ _ _) n3
    rintro ⟨⟨o, f, cs⟩, h, n⟩; simp
  · intro b hb
    simp only [List.mem_append, List.mem_flatMap] at hb
    rcases hb with (⟨⟨⟨o, f, cs⟩, h, n⟩, hp, hb⟩ | ⟨⟨⟨o, f, cs⟩, h, n⟩, hp, hb⟩) |
        ⟨⟨⟨o, f, cs⟩, h, n⟩, hp, hb⟩
    all_goals
      have hz := List.of_mem_zip hp
      have hz2 := List.of_mem_zip hz.2
      obtain ⟨o6, hc, hl⟩ := tableBus_ok _ hz.1
      have hh' := hh h hz2.1
      have hr' := hr n hz2.2
      simp only [List.mem_map] at hb
      obtain ⟨c, hc', rfl⟩ := hb
    · obtain ⟨c1, c2⟩ := hc c (List.mem_append_left _ hc')
      exact ⟨hh', show n < 2 ^ 64 by omega, o6, c1, fun f hf ↦ ⟨(c2 f hf).1, (c2 f hf).2⟩⟩
    · obtain ⟨c1, c2⟩ := hc c (List.mem_append_right _ hc')
      exact ⟨hh', show n < 2 ^ 64 by omega, o6, c1, fun f hf ↦ ⟨(c2 f hf).1, (c2 f hf).2⟩⟩
    · have := hl c hc'
      refine ⟨hh', show n < 2 ^ 64 by omega, o6, by simp, fun f hf ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      refine ⟨by simp [Form.col], fun t ht ↦ ?_⟩
      simp only [Form.col, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact ⟨by simp, fun i hi ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega⟩


/-- **The placements of at most `200` columns of log-sizes at most `40`**: indices below `2^64`,
at most `40` variables. -/
theorem placementsOf_ok (kappas : List ℕ) (hn : kappas.length ≤ 200) (hk : ∀ x ∈ kappas, x ≤ 40) :
    ∀ o ∈ (placementsOf kappas).1, ∀ pl ∈ o, pl.index < 2 ^ 64 ∧ pl.variableCount ≤ 40 := by
  unfold placementsOf
  dsimp only
  have hs := stackOffsets_bounds
    (((List.range kappas.length).filter fun c ↦
      (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns).map (kappas.getD · 0))
    (by simp only [List.length_map]; exact (List.length_filter_le _ _).trans (by simp [hn]))
    (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      rw [List.getD_eq_getElem?_getD]
      cases h : kappas[c]? with
      | none => simp
      | some v => exact hk v (List.mem_of_getElem? h))
  intro o ho pl hpl
  obtain ⟨⟨kappa, column⟩, hm, rfl⟩ := List.mem_map.1 ho
  have hkap : kappa ≤ 40 := by
    obtain ⟨hi, he⟩ := List.mem_zipIdx' hm
    exact he ▸ hk _ (List.getElem_mem hi)
  have hoff : ∀ c, ((stackOffsets (((List.range kappas.length).filter fun c ↦
      (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns).map (kappas.getD · 0))).1.getD c 0) < 2 ^ 63 := by
    intro c
    rw [List.getD_eq_getElem?_getD]
    cases h : (stackOffsets _).1[c]? with
    | none => simp
    | some v => exact hs.1 v (List.mem_of_getElem? h)
  dsimp only at hpl
  split at hpl
  · rename_i slot hslot
    simp only [Option.mem_def, Option.some.injEq] at hpl
    subst hpl
    have h1 := keccakSlot_lt hslot
    have h2 : 2 ^ kappa ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hkap
    have h3 := hoff (List.idxOf qkeccak ((List.range kappas.length).filter fun c ↦
      (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns))
    refine ⟨?_, hkap⟩
    have : slot * 2 ^ kappa ≤ 64 * 2 ^ 40 := Nat.mul_le_mul (by omega) h2
    simp only
    omega
  · split at hpl
    · simp at hpl
    · simp only [Option.mem_def, Option.some.injEq] at hpl
      subst hpl
      have h3 := hoff (List.idxOf column ((List.range kappas.length).filter fun c ↦
        (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns))
      exact ⟨by simp only; omega, hkap⟩


/-- **What the front needs of a layout**: the bytecode it was built from, the bus's bounds, at
most six tables of log-heights at most `30`, placements of indices below `2^64` and at most `40`
variables, a stack of log-size at most `30`. -/
def LayoutOk (bytecode : List K) (layout : Layout) : Prop :=
  layout.bytecode = bytecode ∧ BusOk layout ∧ layout.tableLogHeights.length ≤ 6 ∧
    (∀ x ∈ layout.tableLogHeights, x ≤ 30) ∧
    (∀ c, (layout.placement c).index < 2 ^ 64 ∧ (layout.placement c).variableCount ≤ 40) ∧
    layout.stackLog ≤ 30

theorem placement_ok {layout : Layout}
    (h : ∀ o ∈ layout.placements, ∀ pl ∈ o, pl.index < 2 ^ 64 ∧ pl.variableCount ≤ 40) (c : ℕ) :
    (layout.placement c).index < 2 ^ 64 ∧ (layout.placement c).variableCount ≤ 40 := by
  unfold Layout.placement
  rw [List.getD_eq_getElem?_getD]
  cases ho : layout.placements[c]? with
  | none => exact ⟨by decide, by decide⟩
  | some o =>
    cases o with
    | none => exact ⟨by decide, by decide⟩
    | some pl => exact h _ (List.mem_of_getElem? ho) pl rfl

theorem buildLayout_ok {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode logMemory tableRows = some layout) (hs : layout.stackLog ≤ 30) :
    LayoutOk bytecode layout := by
  unfold buildLayout at h
  split at h
  · simp at h
  rename_i logLength hlog
  split_ifs at h with hc
  obtain ⟨-, hm1, hm2, hrows, hb, hlen⟩ := hc
  have hr : ∀ x ∈ tableRows, x ≤ 2 ^ 30 := fun x hx ↦ by
    have := List.all_eq_true.1 hrows x hx; simpa using this
  obtain ⟨hl6, hh⟩ := heights_facts tableRows hr
  obtain rfl := Option.some.inj h
  obtain ⟨b1, b2, b3, b4⟩ := busBlocksD_ok _ _ hh hr
  rw [busBlocksD_eq] at b1 b2 b3 b4
  unfold busBlocks at b1 b2 b3 b4
  dsimp only at b1 b2 b3 b4
  have hgd : ∀ i, (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
      tableLogFloors).getD i 0 ≤ 30 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
      tableLogFloors)[i]? with
    | none => simp
    | some v => exact hh v (List.mem_of_getElem? h)
  obtain ⟨k1, k2⟩ := columnKappas_facts logMemory (logLength - busBits)
    (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors) hm2
    (by omega) hgd
  exact ⟨rfl, ⟨hm2, by omega, b1, b2, b3, b4⟩, hl6, hh,
    placement_ok (placementsOf_ok _ (by omega) k2), hs⟩

/-- **What the announced sizes return**: the state kept, a layout the front can run on, a rate
between `1` and `4`. -/
theorem readSizesS_spec {bytecode : List K} {s : VerifierProgramState}
    {r : (Layout × ℕ) × VerifierProgramState} (hr : readSizesS bytecode s = some r) :
    Keeps s r.2 ∧ LayoutOk bytecode r.1.1 ∧ 1 ≤ r.1.2 ∧ r.1.2 ≤ 4 := by
  unfold readSizesS at hr
  split at hr
  · simp at hr
  rename_i announced s1 e1
  split_ifs at hr with h1
  dsimp only at hr
  split_ifs at hr with h2
  split at hr
  · simp at hr
  rename_i layout e2
  split_ifs at hr with h3
  obtain rfl := Option.some.inj hr
  exact ⟨readNS_keeps e1, buildLayout_ok e2 (by simpa [Whir.maxLogStack] using h3.2), h2.1, h2.2⟩


/-! ## The front's prices -/

variable (P : MachineProgram)

/-- **A point on the stack** (`Placement.stackPoint`): a placement of an index below `2^64` and at
most `64` variables. -/
theorem stackPointC_cost
    (hP : Includes P Auto.LeanVM.Protocol.Verifier.Placement.stackPoint.c1479.costDeps)
    (pl : Placement) (point : List E) (stackLog : ℕ) (hi : pl.index < 2 ^ 64)
    (hv : pl.variableCount ≤ 64) (hs : stackLog < 2 ^ 63) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Placement.stackPoint.c1479.costIdx
        [encodeValue pl, encodeValue point, encodeValue stackLog] ≤
      11 * point.length + 60 * stackLog + 40 := by
  rw [Auto.LeanVM.Protocol.Verifier.Placement.stackPoint.c1479.costEq P hP, limbs_of_lt hi,
    limbs_of_lt (by omega : pl.variableCount < 2 ^ 64), limbs_of_lt (by omega : stackLog < 2 ^ 64)]
  have h1 := selectorPointC_cost P (by includes) (pl.index >>> pl.variableCount)
    (stackLog - pl.variableCount) (lt_of_le_of_lt (Nat.shiftRight_le _ _) hi) (by omega)
  have h2 := append_cost P (by includes) point
    (selectorPoint (pl.index >>> pl.variableCount) (stackLog - pl.variableCount))
  simp only [max_self]
  omega

/-- **A column claim on the stack** (`columnD`). -/
theorem columnDC_cost (hP : Includes P columnDC.costDeps) (layout : Layout) (c : ColumnClaim)
    (hl : ∀ c, (layout.placement c).index < 2 ^ 64 ∧ (layout.placement c).variableCount ≤ 40)
    (hs : layout.stackLog ≤ 30) (hc : c.column < 2 ^ 64) :
    machineCost P columnDC.costIdx [encodeValue layout, encodeValue c] ≤
      15 * c.column + 11 * c.point.length + 60 * layout.stackLog + 80 := by
  rw [columnDC.costEq P hP]
  have h1 := getD_cost_idx P (by includes) layout.placements c.column none hc
  have h2 := stackPointC_cost P (by includes) (layout.placement c.column) c.point layout.stackLog
    (hl c.column).1 (by have := (hl c.column).2; omega) (by omega)
  have h3 : (Option.casesOn (layout.placements.getD c.column none) 5 fun _ ↦ 2 : ℕ) ≤ 5 := by
    cases layout.placements.getD c.column none <;> simp
  omega

/-- **Claims the front puts on the stack**: on columns below `165`, at points of at most `40`
coordinates. -/
def ClaimsOk (claims : List ColumnClaim) : Prop :=
  ∀ c ∈ claims, c.column < 165 ∧ c.point.length ≤ 40

/-- **The front after the Keccak phase**, at most `N` claims. -/
def afterKeccakPrice (N : ℕ) : ℕ := ringSwitchPrice + sampleSPrice + 5000 * N + 1000

theorem afterKeccakSC_cost (hP : Includes P afterKeccakSC.costDeps) (layout : Layout) (R : ℕ)
    (claims : List ColumnClaim) (point slices : List E) (s : VerifierProgramState) {L N : ℕ}
    (h : Inv L s) (hl : ∀ c, (layout.placement c).index < 2 ^ 64 ∧
      (layout.placement c).variableCount ≤ 40)
    (hs : layout.stackLog ≤ 30) (hsl : slices.length ≤ 64) (hc : ClaimsOk claims)
    (hN : claims.length ≤ N) :
    machineCost P afterKeccakSC.costIdx [encodeValue layout, encodeValue R, encodeValue claims,
      encodeValue point, encodeValue slices, encodeValue s] ≤ afterKeccakPrice N := by
  rw [afterKeccakSC.costEq P hP]
  have c1 := ringSwitchSC_cost P (by includes) slices s h hsl
  have i1 : Inv L (ringSwitchS slices s).2 := (sampleNS_inv 6 h).1
  generalize ringSwitchS slices s = rs at i1 ⊢
  rcases rs with ⟨⟨target, coefficients⟩, s1⟩
  have c2 := sampleSC_cost P (by includes) s1 i1.1
  have c3 := getD_cost_idx P (by includes) layout.placements qkeccak none (by decide)
  have hq : qkeccak ≤ 10 := by decide
  have c4 := map_cost P (by includes) (columnD layout)
    (.closure afterKeccakSC.lam0.costIdx [encodeValue layout])
    (fun c ↦ RunsApp.of_spec (afterKeccakSC.lam0.costSpec P (by includes) layout c)) 4900 claims
    (fun c hc' ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [afterKeccakSC.lam0.costEq P (by includes)]
      have := columnDC_cost P (by includes) layout c hl hs (by have := (hc c hc').1; omega)
      have := hc c hc'
      simp only [List.length_cons, List.length_nil]
      omega)
  generalize sampleS s1 = ss
  rcases ss with ⟨ρ, s2⟩
  unfold afterKeccakPrice
  have : (4900 + 13) * claims.length ≤ 5000 * N := by nlinarith
  generalize layout.placements.getD qkeccak none = o
  cases o <;> simp only <;> omega


/-! ## The Keccak phase -/

theorem packRoundsS_keeps : ∀ (rs : List E) (value scale : E) (s : VerifierProgramState)
    {r : (E × E × List E) × VerifierProgramState}, packRoundsS rs value scale s = some r →
    Keeps s r.2
  | [], _, _, s, r, hr => by
    simp only [packRoundsS, Option.some.injEq] at hr; subst hr; exact Keeps.refl s
  | x :: rs, value, scale, s, r, hr => by
    simp only [packRoundsS] at hr
    rcases h1 : roundEqS 3 value x s with _ | ⟨message, s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ((roundEqS_keeps h1).trans (sampleS_keeps s1)).trans
      (packRoundsS_keeps rs _ _ _ (r := t) ht)

theorem keccakLayerS_keeps (logSteps step : ℕ) (claim : KeccakClaim) {s : VerifierProgramState}
    {r : KeccakClaim × VerifierProgramState} (hr : keccakLayerS logSteps step claim s = some r) :
    Keeps s r.2 := by
  unfold keccakLayerS at hr
  split at hr
  · simp at hr
  rename_i product s1 e1
  try dsimp only at hr
  split_ifs at hr
  split at hr
  · simp at hr
  rename_i value scale point s3 e3
  split at hr
  · simp at hr
  rename_i localPoint value' s4 e4
  split at hr
  · simp at hr
  rename_i t s5 e5
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  exact (((((readNS_keeps e1).trans (sampleS_keeps s1)).trans (packRoundsS_keeps _ _ _ _ e3)).trans
    (sumcheckS_keeps _ _ _ _ e4)).trans (readNS_keeps e5)).trans (sampleS_keeps s5)

theorem keccakLayersS_keeps (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim)
    (s : VerifierProgramState) {r : KeccakClaim × VerifierProgramState},
    keccakLayersS logSteps steps claim s = some r → Keeps s r.2
  | [], _, s, r, hr => by
    simp only [keccakLayersS, Option.some.injEq] at hr; subst hr; exact Keeps.refl s
  | step :: steps, claim, s, r, hr => by
    simp only [keccakLayersS] at hr
    rcases h1 : keccakLayerS logSteps step claim s with _ | ⟨claim', s1⟩
    · simp [h1] at hr
    simp only [h1] at hr
    exact (keccakLayerS_keeps logSteps step claim h1).trans (keccakLayersS_keeps logSteps steps _ _ hr)

theorem keccakOpenS_spec {logSteps : ℕ} {claim : KeccakClaim} {first count : ℕ} {value : E}
    {s : VerifierProgramState} {L : ℕ} (h : Inv L s)
    {r : (List E × List E × E) × VerifierProgramState}
    (hr : keccakOpenS logSteps claim first count value s = some r) :
    Keeps s r.2 ∧ r.1.1.length = 6 := by
  unfold keccakOpenS at hr
  split at hr
  · simp at hr
  rename_i slot value' s1 e1
  obtain rfl := Option.some.inj hr
  exact ⟨sumcheckS_keeps _ _ _ _ e1, by simpa using (sumcheckS_spec _ _ _ _ h e1).2⟩

/-- **What the Keccak reduction returns**: the state kept, one claim on the table's first column at
a point of the instance's coordinates and six more, `64` slices. -/
theorem verifyKeccakS_spec {logSteps : ℕ} {inst output : List E} {s : VerifierProgramState}
    {L : ℕ} (h : Inv L s)
    {r : (List ColumnClaim × List E × List E) × VerifierProgramState}
    (hr : verifyKeccakS logSteps inst output s = some r) :
    Keeps s r.2 ∧ r.1.2.2.length = 64 ∧ ∃ c, r.1.1 = [c] ∧ c.column = 5 ∧
      c.point.length = inst.length + 6 := by
  unfold verifyKeccakS at hr
  try dsimp only at hr
  split at hr
  · simp at hr
  rename_i committed s3 e3
  split at hr
  · simp at hr
  rename_i claim s4 e4
  split at hr
  · simp at hr
  rename_i slot weights value s5 e5
  split at hr
  · simp at hr
  rename_i word s6 e6
  split_ifs at hr
  split at hr
  · simp at hr
  rename_i low value2 s7 e7
  split at hr
  · simp at hr
  rename_i slot2 weights2 value3 s8 e8
  split at hr
  · simp at hr
  rename_i slices s9 e9
  split_ifs at hr
  obtain rfl := Option.some.inj hr
  have k0 : Keeps s (sampleNS 5 (sampleNS 1 s).2).2 :=
    (sampleNS_keeps 1 s).trans (sampleNS_keeps 5 _)
  have k4 := ((k0.trans (readS_keeps e3)).trans (keccakLayersS_keeps _ _ _ _ e4))
  obtain ⟨k5, l5⟩ := keccakOpenS_spec (k4 L h).1 e5
  have k6 := (k4.trans k5).trans (readS_keeps e6)
  have k7 := k6.trans (sumcheckS_keeps _ _ _ _ e7)
  obtain ⟨k8, -⟩ := keccakOpenS_spec (k7 L h).1 e8
  refine ⟨(k7.trans k8).trans (readNS_keeps e9), readNS_length _ _ e9, _, rfl, rfl, ?_⟩
  simp only [List.length_append, List.length_take, List.length_drop, l5]
  omega

/-- **What the Keccak phase returns**: the state kept, the claims other than the `KECCAK` output
lanes' and the reduction's claim, `64` slices. -/
theorem keccakPhaseS_spec {logSteps : ℕ} {claims : List ColumnClaim} {s : VerifierProgramState}
    {L : ℕ} (h : Inv L s) {r : (List ColumnClaim × List E × List E) × VerifierProgramState}
    (hr : keccakPhaseS logSteps claims s = some r) :
    Keeps s r.2 ∧ r.1.2.2.length = 64 ∧ r.1.1.length ≤ claims.length + 1 ∧
      ∀ c ∈ r.1.1, c ∈ claims ∨ (c.column = 5 ∧ ∃ d ∈ claims, d.column ∈ keccakOutputColumnsD ∧
        c.point.length = d.point.length + 6) := by
  unfold keccakPhaseS at hr
  try dsimp only at hr
  split_ifs at hr with hl
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨k, l, c, e, c5, cp⟩ := verifyKeccakS_spec h ht
  have hne : claims.filter (fun c ↦ c.column ∈ keccakOutputColumnsD) ≠ [] := by
    intro h0
    have := hl.1
    rw [h0] at this
    simp [keccakOutputColumnsD] at this
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hne
  have hd' : d ∈ claims.filter (fun c ↦ c.column ∈ keccakOutputColumnsD) := by
    rw [hd]; exact List.mem_cons_self
  refine ⟨k, l, ?_, ?_⟩
  · simp only [e, List.length_append, List.length_cons, List.length_nil]
    have := List.length_filter_le (fun c ↦ decide (c.column ∉ keccakOutputColumnsD)) claims
    omega
  · intro x hx
    simp only [e] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl (List.mem_of_mem_filter hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      refine Or.inr ⟨c5, d, List.mem_of_mem_filter hd', by simpa using (List.mem_filter.1 hd').2, ?_⟩
      rw [cp, hd]
      rfl

end

end Recursion.NodeExtractor

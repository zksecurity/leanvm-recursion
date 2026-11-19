/-
  Recursion.Count.Verifier.PhasesPace

  The counted phases before the Keccak reduction pay for their computation.
-/

module

public import Recursion.Count.Verifier.Phases
public import Recursion.Count.Verifier.Shape
public import LeanVM.Wire.HonestShape

/-!
# The phases before the Keccak reduction, paced

Each phase pays for its computation from its events, on the shapes the verifier's layout bounds
(`LayoutShape`): the announced sizes, the stack's commitment, the bus phase (its leaves accumulated
on forms of at most `3082` weighed terms), the table sumcheck and the public input.
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

/-- **The announced sizes**: a layout of the verifier's shape, the stack within the window, a rate
in `1..4`. -/
theorem pays_readAnnouncedSizesC {bytecode : List K} (hb : bytecode.length ≤ 2 ^ 35) :
    Pays 0 0 (readAnnouncedSizesC bytecode) fun a ↦ LayoutShape a.1 ∧
      Whir.minLogStack ≤ a.1.stackLog ∧ a.1.stackLog ≤ Whir.maxLogStack ∧ 1 ≤ a.2 ∧ a.2 ≤ 4 := by
  intro c
  rw [readAnnouncedSizesC]
  simp only [bind_eq]
  refine Paced.bind ((Pays.readScalars_pos (n := 2 + tables.length) (by omega)).at_
    (Nat.zero_le _)) fun ann d ⟨hann, hd⟩ ↦ ?_
  have h6 : tables.length = 6 := tables_length
  cexec
  simp only [buildLayoutPrice]
  refine ⟨by parith, fun _ ↦ ⟨by parith, fun hR ↦ ⟨by parith, by parith, fun a hl ↦ ⟨by parith,
    fun hs ↦ ⟨⟨buildLayout_shape hl, hs.1, hs.2, hR.1, hR.2⟩, by parith⟩⟩⟩⟩⟩

/-- **The stack's commitment** at an admissible stack and rate. -/
theorem pays_commitStackC (logN logInvRate : ℕ) :
    Pays 1081 0 (commitStackC logN logInvRate) fun _ ↦ True := by
  intro c
  rw [commitStackC]
  cexec
  refine ⟨by omega, ⟨by omega, fun config hc ↦ ?_⟩⟩
  rcases config with _ | ⟨level, rest⟩
  · trivial
  · have hw := (LeanVM.Wire.ladder_wire logN logInvRate _ hc).2.2
    have hw' : 2 ^ level.fold ≤ 64 := by
      simp only [LeanVM.Wire.stackWired, wireMaxLeafWords] at hw
      exact of_decide_eq_true hw
    simp only [levelShape]
    cexec
    exact ⟨by omega, by omega, trivial, by parith⟩

theorem busLayoutPrice_le {n : ℕ} (h : n ≤ 1250) : busLayoutPrice n ≤ 78502450 := by
  unfold busLayoutPrice
  have : (n + 3) ^ 2 ≤ 1253 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem accPrice_le {forms : List (List Form)} {blocks : List BusBlock} {point : List E}
    {B S F P : ℕ} (hb : blocks.length ≤ B) (hs : blocksSize blocks ≤ S) (hf : formsSize forms ≤ F)
    (hp : point.length ≤ P) :
    accPrice forms blocks point ≤ (B + 1) * (20 * P + 2000) + (S + 1) * (F + 3 * S + 100) := by
  unfold accPrice
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))

theorem LayoutShape.bounds {layout : Layout} (h : LayoutShape layout) : LayoutBounds layout := by
  obtain ⟨rs, hrs, he⟩ := h.blocks
  exact ⟨h.logMemory_le, h.logBytecode_le, h.heights_length, h.heights_le,
    ⟨rs, hrs, (congrArg Prod.fst he).trans rfl⟩⟩

theorem LayoutShape.push_size {layout : Layout} (h : LayoutShape layout) :
    blocksSize layout.push ≤ 1247 := by
  obtain ⟨rs, -, he⟩ := h.blocks
  rw [show layout.push = (busBlocks layout.tableLogHeights rs).1 from congrArg Prod.fst he]
  exact blocksSize_push_le _ _

theorem LayoutShape.pull_size {layout : Layout} (h : LayoutShape layout) :
    blocksSize layout.pull ≤ 1199 := by
  obtain ⟨rs, -, he⟩ := h.blocks
  rw [show layout.pull = (busBlocks layout.tableLogHeights rs).2.1 from
    congrArg (·.2.1) he]
  exact blocksSize_pull_le _ _

theorem LayoutShape.count_size {layout : Layout} (h : LayoutShape layout) :
    blocksSize layout.count ≤ 636 := by
  obtain ⟨rs, -, he⟩ := h.blocks
  rw [show layout.count = (busBlocks layout.tableLogHeights rs).2.2 from
    congrArg (·.2.2) he]
  exact blocksSize_count_le _ _

theorem formsSize_forms0 : formsSize (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) = 0 := rfl

/-- What the bus phase returns: its point within `36` coordinates, forms of at most `3082`
weighed terms, one per table, five claims within `30` coordinates. -/
structure BusShape (bus : BusResult) : Prop where
  point_le : bus.point.length ≤ 36
  forms_le : formsSize bus.forms ≤ 3082
  forms_length : bus.forms.length = 6
  rows_length : ∀ row ∈ bus.forms, row.length = 3
  claims_length : bus.claims.length = 5
  claims_point : ∀ c ∈ bus.claims, c.point.length ≤ 30

/-- **The bus phase** on a layout of the verifier's shape. -/
theorem pays_verifyBusBalanceC {layout : Layout} (hl : LayoutShape layout) :
    Pays (2 ^ 28) 0 (verifyBusBalanceC layout) BusShape := by
  have hpush := hl.push_size
  have hpull := hl.pull_size
  have hcount := hl.count_size
  have h1 := busLayoutPrice_le (n := layout.push.length)
    ((length_le_blocksSize _).trans (by omega))
  have h2 := busLayoutPrice_le (n := layout.pull.length)
    ((length_le_blocksSize _).trans (by omega))
  have h3 := busLayoutPrice_le (n := layout.count.length)
    ((length_le_blocksSize _).trans (by omega))
  have hdepth := pushDepth_le hl.bounds
  have hbc := hl.bytecode_le
  have hlm := hl.logMemory_le
  have hlb := hl.logBytecode_le
  intro c
  rw [verifyBusBalanceC]
  cexec
  refine ⟨by parith, by parith, by parith, Paced.bind ((Pays.sampleChallenges_pos (n := busBits)
    (by decide)).at_ (Nat.zero_le _)) fun alphas d ⟨ha, hd⟩ ↦ ?_⟩
  have ha4 : alphas.length = 4 := ha
  cexec
  refine ⟨by rw [ha4]; parith, fun beta ↦ Paced.bind (((pays_verifyGkrGrandProductsC
    (depth := (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
    (by omega)).frame 2).at_ (by parith)) fun r d1 ⟨hr, hd1⟩ ↦ ?_⟩
  obtain ⟨countRoot, point, treeValues⟩ := r
  obtain ⟨hpt, -⟩ := hr
  simp only at hpt
  cexec
  refine ⟨by parith, fun _ ↦ Paced.bind ((Pays.readScalars_pos (n := 3) (by omega)).at_
    (Nat.zero_le _)) fun memory d2 ⟨hm, hd2⟩ ↦ ?_⟩
  simp only [computedBytecodeValueC]
  cexec
  intro mf bf
  have hp36 : point.length ≤ 36 := hpt.trans hdepth
  set fp0 := fingerprints (eqKernel alphas) memory (point.take layout.logMemory)
    (point.take layout.logBytecode)
    (multilinearEval (layout.bytecode.map ofK) (point.take layout.logBytecode ++ alphas)) with hfp0
  set A1 := accumulateSide (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) 0 layout.push
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push) (fp0 (gpow 0) 1 1)
    (eqKernel alphas) beta point (treeValues.getD 0 0) with hA1
  set A2 := accumulateSide A1.1 1 layout.pull
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull)
    (fp0 (gpow (2 ^ layout.logBytecode - 1)) mf bf) (eqKernel alphas) beta point
    (treeValues.getD 1 0) with hA2
  set A3 := accumulateSide A2.1 2 layout.count (busLayout [] layout.count) [] [1] 0 point
    (treeValues.getD 2 0) with hA3
  have hf1 : formsSize A1.1 ≤ 1247 := (formsSize_accumulateSide _ _ _ _ _ _ _ _ _).trans
    (by rw [formsSize_forms0]; omega)
  have hf2 : formsSize A2.1 ≤ 2446 := (formsSize_accumulateSide _ _ _ _ _ _ _ _ _).trans
    (by omega)
  have hf3 : formsSize A3.1 ≤ 3082 := (formsSize_accumulateSide _ _ _ _ _ _ _ _ _).trans
    (by omega)
  have hc1 := accPrice_le (forms := tables.map fun _ ↦ ([{}, {}, {}] : List Form))
    (blocks := layout.push) (point := point) ((length_le_blocksSize _).trans hpush) hpush
    (le_of_eq formsSize_forms0) hp36
  have hc2 := accPrice_le (forms := A1.1) (blocks := layout.pull) (point := point)
    ((length_le_blocksSize _).trans hpull) hpull hf1 hp36
  have hc3 := accPrice_le (forms := A2.1) (blocks := layout.count) (point := point)
    ((length_le_blocksSize _).trans hcount) hcount hf2 hp36
  have hfp : fpPrice point ≤ 920 := by unfold fpPrice; omega
  have hlen : (point.take layout.logBytecode ++ alphas).length ≤ 40 := by
    simp only [List.length_append, List.length_take]; omega
  have hsh : BusShape ⟨(List.zipWith (fun column value ↦ (⟨column, point.take layout.logMemory,
      value⟩ : ColumnClaim)) [memory0, memory1, memory2] memory) ++
      [⟨memoryFinalCounters, point.take layout.logMemory, mf⟩, ⟨bytecodeFinalCounters,
        point.take layout.logBytecode, bf⟩], point, A3.1, [A1.2, A2.2, A3.2]⟩ := by
    refine ⟨hp36, hf3, ?_, ?_, ?_, ?_⟩
    · simp only [hA3, Claims.accumulateSide_length, hA2, hA1, List.length_map, tables_length]
    · have r1 : ∀ row ∈ A1.1, row.length = 3 := rows_accumulateSide
        (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) 0 layout.push
        (busLayout [0, layout.logMemory, layout.logBytecode] layout.push) (fp0 (gpow 0) 1 1)
        (eqKernel alphas) beta point (treeValues.getD 0 0) (by simp)
      have r2 : ∀ row ∈ A2.1, row.length = 3 := rows_accumulateSide A1.1 1 layout.pull
        (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull)
        (fp0 (gpow (2 ^ layout.logBytecode - 1)) mf bf) (eqKernel alphas) beta point
        (treeValues.getD 1 0) r1
      exact rows_accumulateSide A2.1 2 layout.count (busLayout [] layout.count) [] [1] 0 point
        (treeValues.getD 2 0) r2
    · obtain ⟨m0, m1, m2, rfl⟩ : ∃ m0 m1 m2, memory = [m0, m1, m2] := by
        match memory, hm with
        | [m0, m1, m2], _ => exact ⟨m0, m1, m2, rfl⟩
      rfl
    · intro cl hcl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with hcl | rfl | rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
        simp only [List.getElem_zipWith, List.length_take]
        omega
      · simp only [List.length_take]; omega
      · simp only [List.length_take]; omega
  have hD : c + gapMax + gapMax + gapMax ≤ d2 + 2 ^ 28 + 100 := by
    rw [ha4] at hd1; parith
  clear * - hD hc1 hc2 hc3 hfp hlen hbc hp36 hf1 hf2 hf3 hpush hpull hcount hsh
  refine ⟨by parith, by parith, by parith, by parith, by parith, by parith, by parith, hsh,
    by parith⟩

/-! ## The table sumcheck -/

theorem sum_mul_add_le {α : Type} (g : α → ℕ) (k : ℕ) : ∀ l : List α,
    (l.map fun f ↦ g f * k + 2).sum ≤ k * (l.map g).sum + 2 * l.length
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sum_mul_add_le g k l
    rw [Nat.mul_comm (g a) k, Nat.mul_add]
    omega

/-- A row of the table sumcheck: a table, its height, its three forms of at most `3082` weighed
terms. -/
def RowOK (r : Table × ℕ × List Form × E) : Prop :=
  r.1 ∈ tables ∧ (r.2.2.1.map termsWeight).sum ≤ 3082 ∧ r.2.2.1.length ≤ 3

/-- **A table's terms** per row, its claims appended. -/
theorem pays_tableTermsClaimsC (cP fP point : List E) (hp : point.length ≤ 36) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim), (∀ r ∈ rows, RowOK r) →
      cursor + (rows.map (·.1.nConstraints)).sum ≤ 12 →
      claims.length + (rows.map (·.1.width)).sum ≤ 200 → (∀ c ∈ claims, c.point.length ≤ 36) →
      Pays 0 0 (tableTermsClaimsC cP fP point rows cursor final claims)
        fun r ↦ r.2.length ≤ 200 ∧ ∀ c ∈ r.2, c.point.length ≤ 36
  | [], _, _, claims, _, _, hcl, hpt => (Pays.ret (Q := fun r : E × List ColumnClaim ↦
      r.2.length ≤ 200 ∧ ∀ c ∈ r.2, c.point.length ≤ 36) ⟨by simpa using hcl, hpt⟩).weaken
      le_rfl le_rfl fun _ h ↦ h
  | (table, height, forms, weight) :: rest, cursor, final, claims, hrows, hcur, hcl, hpt => by
    have hr := hrows _ List.mem_cons_self
    simp only [RowOK] at hr
    obtain ⟨htab, hfw, hfl⟩ := hr
    obtain ⟨hw92, hw1, hnc⟩ := tables_width table htab
    simp only [List.map_cons, List.sum_cons] at hcur hcl
    intro c
    rw [tableTermsClaimsC]
    simp only [bind_eq]
    refine Paced.bind ((Pays.readScalars_pos (n := table.width) hw1).at_ (Nat.zero_le _))
      fun ev d ⟨hev, hd⟩ ↦ ?_
    have hf := sum_mul_add_le termsWeight (ev.length + 2) forms
    have hfm : (ev.length + 2) * (forms.map termsWeight).sum ≤ 94 * 3082 :=
      Nat.mul_le_mul (by omega) hfw
    have hpr : termsPrice cursor forms ev point claims ≤ 2 ^ 24 := by
      unfold termsPrice
      have : ev.length * (point.length + 6) ≤ 92 * 42 := Nat.mul_le_mul (by omega) (by omega)
      omega
    cexec
    refine ⟨by parith, ((pays_tableTermsClaimsC cP fP point hp rest _ _ _
      (fun r hr ↦ hrows r (List.mem_cons_of_mem _ hr)) (by omega) ?_ ?_).at_
      (Nat.zero_le _)).mono le_rfl fun _ _ _ h hd' ↦ ⟨h.1, by parith⟩⟩
    · simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
    · intro cl hcl'
      simp only [List.mem_append, List.mem_map] at hcl'
      rcases hcl' with hcl' | ⟨⟨v, col⟩, -, rfl⟩
      · exact hpt cl hcl'
      · simp only [List.length_take]; omega

theorem foldl_max_le {B : ℕ} : ∀ (l : List ℕ) (acc : ℕ), acc ≤ B → (∀ h ∈ l, h ≤ B) →
    l.foldl max acc ≤ B
  | [], _, ha, _ => ha
  | x :: l, acc, ha, hl => by
    simp only [List.foldl_cons]
    exact foldl_max_le l _ (max_le ha (hl x List.mem_cons_self))
      fun h hh ↦ hl h (List.mem_cons_of_mem _ hh)

theorem row_le_formsSize {forms : List (List Form)} {row : List Form} (h : row ∈ forms) :
    (row.map termsWeight).sum ≤ formsSize forms :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- **The table sumcheck**, on the bus's forms and the tables' heights. -/
theorem pays_tableSumcheckClaimsC {heights : List ℕ} {busForms : List (List Form)}
    (hh : ∀ h ∈ heights, h ≤ 30) (hhl : heights.length = 6) (hf : formsSize busForms ≤ 3082)
    (hrl : ∀ row ∈ busForms, row.length = 3) (cP fP : List E) {eqPoint : List E}
    (he : eqPoint.length ≤ 36) (target : E) :
    Pays 3000 0 (tableSumcheckClaimsC heights busForms cP fP eqPoint target)
      fun cl ↦ cl.length ≤ 200 ∧ ∀ c ∈ cl, c.point.length ≤ 36 := by
  have hn : heights.foldl max 0 ≤ 30 := foldl_max_le _ _ (Nat.zero_le _) hh
  intro c
  rw [tableSumcheckClaimsC]
  cexec
  refine ⟨by omega, by omega, Paced.bind ((pays_sumcheckC (count := 4) (by omega) _ _).at_
    (by omega)) fun r d ⟨hr, hd⟩ ↦ ?_⟩
  obtain ⟨ch, claim⟩ := r
  simp only [List.length_replicate] at hr
  cexec
  have hw : weightsPrice heights eqPoint ch.reverse ≤ 2425 := by
    unfold weightsPrice
    simp only [List.length_reverse, hhl]
    have : (ch.length + 1) * (eqPoint.length + 6 * 6 + 6) ≤ 31 * 78 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨by omega, by omega, by omega, Paced.bind ((pays_tableTermsClaimsC cP fP ch.reverse
    (by simp only [List.length_reverse]; omega) _ 0 0 [] ?_ ?_ ?_ (by simp)).at_
    (Nat.zero_le _)) fun r d' ⟨hr', hd'⟩ ↦ ?_⟩
  · intro r hr
    obtain ⟨⟨t, h, forms, w⟩, rfl⟩ : ∃ x, r = x := ⟨r, rfl⟩
    have ht := (List.of_mem_zip hr).1
    have hf' := (List.of_mem_zip (List.of_mem_zip (List.of_mem_zip hr).2).2).1
    exact ⟨ht, (row_le_formsSize hf').trans hf, (hrl _ hf').le⟩
  · have := zip_tables_sum_le Table.nConstraints tables
      (List.zip heights (List.zip busForms (tableWeights heights eqPoint ch.reverse)))
    rw [nConstraints_sum] at this
    simp only [Nat.zero_add]
    exact this.trans (by norm_num)
  · have := zip_tables_sum_le Table.width tables
      (List.zip heights (List.zip busForms (tableWeights heights eqPoint ch.reverse)))
    rw [widths_sum] at this
    simp only [List.length_nil, Nat.zero_add]
    exact this.trans (by norm_num)
  obtain ⟨final, claims⟩ := r
  cexec
  exact ⟨by omega, fun _ ↦ ⟨hr', by omega⟩⟩

/-- **The table phase**: the challenge's powers and the table sumcheck. -/
theorem pays_tablePhaseClaimsC {layout : Layout} (hl : LayoutShape layout) {bus : BusResult}
    (hb : BusShape bus) : Pays 0 0 (tablePhaseClaimsC layout bus)
      fun cl ↦ cl.length ≤ 205 ∧ ∀ c ∈ cl, c.point.length ≤ 36 := by
  intro c
  rw [tablePhaseClaimsC]
  cexec
  intro xi
  rw [nConstraints_sum]
  refine ⟨by parith, by parith, Paced.bind ((pays_tableSumcheckClaimsC hl.heights_le
    hl.heights_length hb.forms_le hb.rows_length _ _ hb.point_le _).at_ (by parith))
    fun cl d ⟨hcl, hd⟩ ↦ ?_⟩
  have h5 := hb.claims_length
  refine ⟨by parith, ⟨by simp only [priced_val, List.length_append]; omega, fun x hx ↦ ?_⟩,
    by parith⟩
  simp only [priced_val] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (hb.claims_point x hx).trans (by omega)
  · exact hcl.2 x hx

theorem LayoutShape.placement_le {layout : Layout} (hl : LayoutShape layout) (c : ℕ) :
    (layout.placement c).variableCount ≤ 36 := by
  unfold Layout.placement
  rw [List.getD_eq_getElem?_getD]
  rcases h : layout.placements[c]? with _ | p
  · simp only [Option.getD_none]; decide
  · rcases p with _ | pl
    · simp only [Option.getD_some, Option.getD_none]; decide
    · exact hl.placements _ (List.mem_of_getElem? h) pl rfl

/-- **The public input**: three claims. -/
theorem pays_publicInputPhaseC {layout : Layout} (hl : LayoutShape layout) (pi : Digest) :
    Pays 0 0 (publicInputPhaseC layout pi)
      fun cl ↦ cl.length ≤ 3 ∧ ∀ c ∈ cl, c.point.length ≤ 36 := by
  have hv := hl.placement_le memory0
  intro c
  rw [publicInputPhaseC]
  cexec
  intro r
  refine ⟨by parith, ⟨by simp, fun x hx ↦ ?_⟩, by parith⟩
  have hlen : (r :: List.replicate ((layout.placement memory0).variableCount - 1) 0).length ≤ 36 := by
    simp only [List.length_cons, List.length_replicate]; omega
  simp only [priced_val, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact hlen

end
end Recursion.CV
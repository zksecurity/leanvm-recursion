/-
  Recursion.Doom.Returns

  The claims the bus phase and the table sumcheck return hold one point per column of the
  `KECCAK` table: the table sumcheck's point, which the public-input phase's specification
  chooses.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.EndToEnd.Front.TablePhase

/-!
# One point per table column

`retOK_busTable_point`: every claim the bus phase and the table sumcheck return on a column of the
`KECCAK` table's range, in particular column `113`, is at one point. The framework's claims are on
columns `0 … 4`; the table sumcheck's claim on column `base t + i` is at the point's low
`height t` coordinates, and a column above `4` names one table (`tableColumn_inj`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front

@[expose] public section

/-- The claims on column `113` are all at one point. -/
def OnePoint113 (cl : List ColumnClaim) : Prop :=
  ∀ c ∈ cl, ∀ c' ∈ cl, c.column = 113 → c'.column = 113 → c.point = c'.point

/-- A table's columns are its own: equal global columns of two tables' columns name one table. -/
theorem tableColumn_inj : ∀ t ∈ tables, ∀ t' ∈ tables, ∀ i < t.width, ∀ i' < t'.width,
    globalColumnBases.getD t.opcode 0 + i = globalColumnBases.getD t'.opcode 0 + i' →
      t.opcode = t'.opcode := by
  decide +kernel

theorem tables_opcode_nodup : (tables.map Table.opcode).Nodup := by decide +kernel

/-- In a zip whose first list has distinct keys, an element is determined by its key. -/
theorem zip_eq_of_key {α β γ : Type} (f : α → γ) :
    ∀ (l : List α) (m : List β), (l.map f).Nodup → ∀ a ∈ l.zip m, ∀ b ∈ l.zip m,
      f a.1 = f b.1 → a = b
  | [], _, _, a, ha, _, _, _ => by simp at ha
  | _ :: _, [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, y :: m, hn, a, ha, b, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [List.zip_cons_cons, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hn.1 _ (List.of_mem_zip hb).1)
    · exact absurd hab (hn.1 _ (List.of_mem_zip ha).1)
    · exact zip_eq_of_key f l m hn.2 a ha b hb hab

/-- **The table claims**: every claim the final loop adds is on a column of a row's table, at the
point's low coordinates of the row's height. -/
theorem retOK_tableTerms_cols (cps fps point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim),
      RetOK (fun r : E × List ColumnClaim ↦ ∀ c ∈ r.2, c ∈ claims ∨ ∃ row ∈ rows,
          (∃ i < row.1.width, c.column = globalColumnBases.getD row.1.opcode 0 + i) ∧
            c.point = point.take row.2.1)
        (tableTermsClaims cps fps point rows cursor final claims)
  | [], _, _, _ => RetOK.ret fun c hc ↦ .inl hc
  | (table, h, forms, weight) :: rest, cursor, final, claims => by
    refine (RetOK.readN table.width).bind fun evaluations he ↦
      (retOK_tableTerms_cols cps fps point rest _ _ _).mono fun r hr c hc ↦ ?_
    rcases hr c hc with hc | ⟨row, hrow, hrc⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inl hc
      · obtain ⟨⟨v, i⟩, hvi, rfl⟩ := List.mem_map.mp hc
        refine .inr ⟨(table, h, forms, weight), List.mem_cons_self, ⟨i, ?_, rfl⟩, rfl⟩
        have := (List.mem_zipIdx hvi).2.1
        simpa [he] using this
    · exact .inr ⟨row, List.mem_cons_of_mem _ hrow, hrc⟩

/-- **The table sumcheck's claims are at one point per table.** -/
theorem retOK_tableSumcheck_cols (heights : List ℕ) (busForms : List (List Form))
    (cps fps equalityPoint : List E) (target : E) :
    RetOK (fun claims : List ColumnClaim ↦ ∀ c ∈ claims, ∀ c' ∈ claims, 5 ≤ c.column →
        c.column = c'.column → c.point = c'.point)
      (tableSumcheckClaims heights busForms cps fps equalityPoint target) := by
  unfold tableSumcheckClaims
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine (retOK_tableTerms_cols _ _ _ _ 0 0 []).bind fun r hr ↦ ?_
  obtain ⟨final, claims⟩ := r
  refine RetOK.bind_true fun _ ↦ RetOK.ret fun c hc c' hc' _ hcc ↦ ?_
  rcases hr c hc with hc | ⟨row, hrow, ⟨i, hi, hci⟩, hcp⟩
  · simp at hc
  rcases hr c' hc' with hc' | ⟨row', hrow', ⟨i', hi', hci'⟩, hcp'⟩
  · simp at hc'
  have hop := tableColumn_inj row.1 (List.of_mem_zip hrow).1 row'.1 (List.of_mem_zip hrow').1 i hi
    i' hi' (hci.symm.trans (hcc.trans hci'))
  rw [zip_eq_of_key Table.opcode _ _ tables_opcode_nodup row hrow row' hrow' hop] at hcp
  rw [hcp, hcp']

theorem column_mem_zipWith (pt : List E) :
    ∀ (cols : List ℕ) (vals : List E),
      ∀ c ∈ List.zipWith (fun column value ↦ (⟨column, pt, value⟩ : ColumnClaim)) cols vals,
        c.column ∈ cols
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: cols, v :: vals => by
    intro c hc
    simp only [List.zipWith_cons_cons, List.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · exact .inl rfl
    · exact .inr (column_mem_zipWith pt cols vals c hc)

/-- The bus phase's claims are on the framework's columns `0 … 4`. -/
theorem retOK_verifyBusBalance_cols (layout : Layout) :
    RetOK (fun bus : BusResult ↦ ∀ c ∈ bus.claims, c.column < 5)
      (verifyBusBalance computedBytecodeValue layout) := by
  unfold verifyBusBalance
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun r ↦ ?_
  obtain ⟨countRoot, point, treeValues⟩ := r
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun memory ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.ret fun c hc ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | rfl | rfl
  · have := column_mem_zipWith _ _ _ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> simp [h, memory0, memory1, memory2]
  · simp [memoryFinalCounters]
  · simp [bytecodeFinalCounters]

/-- **The bus phase and the table sumcheck return one point on column `113`.** -/
theorem retOK_busTable_point (layout : Layout) :
    RetOK OnePoint113
      ((verifyBusBalance computedBytecodeValue layout).bind (tablePhaseClaims layout)) := by
  refine (retOK_verifyBusBalance_cols layout).bind fun bus hb ↦ ?_
  unfold tablePhaseClaims
  refine RetOK.bind_true fun _ ↦ (retOK_tableSumcheck_cols _ _ _ _ _ _).bind fun tc htc ↦
    RetOK.ret fun c hc c' hc' h1 h2 ↦ ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact absurd (hb c hc) (by omega)
  rcases List.mem_append.mp hc' with hc' | hc'
  · exact absurd (hb c' hc') (by omega)
  exact htc c hc c' hc' (by omega) (h1.trans h2.symm)

end
end Recursion.Doom

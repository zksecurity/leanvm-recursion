/-
  Recursion.ErasureTree.WalkCost

  The price of the walk with the sorted set of the nodes met.
-/

module

public import Recursion.ErasureTree.SeenCost
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The price of the walk

Let the nodes the walk meets below the root (`S level d s π`) have a level and a remaining depth
of at most `Ld` limbs and a decoding within `Dc`, and, decoded with a depth to go, at most `16`
children, each a node it meets, of a statement and proof of size at most `K` together. Let the
walk's list end with at most `N` entries. A visit computes the node's key, looks it up in the
sorted set and, for a node not met before, inserts it; the set's insertions are paid by leanVM's
potential (`potential`, `carrySeen_amortized`), the set kept with its keys of size at most
`seenKeySize K Ld` and as many insertions as the list has entries (`SeenInv`). A visit costs at
most `H = visitPrice N K Ld`, and a visit that enters a node pays its decoding and `16` visits of
its children. So (**`visitInC_cost`**) a visit below the root that enters `m` nodes costs at most
`H + (16·H + Dc)·m`, and the walk from a decoded root (**`walkFromInC_cost`**) at most
`17·H + (16·H + Dc)·(N − 1)`, and `48`: the root itself is not decoded in the walk.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Extraction.Fast Recursion.ErasureCost

public section

variable (decode : NodeStatement → Proof → Option SeedStatementAndWitness)

/-- **A walk keeps the list it starts from**, as a suffix. -/
theorem visitIn_suffix : ∀ (d level : ℕ) (s : NodeStatement) (π : Proof)
    (st : List TreeNode × SortedMap (List ℕ) Unit), st.1 <:+ (visitIn decode level d s π st).1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π st
  rw [visitIn]
  split
  · exact List.suffix_refl _
  · refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)
    cases d with
    | zero => exact List.suffix_refl _
    | succ d' =>
      dsimp only
      cases decode s π with
      | none => exact List.suffix_refl _
      | some w =>
        dsimp only
        have : ∀ (cs : List Child) (t₀ : List TreeNode × SortedMap (List ℕ) Unit), t₀.1 <:+
            (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t₀).1 := by
          intro cs
          induction cs with
          | nil => intro t₀; exact List.suffix_refl _
          | cons c cs ihc =>
            intro t₀
            rw [List.foldl_cons]
            exact (ih d' (by omega) (level + 1) c.statement c.proof t₀).trans (ihc _)
        exact this _ st

theorem foldIn_suffix (level d' : ℕ) : ∀ (cs : List Child)
    (t₀ : List TreeNode × SortedMap (List ℕ) Unit),
    t₀.1 <:+ (cs.foldl (fun t c ↦ visitIn decode level d' c.statement c.proof t) t₀).1
  | [], t₀ => List.suffix_refl _
  | c :: cs, t₀ => by
    rw [List.foldl_cons]
    exact (visitIn_suffix decode d' level c.statement c.proof t₀).trans
      (foldIn_suffix level d' cs _)

/-- **The sorted set beside the list**: a good map of keys of size at most `L`, with as many
insertions as the list has entries. -/
@[expose] def SeenInv (L : ℕ) (st : List TreeNode × SortedMap (List ℕ) Unit) : Prop :=
  smGood st.2 ∧ KeysIn (SeenKey L) st.2.levels ∧ smWeightSum st.2 = st.1.length

theorem seenInv_empty (L : ℕ) : SeenInv L ([], SortedMap.empty) :=
  ⟨smGood_empty, fun _ h ↦ by simp [SortedMap.empty] at h, smWeightSum_empty⟩

variable (P : MachineProgram) (decVal : MachineValue)
  (hdec : ∀ a b, RunsApp P decVal [encodeValue a, encodeValue b] (encodeValue (decode a b)))

/-- **The nodes the walk meets below the root**: a level and a remaining depth of at most `Ld`
limbs, a decoding within `Dc`, and decoded with a depth to go, at most `16` children, each a node
it meets, of a statement and proof of size at most `K` together. -/
@[expose] def WalkNodes (K Ld Dc : ℕ) (S : ℕ → ℕ → NodeStatement → Proof → Prop) : Prop :=
  ∀ l d s π, S l d s π → limbCount l ≤ Ld ∧ limbCount d ≤ Ld ∧
    appCost P decVal [encodeValue s, encodeValue π] ≤ Dc ∧
    ∀ d' w, d = d' + 1 → decode s π = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S (l + 1) d' c.statement c.proof ∧
        sz c.statement + sz c.proof ≤ K

/-- The potential of the sorted set of `N` keys at most, `K` and `Ld` as in `visitPrice`. -/
@[expose] def seenPotential (N K Ld : ℕ) (st : List TreeNode × SortedMap (List ℕ) Unit) : ℕ :=
  (52 * seenKeySize K Ld + 37) * potential (seenLevels N) st.2.levels

theorem visitPrice_mono {N N' K Ld : ℕ} (h : N ≤ N') : visitPrice N K Ld ≤ visitPrice N' K Ld := by
  have hD : seenLevels N ≤ seenLevels N' := by unfold seenLevels; have := log2_mono h; omega
  have hW : seenLimbs N ≤ seenLimbs N' := by
    unfold seenLimbs; exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  unfold visitPrice
  gcongr

theorem lt_two_pow_seenLevels (N : ℕ) : N < 2 ^ seenLevels N := by
  unfold seenLevels
  exact Nat.lt_log2_self

include hdec in
/-- **The children's walks**: each child's visit within `H` and `16·H + Dc` per node it enters,
amortized, from a set kept good, ending with at most `N`: within `H + Ld + 24` a child and
`16·H + Dc` per node entered. -/
theorem foldInC_cost (hP : Includes P visitInC.costDeps) (N K Ld Dc H level d' : ℕ)
    (hl : limbCount level ≤ Ld) (hl1 : limbCount (level + 1) ≤ Ld) :
    ∀ (cs : List Child), (∀ c ∈ cs, ∀ t : List TreeNode × SortedMap (List ℕ) Unit,
      SeenInv (seenKeySize K Ld) t →
      (visitIn decode (level + 1) d' c.statement c.proof t).1.length ≤ N →
      machineCost P visitInC.costIdx [decVal, encodeValue (level + 1), encodeValue d',
          encodeValue c.statement, encodeValue c.proof, encodeValue t] +
          (16 * H + Dc) * t.1.length +
          seenPotential N K Ld (visitIn decode (level + 1) d' c.statement c.proof t) ≤
        H + (16 * H + Dc) * (visitIn decode (level + 1) d' c.statement c.proof t).1.length +
          seenPotential N K Ld t ∧
      SeenInv (seenKeySize K Ld) (visitIn decode (level + 1) d' c.statement c.proof t)) →
      ∀ t₀ : List TreeNode × SortedMap (List ℕ) Unit, SeenInv (seenKeySize K Ld) t₀ →
      (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t₀).1.length ≤
        N →
      machineCost P Library.listFoldl.costIdx
          [.closure visitInC.lam0.costIdx [encodeValue d', decVal, encodeValue level],
            encodeValue t₀, encodeValue cs] + (16 * H + Dc) * t₀.1.length +
          seenPotential N K Ld
            (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t₀) ≤
        cs.length * (H + Ld + 24) + 3 +
          (16 * H + Dc) *
            (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t₀).1.length +
          seenPotential N K Ld t₀ ∧
      SeenInv (seenKeySize K Ld)
        (cs.foldl (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) t₀) := by
  intro cs
  induction cs with
  | nil =>
    intro _ t₀ h0 _
    rw [Library.listFoldl.costEq_nil P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (visitInC.lam0.costSpec P (by includes) d' decode decVal hdec
        level a b))]
    simp only [List.length_nil, List.foldl_nil]
    exact ⟨by omega, h0⟩
  | cons c cs ihc =>
    intro hvisit t₀ h0 hlen
    rw [Library.listFoldl.costEq_cons P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (visitInC.lam0.costSpec P (by includes) d' decode decVal hdec
        level a b))]
    rw [List.foldl_cons] at hlen ⊢
    have hlen1 : (visitIn decode (level + 1) d' c.statement c.proof t₀).1.length ≤ N :=
      (foldIn_suffix decode (level + 1) d' cs _).length_le.trans hlen
    obtain ⟨v1, v2⟩ := hvisit c (by simp) t₀ h0 hlen1
    obtain ⟨f1, f2⟩ := ihc (fun c' hc' ↦ hvisit c' (by simp [hc'])) _ v2 hlen
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at f1 ⊢
    rw [visitInC.lam0.costEq P (by includes) d' decode decVal hdec]
    have hm : max (limbCount (level + 1)) (limbCount level) ≤ Ld := max_le hl1 hl
    have key : (cs.length + 1) * (H + Ld + 24) = cs.length * (H + Ld + 24) + (H + Ld + 24) := by
      ring
    rw [key]
    exact ⟨by linarith, f2⟩

include hdec in
/-- **A visit's price, amortized**: a visit of a node the walk meets below the root, of a
statement and proof of size at most `K`, beside a set kept good, ending with at most `N` entries,
costs at most `H = visitPrice N K Ld` and `16·H + Dc` per node it enters, and the fall of the
set's potential; the set stays good. -/
theorem visitInC_cost (hP : Includes P visitInC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S) :
    ∀ (d level : ℕ) (s : NodeStatement) (π : Proof) (st : List TreeNode × SortedMap (List ℕ) Unit),
      S level d s π → sz s + sz π ≤ K → SeenInv (seenKeySize K Ld) st →
      (visitIn decode level d s π st).1.length ≤ N →
      machineCost P visitInC.costIdx [decVal, encodeValue level, encodeValue d, encodeValue s,
          encodeValue π, encodeValue st] + (16 * visitPrice N K Ld + Dc) * st.1.length +
          seenPotential N K Ld (visitIn decode level d s π st) ≤
        visitPrice N K Ld + (16 * visitPrice N K Ld + Dc) * (visitIn decode level d s π st).1.length +
          seenPotential N K Ld st ∧
      SeenInv (seenKeySize K Ld) (visitIn decode level d s π st) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro level s π st hSn hK hst hN
  obtain ⟨hl, hd, hDc, hch⟩ := hS level d s π hSn
  obtain ⟨hg, hQ, hw⟩ := hst
  set D := seenLevels N
  set L := seenKeySize K Ld
  set W := seenLimbs N
  set H := visitPrice N K Ld
  have hND : N < 2 ^ D := lt_two_pow_seenLevels N
  have hstN : st.1.length ≤ N := ((visitIn_suffix decode d level s π st).length_le).trans hN
  have hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W := fun x hx ↦ by
    have := limbs_le_wl_two (D := D) x hx
    unfold limbsBelowTwoPow at this
    unfold W seenLimbs
    omega
  have hk : sz (nodeKey level s π) ≤ L := by
    have := sz_nodeKey_le level s π
    unfold L seenKeySize
    omega
  obtain ⟨hlev, hsz⟩ := smGood_levels_le hg (D := D) (by omega)
  -- the key and the lookup
  have ck := nodeKeyC_cost P (by includes) level s π
  have cg := getSeen_cost P (by includes) st.2 L (2 ^ D) W hW
    (fun l hl' ↦ (hsz l hl').1.trans (hsz l hl').2) hQ (nodeKey level s π) hk
  rw [Nat.log2_two_pow] at cg
  have cg' : st.2.levels.length * (20 + (40 + 52 * L + 9 * W) * (D + 2)) + 9 ≤
      D * (20 + (40 + 52 * L + 9 * W) * (D + 2)) + 9 := by
    have := Nat.mul_le_mul_right (20 + (40 + 52 * L + 9 * W) * (D + 2)) hlev
    omega
  have hHd : H = 220 * K + D * (20 + (40 + 52 * L + 9 * W) * (D + 2)) + (52 * L + 37) * D +
      (32 + 2 * W) * (D + 1) + 18 * Ld + 600 := rfl
  have hPot : ∀ t : List TreeNode × SortedMap (List ℕ) Unit,
      seenPotential N K Ld t = (52 * L + 37) * potential D t.2.levels := fun _ ↦ rfl
  have hco : (Option.casesOn (st.2.get? (nodeKey level s π)) 1 fun _ ↦ 2 : ℕ) ≤ 2 := by
    cases st.2.get? (nodeKey level s π) <;> simp
  have hco' : (Option.rec 1 (fun _ ↦ 2) (st.2.get? (nodeKey level s π)) : ℕ) ≤ 2 := hco
  have hd0 : limbCount d ≤ Ld := hd
  rw [visitInC.costEq P hP decode decVal hdec]
  rw [visitIn] at hN ⊢
  by_cases hh : st.2.contains (nodeKey level s π) = true
  · simp only [hh, ↓reduceIte] at hN ⊢
    refine ⟨by nlinarith, ⟨hg, hQ, hw⟩⟩
  · simp only [Bool.not_eq_true] at hh
    simp only [hh, Bool.false_eq_true, ↓reduceIte] at hN ⊢
    -- the insertion, after the rest, at the rest's set
    have hins : ∀ (rest : List TreeNode × SortedMap (List ℕ) Unit), SeenInv L rest →
        rest.1.length + 1 ≤ N →
        machineCost P insertSeenC.costIdx [encodeValue rest.2, encodeValue (nodeKey level s π),
            encodeValue ()] +
            (52 * L + 37) * potential D (rest.2.insert (nodeKey level s π) ()).levels ≤
          (52 * L + 37) * potential D rest.2.levels + (52 * L + 37) * D +
            (32 + 2 * W) * (D + 1) + 20 ∧
        SeenInv L (⟨level, s, π, decode s π⟩ :: rest.1,
          rest.2.insert (nodeKey level s π) ()) := by
      intro rest ⟨rg, rQ, rw⟩ hrl
      have hrN : smWeightSum rest.2 < 2 ^ D := by omega
      obtain ⟨rlev, -⟩ := smGood_levels_le rg hrN
      have hc := carrySeen_amortized P (by includes) L D W hW rest.2 rg rQ hrN
        ⟨1, #[(nodeKey level s π, ())], by simp [Ascending]⟩ rfl rfl
        (fun e he ↦ by simp at he; rw [he]; exact hk)
      have he : (rest.2.insert (nodeKey level s π) ()).levels =
          carry ⟨1, #[(nodeKey level s π, ())], by simp [Ascending]⟩ rest.2.levels := rfl
      have hm := Nat.mul_le_mul_left (32 + 2 * W) (show rest.2.levels.length + 1 ≤ D + 1 by omega)
      obtain ⟨g1, g2⟩ := smGood_insert rg (nodeKey level s π) ()
      refine ⟨?_, g1, keysIn_insert rQ hk (), ?_⟩
      · rw [insertSeenC.costEq P (by includes), he]
        omega
      · rw [g2, rw]; rfl
    cases d with
    | zero =>
      simp only [List.length_cons] at hN ⊢
      obtain ⟨i1, i2⟩ := hins st ⟨hg, hQ, hw⟩ (by omega)
      simp only [Nat.rec_zero]
      refine ⟨?_, i2⟩
      rw [hPot, hPot]
      dsimp only
      have key : (16 * H + Dc) * (st.1.length + 1) =
          (16 * H + Dc) * st.1.length + (16 * H + Dc) := by ring
      rw [key]
      omega
    | succ d' =>
      dsimp only at hN ⊢
      rcases hdw : decode s π with _ | w
      · simp only [hdw, List.length_cons] at hN ⊢
        obtain ⟨i1, i2⟩ := hins st ⟨hg, hQ, hw⟩ (by omega)
        rw [hdw] at i2
        refine ⟨?_, i2⟩
        rw [hPot, hPot]
        dsimp only
        have key : (16 * H + Dc) * (st.1.length + 1) =
            (16 * H + Dc) * st.1.length + (16 * H + Dc) := by ring
        rw [key]
        omega
      · obtain ⟨h16, hcS⟩ := hch d' w rfl hdw
        simp only [hdw, List.length_cons] at hN ⊢
        set rest := w.witness.children.foldl
          (fun t c ↦ visitIn decode (level + 1) d' c.statement c.proof t) st with hrest
        have hlen : rest.1.length ≤ N := by omega
        -- the children's walks
        have hfold : machineCost P Library.listFoldl.costIdx
              [.closure visitInC.lam0.costIdx [encodeValue d', decVal, encodeValue level],
                encodeValue st, encodeValue w.witness.children] +
              (16 * H + Dc) * st.1.length + seenPotential N K Ld rest ≤
            w.witness.children.length * (H + Ld + 24) + 3 + (16 * H + Dc) * rest.1.length +
              seenPotential N K Ld st ∧ SeenInv L rest := by
          by_cases hcs : w.witness.children = []
          · simp only [hrest, hcs, List.length_nil, List.foldl_nil]
            rw [Library.listFoldl.costEq_nil P (by includes) _ _
              (fun a b ↦ RunsApp.of_spec (visitInC.lam0.costSpec P (by includes) d' decode decVal
                hdec level a b))]
            exact ⟨by omega, ⟨hg, hQ, hw⟩⟩
          · obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hcs
            have hl1 := (hS (level + 1) d' _ _ (hcS c₀ hc₀).1).1
            exact foldInC_cost decode P decVal hdec hP N K Ld Dc H level d' hl hl1
              w.witness.children (fun c hc t' ht' hn' ↦ ih d' (by omega) (level + 1) c.statement
                c.proof t' (hcS c hc).1 (hcS c hc).2 ht' hn') st ⟨hg, hQ, hw⟩ hlen
        obtain ⟨f1, f2⟩ := hfold
        obtain ⟨i1, i2⟩ := hins rest f2 (by omega)
        rw [hdw] at i2
        refine ⟨?_, i2⟩
        have h16' : w.witness.children.length * (H + Ld + 24) ≤ 16 * (H + Ld + 24) :=
          Nat.mul_le_mul_right _ h16
        simp only [hPot] at f1 ⊢
        unfold visitInC.lam0.costIdx at f1
        have key : (16 * H + Dc) * (rest.1.length + 1) =
            (16 * H + Dc) * rest.1.length + (16 * H + Dc) := by ring
        rw [key]
        omega

include hdec in
/-- **The root's children's walks** in the walk from a decoded root: each child's visit within `H`
and `16·H + Dc` per node it enters, amortized, from a set kept good, ending with at most `N`:
within `H + 24` a child and `16·H + Dc` per node entered. -/
theorem foldFromInC_cost (hP : Includes P walkFromInC.costDeps) (N K Ld Dc H d' : ℕ) :
    ∀ (cs : List Child), (∀ c ∈ cs, ∀ t : List TreeNode × SortedMap (List ℕ) Unit,
      SeenInv (seenKeySize K Ld) t → (visitIn decode 1 d' c.statement c.proof t).1.length ≤ N →
      machineCost P visitInC.costIdx [decVal, encodeValue 1, encodeValue d',
          encodeValue c.statement, encodeValue c.proof, encodeValue t] +
          (16 * H + Dc) * t.1.length +
          seenPotential N K Ld (visitIn decode 1 d' c.statement c.proof t) ≤
        H + (16 * H + Dc) * (visitIn decode 1 d' c.statement c.proof t).1.length +
          seenPotential N K Ld t ∧
      SeenInv (seenKeySize K Ld) (visitIn decode 1 d' c.statement c.proof t)) →
      ∀ t₀ : List TreeNode × SortedMap (List ℕ) Unit, SeenInv (seenKeySize K Ld) t₀ →
      (cs.foldl (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) t₀).1.length ≤ N →
      machineCost P Library.listFoldl.costIdx
          [.closure walkFromInC.lam0.costIdx [encodeValue d', decVal], encodeValue t₀,
            encodeValue cs] + (16 * H + Dc) * t₀.1.length +
          seenPotential N K Ld (cs.foldl (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) t₀) ≤
        cs.length * (H + 24) + 3 +
          (16 * H + Dc) * (cs.foldl (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) t₀).1.length +
          seenPotential N K Ld t₀ ∧
      SeenInv (seenKeySize K Ld) (cs.foldl (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) t₀) := by
  intro cs
  induction cs with
  | nil =>
    intro _ t₀ h0 _
    rw [Library.listFoldl.costEq_nil P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (walkFromInC.lam0.costSpec P (by includes) d' decode decVal hdec
        a b))]
    simp only [List.length_nil, List.foldl_nil]
    exact ⟨by omega, h0⟩
  | cons c cs ihc =>
    intro hvisit t₀ h0 hlen
    rw [Library.listFoldl.costEq_cons P (by includes) _ _
      (fun a b ↦ RunsApp.of_spec (walkFromInC.lam0.costSpec P (by includes) d' decode decVal hdec
        a b))]
    rw [List.foldl_cons] at hlen ⊢
    have hlen1 : (visitIn decode 1 d' c.statement c.proof t₀).1.length ≤ N :=
      (foldIn_suffix decode 1 d' cs _).length_le.trans hlen
    obtain ⟨v1, v2⟩ := hvisit c (by simp) t₀ h0 hlen1
    obtain ⟨f1, f2⟩ := ihc (fun c' hc' ↦ hvisit c' (by simp [hc'])) _ v2 hlen
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at f1 ⊢
    rw [walkFromInC.lam0.costEq P (by includes) d' decode decVal hdec]
    have key : (cs.length + 1) * (H + 24) = cs.length * (H + 24) + (H + 24) := by ring
    rw [key]
    exact ⟨by linarith, f2⟩

include hdec in
/-- **The walk from a decoded root with the sorted set**: its root's decoding given, its depth of
at most `Ld` limbs, decoded with a depth to go at most `16` children, each a node the walk meets of
a statement and proof of size at most `K`, a walk ending with at most `N` entries costs at most
`17·H + (16·H + Dc)·(N − 1)` and `48`. -/
theorem walkFromInC_cost (hP : Includes P walkFromInC.costDeps) (N K Ld Dc : ℕ)
    (S : ℕ → ℕ → NodeStatement → Proof → Prop) (hS : WalkNodes decode P decVal K Ld Dc S)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof)
    (hld : limbCount depth ≤ Ld)
    (hroot : ∀ d' w, depth = d' + 1 → dec₀ = some w → w.witness.children.length ≤ 16 ∧
      ∀ c ∈ w.witness.children, S 1 d' c.statement c.proof ∧ sz c.statement + sz c.proof ≤ K)
    (hN : (walkFromIn decode dec₀ depth s π).length ≤ N) :
    machineCost P walkFromInC.costIdx [decVal, encodeValue dec₀, encodeValue depth, encodeValue s,
        encodeValue π] ≤
      17 * visitPrice N K Ld + (16 * visitPrice N K Ld + Dc) * (N - 1) + 48 := by
  rw [walkFromInC.costEq P hP decode decVal hdec]
  have hH : 18 * Ld + 600 ≤ visitPrice N K Ld := by unfold visitPrice; omega
  cases depth with
  | zero => simp only [Nat.rec_zero]; nlinarith
  | succ d' =>
    dsimp only
    rcases hw : dec₀ with _ | w
    · simp only; nlinarith
    · obtain ⟨h16, hcS⟩ := hroot d' w rfl hw
      simp only [walkFromIn, hw, List.length_cons] at hN
      have hlen : (w.witness.children.foldl
          (fun t c ↦ visitIn decode 1 d' c.statement c.proof t)
            ([], SortedMap.empty)).1.length ≤ N - 1 := by omega
      have hf := foldFromInC_cost decode P decVal hdec hP N K Ld Dc (visitPrice N K Ld) d'
        w.witness.children (fun c hc t' ht' hn' ↦
          visitInC_cost decode P decVal hdec (by includes) N K Ld Dc S hS d' 1 c.statement
            c.proof t' (hcS c hc).1 (hcS c hc).2 ht' hn') ([], SortedMap.empty)
        (seenInv_empty _) (by omega)
      obtain ⟨f1, -⟩ := hf
      have h0 : seenPotential N K Ld (([] : List TreeNode), (SortedMap.empty :
          SortedMap (List ℕ) Unit)) = 0 := by
        simp [seenPotential, SortedMap.empty, potential]
      rw [h0] at f1
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at f1
      have h16' : w.witness.children.length * (visitPrice N K Ld + 24) ≤
          16 * (visitPrice N K Ld + 24) := Nat.mul_le_mul_right _ h16
      have hR : (16 * visitPrice N K Ld + Dc) * (List.foldl
          (fun t c ↦ visitIn decode 1 d' c.statement c.proof t) ([], SortedMap.empty)
            w.witness.children).1.length ≤ (16 * visitPrice N K Ld + Dc) * (N - 1) :=
        Nat.mul_le_mul_left _ hlen
      simp only
      have hld' : limbCount (d' + 1) ≤ Ld := hld
      nlinarith

end

end Recursion.ErasureTree

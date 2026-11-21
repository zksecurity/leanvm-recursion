/-
  Recursion.ErasureTree.Extracts

  The salted tree extractor program extracts the salted tree's distinct nodes within its budget.
-/

module

public import Recursion.ErasureTree.DecodeRun
public import Recursion.ErasureTree.WalkCost
public import Recursion.ErasureTree.Sizes
public import Recursion.TreeProgram.Run

/-!
# The salted tree extractor extracts

* `saltedTreeExtractor G X B C`: the program `treeProgramOf G X` with the budget
  `saltedTreeBudget G X B C`;
* `nodeDecodingAt_explains`: a node's decoding under the seed explains the node's public input,
  for a knowledge-sound guest, its children's statements within `C` claims;
* **`saltedTreeExtractor_extracts`**: for a knowledge-sound guest whose decoder decodes within
  `B` and `C` and a node extractor that extracts for it, the program, run on the seed, the depth
  and an output that parses as a tree output whose tree has at most `nodes` distinct nodes, within
  the budget at the depth, `nodes` and the output's size, outputs a list of the tree's distinct
  nodes.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Extraction
open LeanVM.Extraction.Fast Recursion.Salted Recursion.ErasureCost Recursion.TreeProgram

public section

attribute [local instance] lexOrd

variable (G : SaltedGuest) (X : NodeExtractor)

/-- **The salted tree extractor**: the program `treeProgramOf G X` with the budget
`saltedTreeBudget G X B C`. -/
@[expose] def saltedTreeExtractor (B C : ℕ) : TreeExtractor where
  program := treeProgramOf G X
  budget := saltedTreeBudget G X B C
  budget_mono depth size a b hab := by
    show saltedTreeBudget G X B C depth a size ≤ saltedTreeBudget G X B C depth b size
    unfold saltedTreeBudget visitPrice
    gcongr

/-- **A node's decoding explains the node's public input**, for a knowledge-sound guest; its
children's statements have at most `C` claims. -/
theorem nodeDecodingAt_explains (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    {seed : Digest} {L : List Bytes} {s : NodeStatement} {π : Proof} {w : SeedStatementAndWitness}
    (h : nodeDecodingAt G seed L s π = some w) :
    ExplainsUnderSeed G (nodeInputAt seed s) w ∧ ∀ c ∈ w.witness.children,
      c.statement.claims.xmss.length + c.statement.claims.sphincs.length ≤ C := by
  unfold nodeDecodingAt at h
  rcases ht : nodeExecutionAt G seed L s π with _ | t
  · rw [ht] at h; cases h
  · rw [ht, Option.bind_some] at h
    have hv : SecondDigest.ValidExecution₂ G.program (nodeInputAt seed s) t :=
      extractE_valid₂ (by unfold nodeExecutionAt at ht; exact ht)
    obtain ⟨dec, hout, hexp⟩ := hKS _ t hv
    dsimp only at h
    rw [hout, Option.bind_some, decodeDecoded_enc, Option.some.injEq] at h
    subst h
    exact ⟨hexp, (hdec _ t hv).2 dec hout⟩


/-! ## The index's levels -/

theorem list_fits (size : ℕ) {N : ℕ} (hN : N ≤ size) : N + 2 ≤ 2 ^ indexLevels size := by
  have := Nat.lt_log2_self (n := size + 2)
  unfold indexLevels
  omega

theorem limbs_le_indexLimbs (D : ℕ) : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ indexLimbs D := by
  intro x hx
  unfold limbCount indexLimbs
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  · have : x.log2 < D + 2 := (Nat.log2_lt (by omega)).2 (by rw [pow_succ, pow_succ]; omega)
    omega

/-! ## The nodes the walk meets -/

/-- **A child's statement and proof**: within `C` claims, of the bytecode's shape, its proof
accepted by the deferring verifier with a second public digest under the seed. -/
@[expose] def ChildKey (C : ℕ) (seed : Digest) (s : NodeStatement) (π : Proof) : Prop :=
  s.claims.xmss.length + s.claims.sphincs.length ≤ C ∧
    s.deferredClaim.HasBytecodeShape G.bytecode ∧
    ∃ claim : LeanVM.Protocol.Verifier.BytecodeClaim,
      Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
        G.bytecode seed (saltedStatementDigest seed s) seed claim π) = true

/-- **The nodes the walk meets** in the tree under `seed` from the output `o`, `depth` levels down:
a level and remaining depth adding to `depth`, a subtree within the tree, and the root's statement
and proof or a child's. -/
@[expose] def MeetsNode (C : ℕ) (seed : Digest) (depth : ℕ) (o : TreeOutput) (l d : ℕ) (s : NodeStatement)
    (π : Proof) : Prop :=
  l + d = depth ∧ (∀ m ∈ extractNodes (nodeDecodingAt G seed o.list) l d s π,
    m ∈ saltedTree G seed depth o) ∧
    ((l = 0 ∧ s = o.statement ∧ π = o.proof) ∨ ChildKey G C seed s π)

theorem claims_le_sz (s : NodeStatement) :
    s.claims.xmss.length + s.claims.sphincs.length + s.deferredClaim.cells.length ≤ sz s := by
  rw [length_cells, sz_statement]
  have := length_le_sz s.claims.xmss
  have := length_le_sz s.claims.sphincs
  have := length_le_sz s.deferredClaim.bytecodePoint
  omega

/-- **The nodes the walk meets are within the bounds** of the walk's price. -/
theorem walkNodes_meets (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C)
    (hX : X.Extracts G) (seed : Digest) (depth : ℕ) (o : TreeOutput) (size : ℕ)
    (hroot : sz o.statement + sz o.proof ≤ size) (hL : o.list.length ≤ size) :
    WalkNodes (nodeDecodingAt G seed o.list) (treeProgramOf G X)
      (.closure decodeIdx [encodeValue seed, encodeValue (keyState seed),
        encodeValue (keyedIndexOf (ivInput G.program) seed o.list)])
      (max size (childKeySize G X C)) (limbCount depth) (nodeDecodingPrice G X B C size)
      (MeetsNode G C seed depth o) := by
  unfold WalkNodes
  intro l d s π ⟨hld, hsub, hkey⟩
  have hP : Includes (treeProgramOf G X) treePartsC.costDeps := treeProgram_includes G X
  have hD := list_fits size hL
  obtain ⟨c, hrun, hc1, hc2⟩ := decodeBody_runs G X hKS hdec hX seed o.list hD s π
  have happ : appCost (treeProgramOf G X) (.closure decodeIdx [encodeValue seed,
      encodeValue (keyState seed), encodeValue (keyedIndexOf (ivInput G.program) seed o.list)])
      [encodeValue s, encodeValue π] = c + 3 := by
    rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      machineCost_eq hrun]
    rfl
  -- the statement's digest
  have hcl := claims_le_sz s
  have hN : s.claims.xmss.length + s.claims.sphincs.length ≤ max size C := by
    rcases hkey with ⟨-, rfl, rfl⟩ | ⟨hC, -, -⟩
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right hC
  have hM : s.deferredClaim.cells.length ≤ max size (Nat.log2 G.bytecode.length + 1) := by
    rcases hkey with ⟨-, rfl, rfl⟩ | ⟨-, hshape, -⟩
    · exact le_max_of_le_left (by omega)
    · refine le_max_of_le_right ?_
      rw [length_cells, hshape]
  have hdig := saltedDigestOfC_cost (treeProgramOf G X) (by includes) seed (keyState seed) s hN hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the sizes
    rcases hkey with ⟨-, rfl, rfl⟩ | ⟨hC, hshape, claim, hacc⟩
    · exact hroot.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := sz_statement_le s
      rw [hshape] at h1
      have h2 := ((hX seed (saltedStatementDigest seed s) o.list _ _ π
        (isListIndex_keyedIndexOf G.program seed o.list hD)).2 claim hacc).2
      unfold childKeySize
      nlinarith
  · exact limbs_le_of_le (by omega)
  · exact limbs_le_of_le (by omega)
  · -- the decoding's price
    rw [happ]
    unfold nodeDecodingPrice
    rcases hkey with ⟨-, rfl, rfl⟩ | ⟨-, -, claim, hacc⟩
    · have hm := X.price_mono (show (indexLevels size, (encodeValue o.proof).size) ≤
          (indexLevels size, size) from ⟨le_rfl, by simp only [sz] at hroot; omega⟩)
      simp only at hm
      omega
    · have := hc2 claim hacc
      omega
  · -- the children
    intro d' w hd hw
    obtain ⟨hexp, hCc⟩ := nodeDecodingAt_explains G hKS hdec hw
    obtain ⟨hseed, -, hrel, h16⟩ := hexp
    have hseed' : w.seed = seed := by
      rw [hseed]; exact publicInputDigest_ofDigest seed
    refine ⟨h16, fun ch hch ↦ ⟨by omega, fun m hm ↦ hsub m ?_, Or.inr ⟨hCc ch hch, ?_⟩⟩⟩
    · subst hd
      exact (mem_extractNodes_succ _).2 (Or.inr ⟨w, hw, ch, hch, hm⟩)
    · obtain ⟨hshape, hacc⟩ := hrel.2.2.1 ch hch
      rw [hseed'] at hacc
      exact ⟨hshape, ch.freshClaim, hacc⟩


/-! ## The extractor extracts -/

/-- **The salted tree extractor extracts the salted tree's distinct nodes**, for a knowledge-sound
guest whose decoder decodes within `B` and `C` and a node extractor that extracts for it. -/
theorem saltedTreeExtractor_extracts (hKS : G.KnowledgeSound) {B C : ℕ}
    (hdec : G.DecodesWithin B C) (hX : X.Extracts G) :
    (saltedTreeExtractor G X B C).Extracts G := by
  intro seed depth nodes output o hdecode tree hat
  obtain ⟨r, rfl, hs, hp, hl⟩ := raw_of_decode _ o hdecode
  set size := (encodeValue r).size
  have hroot : sz o.statement + sz o.proof ≤ size := sz_root_le _ o hdecode
  have hLs : o.list.length ≤ size := by
    rw [← hl, length_normList]
    have := length_le_sz r.list
    have := sz_rawOutput r
    simp only [sz] at *
    omega
  set P := treeProgramOf G X
  have hP : Includes P treePartsC.costDeps := treeProgram_includes G X
  set idx := keyedIndexOf (ivInput G.program) seed o.list
  set decVal : MachineValue :=
    .closure decodeIdx [encodeValue seed, encodeValue (keyState seed), encodeValue idx]
  set dec := nodeDecodingAt G seed o.list
  have hD := list_fits size hLs
  have hdecSpec : ∀ s π, RunsApp P decVal [encodeValue s, encodeValue π] (encodeValue (dec s π)) :=
    fun s π ↦ RunsApp.of_spec
      (decodeBody_runs G X hKS hdec hX seed o.list hD s π).choose_spec.1.withMachineCost
  -- the walk
  have hwalk := walkC.costSpec P (by includes) dec decVal hdecSpec depth o.statement o.proof
  have hdist : DistinctNodes tree (walk dec depth o.statement o.proof) :=
    distinctNodes_walk dec depth o.statement o.proof
  have hlen : (walk dec depth o.statement o.proof).length ≤ nodes := by
    obtain ⟨ns, hns, hnl⟩ := hat
    rw [Salted.length_eq_of_distinctNodes hdist hns]
    exact hnl
  have hwc := walkC_cost dec P decVal hdecSpec (by includes) nodes _ _ _ _
    (walkNodes_meets G X hKS hdec hX seed depth o size hroot hLs) depth o.statement o.proof
    ⟨by omega, fun m hm ↦ hm, Or.inl ⟨rfl, rfl, rfl⟩⟩ hlen
  -- the setup
  have hsetup := setupOfC.costSpec P (by includes) (ivInput G.program) seed r
  have hsetup_eq : setupOf (ivInput G.program) seed r = ⟨o.statement, o.proof, keyState seed, idx⟩ := by
    unfold setupOf; rw [hs, hp, hl]
  rw [hsetup_eq] at hsetup
  have hsc := setupOfC_cost P (by includes) (ivInput G.program) seed r size (indexLevels size)
    (indexLimbs (indexLevels size)) le_rfl (by have := list_fits size (le_refl size); omega)
    (limbs_le_indexLimbs _)
  -- the entry
  have hrun : RunsBody P 0
      [.constructor 0 [encodeValue seed, encodeValue depth, encodeValue r]]
      (encodeValue (walk dec depth o.statement o.proof)) _ := RunsBody.intro (treeProgram_entry G X)
    (Runs.case (k := 0) (fs := [encodeValue seed, encodeValue depth, encodeValue r]) (Runs.var rfl)
      rfl
      (Runs.letIn (Runs.call (RunsList.cons (Runs.val _) (RunsList.cons (Runs.var rfl)
          (RunsList.cons (Runs.var rfl) RunsList.nil))) hsetup)
        (Runs.case (k := 0) (fs := [encodeValue o.statement, encodeValue o.proof,
            encodeValue (keyState seed), encodeValue idx]) (Runs.var rfl) rfl
          (Runs.call (RunsList.cons (Runs.closure (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil))))
            (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl)
              RunsList.nil)))) hwalk))))
  refine ⟨walk dec depth o.statement o.proof, ?_, hdist⟩
  have hout := outputWithinBudget_of_runsBody (budget := saltedTreeBudget G X B C depth nodes size)
    hrun (by
      have e1 : setupOfC.costIdx = 1221 := rfl
      have e2 : walkC.costIdx = 1198 := rfl
      simp only [List.length_cons, List.length_nil, e1, e2] at hsc hwc ⊢
      unfold saltedTreeBudget
      omega)
  simp only [saltedTreeExtractor]
  rw [show treeExtractorInput seed depth (encodeValue r) =
    .constructor 0 [encodeValue seed, encodeValue depth, encodeValue r] from rfl, hout,
    Option.bind_some, decodeTree_encodeValue]

end

end Recursion.ErasureTree

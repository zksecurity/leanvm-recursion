/-
  Recursion.Salted.ProofInputs

  Properties of `proofInputs`: shape, length, weight, and why extending a list with a proof's
  opening inputs leaves no unlisted input on an accepted run.
-/

module

public import RecursionStatement.Salted.Statement
public import Recursion.SecondDigest.Shape
public import Recursion.Rom.Mono

/-!
# A proof's opening inputs

For a proof `π` whose openings have the accepted shape (`openingShaped`), `proofInputs seed π`
lists every byte string the verifier hashes in `π`'s openings under `keyedHash seed`.

* `openingShaped_of_acceptedShape`: every proof of the accepted shape satisfies `openingShaped`.
* `length_proofInputs_le`, `length_treeProofInputs_le`: at most `67584` inputs per proof.
* `mem_proofInputs_length`, `mem_proofInputs_ne_ivInput`: every input has length at most `512` and
  a multiple of `8`, so none equals a program's IV input (whose length is `1 mod 8`).
* `inputsWeight_proofInputs_le`: `inputsWeight (proofInputs seed π) ≤ 3 * 2 ^ 21`.
* **`not_unlisted_append_proofInputs`**: on an accepted run of the verifier with a second public
  digest under `keyedAnswers prog seed`, extending any list `L` with `proofInputs seed π` keeps
  the run accepted under `listedTable`, so `Unlisted` cannot hold.
* `collision_mono`, `wordComplete_mono`: `Collision` and `WordComplete` are monotone in the list.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Rom LeanVM.Wire

@[expose] public section

/-! ## Shape and lengths -/

theorem openingShaped_of_acceptedShape {π : Proof} (h : NodeExtractor.AcceptedShape π) :
    openingShaped π = true := by
  simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.phases_le, fun ph hph ↦ ?_⟩
  obtain ⟨hlen, hall⟩ := h.phases ph hph
  refine ⟨hlen, fun o ho ↦ ?_⟩
  obtain ⟨hl, hp, hi⟩ := hall o ho
  exact ⟨⟨hl, hp⟩, hi⟩

theorem length_wordBytes' (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

private theorem length_digestBytes' (d : Digest) : (digestBytes d).length = 32 := by
  simp [digestBytes]

theorem length_K_toBytes' (k : K) : k.toBytes.length = 8 := by simp [K.toBytes]

theorem length_climbInputs (seed : Digest) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      (climbInputs seed node q path).length = path.length
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbInputs, List.length_cons, length_climbInputs seed _ (q / 2) ss]

theorem length_openingInputs (seed : Digest) (o : Opening) :
    (openingInputs seed o).length = o.path.length + 1 := by
  simp [openingInputs, length_climbInputs]

theorem mem_climbInputs_length (seed : Digest) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) {x : Bytes},
      x ∈ climbInputs seed node q path → x.length = 64
  | _, _, [], _, hx => by simp [climbInputs] at hx
  | node, q, s :: ss, x, hx => by
    simp only [climbInputs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · split <;> simp [length_digestBytes']
    · exact mem_climbInputs_length seed _ (q / 2) ss hx

theorem mem_openingInputs_length (seed : Digest) {o : Opening} (hl : o.leaf.length ≤ 64)
    {x : Bytes} (hx : x ∈ openingInputs seed o) : x.length ≤ 512 ∧ x.length % 8 = 0 := by
  simp only [openingInputs, List.mem_cons] at hx
  rcases hx with rfl | hx
  · have hlen : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length := by
      simp [List.length_flatMap, length_K_toBytes', Nat.mul_comm]
    omega
  · have := mem_climbInputs_length seed _ o.leafIndex o.path hx
    omega

theorem mem_proofInputs_length (seed : Digest) (π : Proof) {x : Bytes}
    (hx : x ∈ proofInputs seed π) : x.length ≤ 512 ∧ x.length % 8 = 0 := by
  unfold proofInputs at hx
  split at hx
  · rename_i hs
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    simp only [List.mem_flatMap] at hx
    obtain ⟨ph, hph, o, ho, hxo⟩ := hx
    have ho' := (hs.2 ph hph).2 o ho
    exact mem_openingInputs_length seed ho'.1.1 hxo
  · simp at hx

theorem length_ivInput_mod (prog : LeanIsaProgram) : (ivInput prog).length % 8 = 1 := by
  have h9 : Verifier.versionTag.length = 9 := by
    simp [Verifier.versionTag]
    decide +kernel
  have hlen : (ivInput prog).length = 9 + 8 * (bytecodeWords prog).length := by
    simp only [ivInput, List.length_append, h9, List.length_flatMap, length_K_toBytes',
      List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  omega

theorem mem_proofInputs_ne_ivInput (prog : LeanIsaProgram) (seed : Digest) (π : Proof) {x : Bytes}
    (hx : x ∈ proofInputs seed π) : x ≠ ivInput prog := by
  intro he
  have h1 := (mem_proofInputs_length seed π hx).2
  have h2 := length_ivInput_mod prog
  rw [he] at h1
  omega

theorem length_flatMap_le {α β : Type} (f : α → List β) (B : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := length_flatMap_le f B l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

/-- **A proof's opening inputs number at most `67584`.** -/
theorem length_proofInputs_le (seed : Digest) (π : Proof) :
    (proofInputs seed π).length ≤ 67584 := by
  unfold proofInputs
  split
  · rename_i hs
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    have h1 := length_flatMap_le (fun ph : List Opening ↦ ph.flatMap (openingInputs seed))
      (256 * 33) π.openings fun ph hph ↦ by
        obtain ⟨hpl, hall⟩ := hs.2 ph hph
        have h2 := length_flatMap_le (openingInputs seed) 33 ph fun o ho ↦ by
          rw [length_openingInputs]
          have := (hall o ho).1.2
          omega
        exact h2.trans (Nat.mul_le_mul_right 33 hpl)
    have h3 : π.openings.length * (256 * 33) ≤ 8 * (256 * 33) :=
      Nat.mul_le_mul_right _ hs.1
    omega
  · simp

/-- **The opening inputs of a tree of `k` nodes number at most `67584 · k`.** -/
theorem length_treeProofInputs_le (seed : Digest) (tree : List TreeNode) :
    (treeProofInputs seed tree).length ≤ 67584 * tree.length := by
  rw [Nat.mul_comm]
  exact length_flatMap_le (fun n : TreeNode ↦ proofInputs seed n.proof) 67584 tree
    fun n _ ↦ length_proofInputs_le seed n.proof

/-! ## Weight -/

theorem inputsWeight_append (xs ys : List Bytes) :
    inputsWeight (xs ++ ys) = inputsWeight xs + inputsWeight ys := by
  simp [inputsWeight]

theorem inputsWeight_climbInputs (seed : Digest) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      inputsWeight (climbInputs seed node q path) = 67 * path.length
  | _, _, [] => by simp [climbInputs, inputsWeight]
  | node, q, s :: ss => by
    simp only [climbInputs, inputsWeight, List.map_cons, List.sum_cons, List.length_cons]
    have hlen : (if q % 2 = 0 then digestBytes node ++ digestBytes s
        else digestBytes s ++ digestBytes node).length = 64 := by
      split <;> simp [length_digestBytes']
    have ih := inputsWeight_climbInputs seed
      (keyedHash seed (if q % 2 = 0 then digestBytes node ++ digestBytes s
        else digestBytes s ++ digestBytes node)) (q / 2) ss
    unfold inputsWeight at ih
    omega

theorem inputsWeight_openingInputs_le (seed : Digest) {o : Opening} (hl : o.leaf.length ≤ 64)
    (hp : o.path.length ≤ 32) : inputsWeight (openingInputs seed o) ≤ 2659 := by
  simp only [openingInputs, inputsWeight, List.map_cons, List.sum_cons]
  have hlen : (o.leaf.flatMap K.toBytes).length = 8 * o.leaf.length := by
    simp [List.length_flatMap, length_K_toBytes', Nat.mul_comm]
  have hc := inputsWeight_climbInputs seed (keyedHash seed (o.leaf.flatMap K.toBytes))
    o.leafIndex o.path
  unfold inputsWeight at hc
  omega

theorem inputsWeight_flatMap_le {α : Type} (f : α → List Bytes) (B : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, inputsWeight (f a) ≤ B) →
      inputsWeight (l.flatMap f) ≤ l.length * B
  | [], _ => by simp [inputsWeight]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := inputsWeight_flatMap_le f B l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, inputsWeight_append, List.length_cons]
    nlinarith

/-- **The weight of a proof's opening inputs**: at most `3 · 2^21`. -/
theorem inputsWeight_proofInputs_le (seed : Digest) (π : Proof) :
    inputsWeight (proofInputs seed π) ≤ 3 * 2 ^ 21 := by
  unfold proofInputs
  split
  · rename_i hs
    simp only [openingShaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    have h1 := inputsWeight_flatMap_le (fun ph : List Opening ↦ ph.flatMap (openingInputs seed))
      (256 * 2659) π.openings fun ph hph ↦ by
        obtain ⟨hpl, hall⟩ := hs.2 ph hph
        have h2 := inputsWeight_flatMap_le (openingInputs seed) 2659 ph fun o ho ↦
          inputsWeight_openingInputs_le seed (hall o ho).1.1 (hall o ho).1.2
        exact h2.trans (Nat.mul_le_mul_right 2659 hpl)
    have h3 : π.openings.length * (256 * 2659) ≤ 8 * (256 * 2659) :=
      Nat.mul_le_mul_right _ hs.1
    exact h1.trans (h3.trans (by norm_num))
  · simp [inputsWeight]

/-! ## Option runs from total answers -/

section OptionOfId

variable (H : Bytes → Digest) (F : KeccakState → KeccakState)

theorem climbWithHash_option_of_id :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      climbWithHash (m := Option) (fun x ↦ some (H x)) node q path =
        some (climbWithHash (m := Id) H node q path)
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbWithHash]
    split <;> exact climbWithHash_option_of_id _ (q / 2) ss

theorem openOneWithHash_option_of_id (root : Digest) (ht w q : ℕ) (o : Opening) :
    openOneWithHash (m := Option) (fun x ↦ some (H x)) root ht w q o =
      some (openOneWithHash (m := Id) H root ht w q o) := by
  unfold openOneWithHash
  split
  · show (climbWithHash (m := Option) (fun x ↦ some (H x)) _ q o.path).bind _ = _
    rw [climbWithHash_option_of_id]
    rfl
  · rfl

theorem openAllWithHash_option_of_id (root : Digest) (ht w : ℕ) :
    ∀ (ps : List ℕ) (os : List Opening),
      openAllWithHash (m := Option) (fun x ↦ some (H x)) root ht w ps os =
        some (openAllWithHash (m := Id) H root ht w ps os)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: qs, o :: os => by
    simp only [openAllWithHash, bind, openOneWithHash_option_of_id, Option.bind_some]
    split
    · rw [openAllWithHash_option_of_id root ht w qs os]
      cases openAllWithHash (m := Id) H root ht w qs os <;> rfl
    · rfl

theorem openPhaseWithHash_option_of_id (root : Digest) (ht w : ℕ) (ps : List ℕ)
    (phase : List Opening) :
    openPhaseWithHash (m := Option) (fun x ↦ some (H x)) root ht w ps phase =
      some (openPhaseWithHash (m := Id) H root ht w ps phase) := by
  unfold openPhaseWithHash
  split
  · show (openAllWithHash (m := Option) (fun x ↦ some (H x)) root ht w ps phase).bind _ = _
    rw [openAllWithHash_option_of_id]
    cases openAllWithHash (m := Id) H root ht w ps phase <;> rfl
  · rfl

theorem absorb_option_of_id (sp : Sponge) (x : E) (tag : ℕ) :
    Compile.absorb (m := Option) (fun s ↦ some (F s)) sp x tag =
      some (Compile.absorb (m := Id) F sp x tag) := by
  unfold Compile.absorb
  split <;> rfl

theorem squeeze_option_of_id (sp : Sponge) :
    Compile.squeeze (m := Option) (fun s ↦ some (F s)) sp =
      some (Compile.squeeze (m := Id) F sp) := rfl

theorem runWithHash_option_of_id {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState),
      runWithHash (m := Option) (fun x ↦ some (H x)) (fun st ↦ some (F st)) p s =
        some (runWithHash (m := Id) H F p s)
  | .ret a, _ => rfl
  | .fail, _ => rfl
  | .read k, s => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons x xs =>
      simp only [bind, absorb_option_of_id, Option.bind_some]
      exact runWithHash_option_of_id (k x) _
  | .sample k, s => by
    simp only [runWithHash, bind, squeeze_option_of_id, Option.bind_some]
    exact runWithHash_option_of_id _ _
  | .grind bits k, s => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons n xs =>
      simp only [bind, absorb_option_of_id, squeeze_option_of_id, Option.bind_some]
      split
      · exact runWithHash_option_of_id k _
      · rfl
  | .commit ht w k, s => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons x0 rest =>
      cases rest with
      | nil => rfl
      | cons x1 xs =>
        simp only [bind, absorb_option_of_id, Option.bind_some]
        split
        · exact runWithHash_option_of_id k _
        · rfl
  | .query i ps k, s => by
    simp only [runWithHash]
    cases s.roots[i]? with
    | none => rfl
    | some r =>
      cases s.openings with
      | nil => rfl
      | cons phase rest =>
        simp only [bind, openPhaseWithHash_option_of_id, Option.bind_some]
        cases openPhaseWithHash (m := Id) H r.1 r.2.1 r.2.2 ps phase with
        | none => rfl
        | some rows => exact runWithHash_option_of_id (k rows) _

theorem runProofWithHash_option_of_id (p : VerifierProgram Bool) (seed : KeccakState) (π : Proof) :
    runProofWithHash (m := Option) (fun x ↦ some (H x)) (fun st ↦ some (F st)) p seed π =
      some (runProofWithHash (m := Id) H F p seed π) := by
  unfold runProofWithHash
  show (runWithHash (m := Option) (fun x ↦ some (H x)) (fun st ↦ some (F st)) p _).bind _ = _
  rw [runWithHash_option_of_id]
  rcases runWithHash (m := Id) H F p ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ with _ | ⟨b, s⟩
  · rfl
  · cases b <;> rfl

end OptionOfId

/-! ## Extending a list with `proofInputs` leaves no unlisted input -/

theorem climbWithHash_congr_inputs {H' : Bytes → Option Digest} {seed : Digest} :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      (∀ x ∈ climbInputs seed node q path, H' x = some (keyedHash seed x)) →
      climbWithHash (m := Option) H' node q path =
        some (climbWithHash (m := Id) (keyedHash seed) node q path)
  | _, _, [], _ => rfl
  | node, q, s :: ss, h => by
    have h1 := h (if q % 2 = 0 then digestBytes node ++ digestBytes s
        else digestBytes s ++ digestBytes node) (by simp [climbInputs])
    simp only [climbWithHash]
    split
    · next he =>
      simp only [he, ↓reduceIte] at h1
      simp only [bind, h1, Option.bind_some]
      exact climbWithHash_congr_inputs _ (q / 2) ss fun x hx ↦
        h x (by simp [climbInputs, he, hx])
    · next he =>
      simp only [he, ↓reduceIte] at h1
      simp only [bind, h1, Option.bind_some]
      exact climbWithHash_congr_inputs _ (q / 2) ss fun x hx ↦
        h x (by simp [climbInputs, he, hx])

theorem openOneWithHash_congr_inputs {H' : Bytes → Option Digest} {seed : Digest}
    (root : Digest) (ht w : ℕ) (o : Opening)
    (h : ∀ x ∈ openingInputs seed o, H' x = some (keyedHash seed x)) :
    openOneWithHash (m := Option) H' root ht w o.leafIndex o =
      some (openOneWithHash (m := Id) (keyedHash seed) root ht w o.leafIndex o) := by
  unfold openOneWithHash
  split
  · have hleaf := h (o.leaf.flatMap K.toBytes) (by simp [openingInputs])
    simp only [bind, hleaf, Option.bind_some]
    rw [climbWithHash_congr_inputs _ o.leafIndex o.path fun x hx ↦
      h x (by simp [openingInputs, hx])]
    rfl
  · rfl

theorem openAllWithHash_congr_inputs {H' : Bytes → Option Digest} {seed : Digest}
    (root : Digest) (ht w : ℕ) :
    ∀ (ps : List ℕ) (os : List Opening), os.map Opening.leafIndex = ps →
      (∀ o ∈ os, ∀ x ∈ openingInputs seed o, H' x = some (keyedHash seed x)) →
      openAllWithHash (m := Option) H' root ht w ps os =
        some (openAllWithHash (m := Id) (keyedHash seed) root ht w ps os)
  | [], [], _, _ => rfl
  | [], _ :: _, hps, _ => by simp at hps
  | _ :: _, [], hps, _ => by simp at hps
  | q :: qs, o :: os, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    obtain ⟨rfl, hqs⟩ := hps
    simp only [openAllWithHash, bind, openOneWithHash_congr_inputs root ht w o
      (h o List.mem_cons_self), Option.bind_some]
    split
    · rw [openAllWithHash_congr_inputs root ht w qs os hqs fun o' ho ↦
        h o' (List.mem_cons_of_mem _ ho)]
      cases openAllWithHash (m := Id) (keyedHash seed) root ht w qs os <;> rfl
    · rfl

theorem openPhaseWithHash_congr_inputs {H' : Bytes → Option Digest} {seed : Digest}
    (root : Digest) (ht w : ℕ) (ps : List ℕ) (phase : List Opening)
    (h : ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, H' x = some (keyedHash seed x)) :
    openPhaseWithHash (m := Option) H' root ht w ps phase =
      some (openPhaseWithHash (m := Id) (keyedHash seed) root ht w ps phase) := by
  unfold openPhaseWithHash
  split
  · next hc =>
    show (openAllWithHash (m := Option) H' root ht w ps phase).bind _ = _
    rw [openAllWithHash_congr_inputs root ht w ps phase hc.2 h]
    cases openAllWithHash (m := Id) (keyedHash seed) root ht w ps phase <;> rfl
  · rfl

theorem runWithHash_congr_inputs {H' : Bytes → Option Digest} {seed : Digest} {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState),
      (∀ ph ∈ s.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o, H' x = some (keyedHash seed x)) →
      runWithHash (m := Option) H' (fun st ↦ some (keccakF1600 st)) p s =
        some (runWithHash (m := Id) (keyedHash seed) keccakF1600 p s)
  | .ret a, _, _ => rfl
  | .fail, _, _ => rfl
  | .read k, s, h => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons x xs =>
      simp only [bind, absorb_option_of_id, Option.bind_some]
      exact runWithHash_congr_inputs (k x) _ h
  | .sample k, s, h => by
    simp only [runWithHash, bind, squeeze_option_of_id, Option.bind_some]
    exact runWithHash_congr_inputs _ _ h
  | .grind bits k, s, h => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons n xs =>
      simp only [bind, absorb_option_of_id, squeeze_option_of_id, Option.bind_some]
      split
      · exact runWithHash_congr_inputs k _ h
      · rfl
  | .commit ht w k, s, h => by
    simp only [runWithHash]
    cases s.stream with
    | nil => rfl
    | cons x0 rest =>
      cases rest with
      | nil => rfl
      | cons x1 xs =>
        simp only [bind, absorb_option_of_id, Option.bind_some]
        split
        · exact runWithHash_congr_inputs k _ h
        · rfl
  | .query i ps k, s, h => by
    simp only [runWithHash]
    cases s.roots[i]? with
    | none => rfl
    | some r =>
      cases hs : s.openings with
      | nil => rfl
      | cons phase rest =>
        have hph : ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, H' x = some (keyedHash seed x) :=
          h phase (by rw [hs]; exact List.mem_cons_self)
        have hrest : ∀ ph ∈ rest, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o,
            H' x = some (keyedHash seed x) :=
          fun ph hmem ↦ h ph (by rw [hs]; exact List.mem_cons_of_mem _ hmem)
        simp only [bind, openPhaseWithHash_congr_inputs r.1 r.2.1 r.2.2 ps phase hph,
          Option.bind_some]
        cases openPhaseWithHash (m := Id) (keyedHash seed) r.1 r.2.1 r.2.2 ps phase with
        | none => rfl
        | some rows => exact runWithHash_congr_inputs (k rows) _ hrest

/-- **Extending a list with `proofInputs` preserves acceptance** for the verifier with a second
public digest under `keyedAnswers prog seed`. -/
theorem accepted_listed_append_proofInputs (prog : LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) (seed : Digest) (L : List Bytes) (π : Proof)
    (hacc : Accepted (SecondDigest.seededSecondDigest prog input) (keyedAnswers prog seed)
      keccakPermAnswers π) :
    Accepted (SecondDigest.seededSecondDigest prog input)
      (listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π))
      keccakPermAnswers π := by
  let Htot : Bytes → Digest := fun x ↦ if x = ivInput prog then seed else keyedHash seed x
  have hka : keyedAnswers prog seed = fun x ↦ some (Htot x) := by
    funext x; unfold keyedAnswers Htot; split <;> rfl
  have hkp : keccakPermAnswers = fun st ↦ some (keccakF1600 st) := rfl
  set initSt : KeccakState :=
    keccakF1600 (SecondDigest.seedInput₂ seed (publicInputDigest input.first)
      (publicInputDigest input.second))
  have hseedFull : (SecondDigest.seedOf₂ prog input).run (keyedAnswers prog seed)
      keccakPermAnswers = some initSt := by
    have hiv : keyedAnswers prog seed (ivInput prog) = some seed := by simp [keyedAnswers]
    simp only [SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, Seed.run, Seed.hsRun, ivInput]
      at hiv ⊢
    simp [hiv, keccakPermAnswers, initSt]
  have hseedListed : (SecondDigest.seedOf₂ prog input).run
      (listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π))
      keccakPermAnswers = some initSt := by
    have hiv : listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π) (ivInput prog) =
        some seed := by
      simp [listedTable, listedAnswers, keyedAnswers]
    simp only [SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, Seed.run, Seed.hsRun, ivInput]
      at hiv ⊢
    simp [hiv, keccakPermAnswers, initSt]
  have hacc_opt : runProofWithHash (m := Option) (keyedAnswers prog seed) keccakPermAnswers
      (SecondDigest.programOf₂ prog input) initSt π = some true := by
    unfold Accepted Rom.verify at hacc
    change ((SecondDigest.seedOf₂ prog input).run (keyedAnswers prog seed)
      keccakPermAnswers).bind _ = some true at hacc
    rw [hseedFull, Option.bind_some] at hacc
    exact hacc
  have hacc_id : runProofWithHash (m := Id) Htot keccakF1600
      (SecondDigest.programOf₂ prog input) initSt π = true := by
    rw [hka, hkp, runProofWithHash_option_of_id] at hacc_opt
    exact Option.some.inj hacc_opt
  have hshape : NodeExtractor.AcceptedShape π :=
    NodeExtractor.verifier₂_shape Htot keccakF1600 (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second) initSt π hacc_id
  have hshaped : openingShaped π = true := openingShaped_of_acceptedShape hshape
  have hmem_pi : ∀ ph ∈ π.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o,
      x ∈ proofInputs seed π := by
    intro ph hph o ho x hx
    simp only [proofInputs, hshaped, ↓reduceIte, List.mem_flatMap]
    exact ⟨ph, hph, o, ho, hx⟩
  have hH_eq : ∀ ph ∈ π.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o,
      listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π) x =
        some (keyedHash seed x) := by
    intro ph hph o ho x hx
    have hxp := hmem_pi ph hph o ho x hx
    have hne := mem_proofInputs_ne_ivInput prog seed π hxp
    simp only [listedTable, listedAnswers, List.mem_cons, List.mem_append, hxp, or_true, ↓reduceIte,
      keyedAnswers, hne]
  have hHtot_eq : ∀ ph ∈ π.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o,
      keyedAnswers prog seed x = some (keyedHash seed x) := by
    intro ph hph o ho x hx
    have hne := mem_proofInputs_ne_ivInput prog seed π (hmem_pi ph hph o ho x hx)
    simp [keyedAnswers, hne]
  have hrun_full := runWithHash_congr_inputs (H' := keyedAnswers prog seed) (seed := seed)
    (SecondDigest.programOf₂ prog input) ⟨⟨initSt, []⟩, π.stream, π.openings, []⟩ hHtot_eq
  have hrun_listed := runWithHash_congr_inputs
    (H' := listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π)) (seed := seed)
    (SecondDigest.programOf₂ prog input) ⟨⟨initSt, []⟩, π.stream, π.openings, []⟩ hH_eq
  unfold Accepted Rom.verify
  change ((SecondDigest.seedOf₂ prog input).run _ keccakPermAnswers).bind _ = some true
  rw [hseedListed, Option.bind_some]
  unfold runProofWithHash at hacc_opt ⊢
  change (runWithHash (m := Option) (keyedAnswers prog seed)
      (fun st ↦ some (keccakF1600 st)) _ _).bind _ = some true at hacc_opt
  change (runWithHash (m := Option)
      (listedTable prog (keyedAnswers prog seed) (L ++ proofInputs seed π))
      (fun st ↦ some (keccakF1600 st)) _ _).bind _ = some true
  rw [hrun_listed, ← hrun_full]
  exact hacc_opt

/-- **No unlisted input on `L ++ proofInputs seed π`** for the verifier with a second public
digest under `keyedAnswers prog seed`. -/
theorem not_unlisted_append_proofInputs (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)
    (seed : Digest) (L : List Bytes) (π : Proof) :
    ¬ Unlisted (SecondDigest.seededSecondDigest prog input) (keyedAnswers prog seed)
      keccakPermAnswers (L ++ proofInputs seed π) π :=
  fun ⟨hacc, hna⟩ ↦ hna (accepted_listed_append_proofInputs prog input seed L π hacc)

/-! ## Monotonicity on larger lists -/

/-- **A collision on a list is a collision on any larger list.** -/
theorem collision_mono {prog : LeanIsaProgram} {hash : Bytes → Option Digest} {L L' : List Bytes}
    (hL : L ⊆ L') (hc : Collision prog hash L) : Collision prog hash L' := by
  obtain ⟨x, hx, y, hy, hne, d, hxd, hyd⟩ := hc
  refine ⟨x, ?_, y, ?_, hne, d, hxd, hyd⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hL hx)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hL hy)

/-- **A complete word on a list is complete on any larger list**, when the listed run accepts. -/
theorem wordComplete_mono (V : SeededVerifier) {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L L' : List Bytes} {π : Proof} {i : ℕ}
    (hL : L ⊆ L') (hl : Accepted V (listedTable V.prog hash L) perm π)
    (hW : WordComplete V hash perm L π i) : WordComplete V hash perm L' π i := by
  have hle : ∀ x v, listedTable V.prog hash L x = some v →
      listedTable V.prog hash L' x = some v := by
    intro x v hx
    unfold listedTable listedAnswers at hx ⊢
    by_cases h1 : x ∈ ivInput V.prog :: L
    · have h2 : x ∈ ivInput V.prog :: L' := by
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hL h1)
      simp only [h1, ↓reduceIte] at hx
      simp only [h2, ↓reduceIte, hx]
    · simp only [h1, ↓reduceIte] at hx
      cases hx
  have hroots : listedRoots V hash perm L' π = listedRoots V hash perm L π := by
    unfold Accepted Rom.verify at hl
    obtain ⟨seed, hseed, hrun⟩ := Option.bind_eq_some_iff.mp hl
    unfold runProofWithHash at hrun
    obtain ⟨res, hrun', hres⟩ := Option.bind_eq_some_iff.mp hrun
    rcases res with _ | ⟨b, s⟩
    · simp at hres
    have hseed' : V.seed.run (listedTable V.prog hash L') perm = some seed :=
      Recursion.Rom.seedRun_mono hle (fun _ _ h ↦ h) hseed
    have hrun'' := Recursion.Rom.runWithHash_mono hle (fun _ _ h ↦ h) _ _ hrun'
    unfold listedRoots
    rw [hseed, hseed']
    dsimp only
    rw [hrun', hrun'']
  obtain ⟨r, hri, hc⟩ := hW
  refine ⟨r, hroots ▸ hri, fun p hp ↦ ?_⟩
  obtain ⟨o, ho⟩ := hc p hp
  exact ⟨o, openOne_mono hle ho⟩

end
end Recursion.Salted

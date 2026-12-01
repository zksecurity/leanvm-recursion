/-
  Recursion.Salted.PlainAware

  Awareness on the plain list, without the proofs' opening inputs: it gives the extracted tree and
  awareness; and `proofInputsWith` at Keccak's answers.
-/

module

public import RecursionStatement.Salted.Event
public import RecursionStatement.Salted.Ideal
public import Recursion.Salted.ProofInputs
public import Recursion.Salted.Ideal.Keccak
public import Recursion.Rom.Mono

/-!
# Awareness on the plain list

`AwareFor` reads the list at a node extended with the hash inputs of the node's proof's openings
(`proofInputs`). `PlainAwareFor` is the same condition on the list alone, with the condition that
the list explains every accepted run of the verifier at a node of the tree extracted from the list
alone (`plainExtractedTree`).

* **`proofInputsWith_keccak`**, **`breaksAwarenessWith_keccak`**: at `keccakAnswers`,
  `proofInputsWith` is `proofInputs`, so `BreaksAwarenessWith` is `BreaksAwarenessAt` at one proof.
* **`proofInputs_subset_of_accepted_listed`**: an accepted run of the verifier with a second public
  digest consumes every phase and every opening of `π.openings`, so when it accepts under
  `listedTable prog (keyedAnswers prog seed) L`, every element of `proofInputs seed π` is in `L`.
* **`plainExtractedTree_eq_extractedTree`**, **`plainAwareFor_imp_awareFor`**: for an output with
  `PlainAwareFor`, the tree extracted from the list alone is `extractedTree`, and `AwareFor` holds.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Node

@[expose] public section

/-! ## Agreement of `proofInputsWith` at the deployed Keccak -/

theorem climbInputsWith_keccak (seed : Digest) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest),
      climbInputsWith keccakAnswers seed node q path = climbInputs seed node q path
  | _, _, [] => rfl
  | node, q, s :: ss => by
    simp only [climbInputsWith, climbInputs, keyedHashWith, keccakAnswers, keyedHash]
    rw [climbInputsWith_keccak seed]

theorem openingInputsWith_keccak (seed : Digest) (o : Opening) :
    openingInputsWith keccakAnswers seed o = openingInputs seed o := by
  simp only [openingInputsWith, openingInputs, keyedHashWith, keccakAnswers, keyedHash]
  rw [climbInputsWith_keccak]

/-- **At `keccakAnswers`, `proofInputsWith` is `proofInputs`.** -/
theorem proofInputsWith_keccak (seed : Digest) (π : Proof) :
    proofInputsWith keccakAnswers seed π = proofInputs seed π := by
  unfold proofInputsWith proofInputs
  split
  · exact List.flatMap_congr fun ph _ ↦ List.flatMap_congr fun o _ ↦
      openingInputsWith_keccak seed o
  · rfl

/-- **At the deployed Keccak, `BreaksAwarenessWith` is `QueryPassIncomplete` on the list extended
with `proofInputs`.** -/
theorem breaksAwarenessWith_keccak (G : SaltedGuest) (salt : Salt) (L : Digest → List Bytes)
    (records : ProofRecords) :
    BreaksAwarenessWith keccakAnswers keccakPermAnswers G salt L records ↔
      let seed := seedOfSalt G.program salt
      let answers := keyedAnswers G.program seed
      ∃ r ∈ records.proofs,
        let input := nodeInputAt seed r.1 r.2.1
        QueryPassIncomplete (SecondDigest.seededSecondDigest G.program input) answers
          keccakPermAnswers (L seed ++ proofInputs seed r.2.2) r.2.2 := by
  simp only [BreaksAwarenessWith, seedWith_keccak, Option.some.injEq, exists_eq_left',
    statementDigestWith_keccak, keyedAnswersWith_keccak, proofInputsWith_keccak, nodeInputAt]

/-! ## Every opening input of an accepted listed run is in the list -/

private theorem listedTable_keyed_some {prog : LeanIsaProgram} {seed : Digest} {L : List Bytes}
    {x : Bytes} {d : Digest} (hne : x ≠ ivInput prog)
    (h : listedTable prog (keyedAnswers prog seed) L x = some d) :
    x ∈ L ∧ d = keyedHash seed x := by
  simp only [listedTable, listedAnswers, List.mem_cons, hne, false_or] at h
  split at h
  · rename_i hmem
    simp only [keyedAnswers, hne, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hmem, h.symm⟩
  · cases h

private theorem climbWithHash_listed_mem {prog : LeanIsaProgram} {seed : Digest}
    {L : List Bytes} :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) {top : Digest},
      (∀ x ∈ climbInputs seed node q path, x ≠ ivInput prog) →
      climbWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) node q path =
        some top →
      ∀ x ∈ climbInputs seed node q path, x ∈ L
  | _, _, [], _, _, _, x, hx => by simp [climbInputs] at hx
  | node, q, s :: ss, top, hne, hc, x, hx => by
    let inp := if q % 2 = 0 then digestBytes node ++ digestBytes s
      else digestBytes s ++ digestBytes node
    have hinp_ne : inp ≠ ivInput prog := hne inp (by simp [climbInputs, inp])
    simp only [climbWithHash] at hc
    have hc' : ((listedTable prog (keyedAnswers prog seed) L inp).bind fun parent ↦
        climbWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) parent
          (q / 2) ss) = some top := by
      split_ifs at hc with hq
      · simpa [inp, hq] using hc
      · simpa [inp, hq] using hc
    rcases hH : listedTable prog (keyedAnswers prog seed) L inp with _ | parent
    · rw [hH] at hc'; simp at hc'
    · rw [hH, Option.bind_some] at hc'
      obtain ⟨hmem, rfl⟩ := listedTable_keyed_some hinp_ne hH
      simp only [climbInputs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hmem
      · exact climbWithHash_listed_mem (keyedHash seed inp) (q / 2) ss
          (fun y hy ↦ hne y (by simp [climbInputs, inp, hy])) hc' x hx

private theorem openOneWithHash_listed_mem {prog : LeanIsaProgram} {seed : Digest}
    {L : List Bytes} {root : Digest} {height width q : ℕ} {o : Opening} (hq : q = o.leafIndex)
    (hne : ∀ x ∈ openingInputs seed o, x ≠ ivInput prog)
    (ho : openOneWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
      root height width q o = some true) :
    ∀ x ∈ openingInputs seed o, x ∈ L := by
  subst hq
  unfold openOneWithHash at ho
  split at ho
  · change ((listedTable prog (keyedAnswers prog seed) L (o.leaf.flatMap K.toBytes)).bind
      fun leafDigest ↦ (climbWithHash (m := Option)
        (listedTable prog (keyedAnswers prog seed) L) leafDigest o.leafIndex o.path).bind
        fun top ↦ some (decide (top.toList = root.toList))) = some true at ho
    rcases hL : listedTable prog (keyedAnswers prog seed) L (o.leaf.flatMap K.toBytes) with
      _ | leafDigest
    · rw [hL] at ho; simp at ho
    · rw [hL, Option.bind_some] at ho
      have hleaf_ne : o.leaf.flatMap K.toBytes ≠ ivInput prog :=
        hne _ (by simp [openingInputs])
      obtain ⟨hmem, rfl⟩ := listedTable_keyed_some hleaf_ne hL
      rcases hc : climbWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
          (keyedHash seed (o.leaf.flatMap K.toBytes)) o.leafIndex o.path with _ | top
      · rw [hc] at ho; simp at ho
      · intro x hx
        simp only [openingInputs, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hmem
        · exact climbWithHash_listed_mem _ _ _
            (fun y hy ↦ hne y (by simp [openingInputs, hy])) hc x hx
  · simp [pure] at ho

private theorem openAllWithHash_listed_mem {prog : LeanIsaProgram} {seed : Digest}
    {L : List Bytes} {root : Digest} {height width : ℕ} :
    ∀ (phase : List Opening) {rows : List (List K)} {rest : List Opening},
      (∀ o ∈ phase, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog) →
      openAllWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
        root height width (phase.map Opening.leafIndex) phase = some (some (rows, rest)) →
      ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, x ∈ L
  | [], _, _, _, _, o, ho => by simp at ho
  | o₀ :: os, rows, rest, hne, hall, o, ho => by
    simp only [List.map_cons, openAllWithHash] at hall
    change ((openOneWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
      root height width o₀.leafIndex o₀).bind fun b ↦
      if b = true then
        (openAllWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
          root height width (os.map Opening.leafIndex) os).bind fun r ↦
          some (r.map fun p ↦ (o₀.leaf :: p.1, p.2))
      else some none) = some (some (rows, rest)) at hall
    rcases h1 : openOneWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
        root height width o₀.leafIndex o₀ with _ | b
    · rw [h1] at hall; simp at hall
    · rw [h1, Option.bind_some] at hall
      cases b with
      | false => simp at hall
      | true =>
        simp only [↓reduceIte] at hall
        rcases h2 : openAllWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
            root height width (os.map Opening.leafIndex) os with _ | r
        · rw [h2] at hall; simp at hall
        · rw [h2, Option.bind_some] at hall
          rcases r with _ | ⟨rows', rest'⟩
          · simp at hall
          · simp only [List.mem_cons] at ho
            rcases ho with rfl | ho
            · exact openOneWithHash_listed_mem rfl (hne o List.mem_cons_self) h1
            · exact openAllWithHash_listed_mem os
                (fun o' ho' ↦ hne o' (List.mem_cons_of_mem _ ho')) h2 o ho

private theorem openPhaseWithHash_listed_mem {prog : LeanIsaProgram} {seed : Digest}
    {L : List Bytes} {root : Digest} {height width : ℕ} {ps : List ℕ} {phase : List Opening}
    {rows : List (List K)}
    (hne : ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog)
    (hph : openPhaseWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
      root height width ps phase = some (some rows)) :
    ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, x ∈ L := by
  unfold openPhaseWithHash at hph
  split at hph
  · rename_i hcond
    rcases hcond with ⟨_, rfl⟩
    change ((openAllWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
      root height width (phase.map Opening.leafIndex) phase).bind fun r ↦
      match r with | some (rs, _) => some (some rs) | none => some none) =
      some (some rows) at hph
    rcases hall : openAllWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
        root height width (phase.map Opening.leafIndex) phase with _ | r
    · rw [hall] at hph; simp at hph
    · rw [hall, Option.bind_some] at hph
      rcases r with _ | ⟨rs, rest⟩
      · simp at hph
      · exact openAllWithHash_listed_mem phase hne hall
  · simp [pure] at hph

private theorem runWithHash_listed_mem {prog : LeanIsaProgram} {seed : Digest}
    {L : List Bytes} {F : KeccakState → Option KeccakState} {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (a : α) (s' : VerifierProgramState),
      (∀ ph ∈ s.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog) →
      runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) F p s =
        some (some (a, s')) →
      ∃ consumed, s.openings = consumed ++ s'.openings ∧
        ∀ ph ∈ consumed, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o, x ∈ L
  | .ret _, s, a, s', _, h => by
    simp only [runWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨[], rfl, by simp⟩
  | .fail, _, _, _, _, h => by simp [runWithHash, pure] at h
  | .read k, s, a, s', hne, h => by
    simp only [runWithHash] at h
    cases hs : s.stream with
    | nil => rw [hs] at h; simp [pure] at h
    | cons x xs =>
      rw [hs] at h
      change ((absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
        runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) F (k x)
          { s with sponge := sp, stream := xs }) = some (some (a, s')) at h
      rcases ha : absorb (m := Option) F s.sponge x dsObserve with _ | sp
      · rw [ha] at h; simp at h
      · rw [ha, Option.bind_some] at h
        exact runWithHash_listed_mem (k x) { s with sponge := sp, stream := xs } a s' hne h
  | .sample k, s, a, s', hne, h => by
    simp only [runWithHash] at h
    change ((squeeze (m := Option) F s.sponge).bind fun r ↦
      runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) F (k r.1)
        { s with sponge := r.2 }) = some (some (a, s')) at h
    rcases hsq : squeeze (m := Option) F s.sponge with _ | ⟨c, sp⟩
    · rw [hsq] at h; simp at h
    · rw [hsq, Option.bind_some] at h
      exact runWithHash_listed_mem (k c) { s with sponge := sp } a s' hne h
  | .grind bits k, s, a, s', hne, h => by
    simp only [runWithHash] at h
    cases hs : s.stream with
    | nil => rw [hs] at h; simp [pure] at h
    | cons n xs =>
      rw [hs] at h
      change ((absorb (m := Option) F s.sponge n dsPowNonce).bind fun sp ↦
        (squeeze (m := Option) F sp).bind fun r ↦
          if powOk bits r.1 then
            runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L) F k
              { s with sponge := r.2, stream := xs }
          else some none) = some (some (a, s')) at h
      rcases ha : absorb (m := Option) F s.sponge n dsPowNonce with _ | sp
      · rw [ha] at h; simp at h
      · rw [ha, Option.bind_some] at h
        rcases hsq : squeeze (m := Option) F sp with _ | ⟨c, sp'⟩
        · rw [hsq] at h; simp at h
        · rw [hsq, Option.bind_some] at h
          split at h
          · exact runWithHash_listed_mem k { s with sponge := sp', stream := xs } a s' hne h
          · simp at h
  | .commit ht w k, s, a, s', hne, h => by
    simp only [runWithHash] at h
    cases hs : s.stream with
    | nil => rw [hs] at h; simp [pure] at h
    | cons x0 rest0 =>
      cases rest0 with
      | nil => rw [hs] at h; simp [pure] at h
      | cons x1 xs =>
        rw [hs] at h
        change ((absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
          (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
            match digestFromHalves (x0, x1) with
            | some root => runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
                F k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht, w)] }
            | none => some none) = some (some (a, s')) at h
        rcases ha0 : absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
        · rw [ha0] at h; simp at h
        · rw [ha0, Option.bind_some] at h
          rcases ha1 : absorb (m := Option) F sp0 x1 dsObserve with _ | sp1
          · rw [ha1] at h; simp at h
          · rw [ha1, Option.bind_some] at h
            rcases hd : digestFromHalves (x0, x1) with _ | root
            · rw [hd] at h; simp at h
            · rw [hd] at h
              exact runWithHash_listed_mem k
                { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, ht, w)] }
                a s' hne h
  | .query i ps k, s, a, s', hne, h => by
    simp only [runWithHash] at h
    rcases hr : s.roots[i]? with _ | ⟨root, ht, w⟩
    · rw [hr] at h; simp [pure] at h
    · rw [hr] at h
      cases ho : s.openings with
      | nil => rw [ho] at h; simp [pure] at h
      | cons phase rest =>
        rw [ho] at h
        change ((openPhaseWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
          root ht w ps phase).bind fun r ↦
            match r with
            | some rows => runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
                F (k rows) { s with openings := rest }
            | none => some none) = some (some (a, s')) at h
        rcases hph : openPhaseWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
            root ht w ps phase with _ | r
        · rw [hph] at h; simp at h
        · rw [hph, Option.bind_some] at h
          rcases r with _ | rows
          · simp at h
          · have hne_ph : ∀ o ∈ phase, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog :=
              hne phase (by rw [ho]; exact List.mem_cons_self)
            have hne_rest : ∀ ph ∈ rest, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog :=
              fun ph hmem ↦ hne ph (by rw [ho]; exact List.mem_cons_of_mem _ hmem)
            have hmem_ph := openPhaseWithHash_listed_mem hne_ph hph
            obtain ⟨consumed, hrest, hmem_rest⟩ :=
              runWithHash_listed_mem (k rows) { s with openings := rest } a s' hne_rest h
            refine ⟨phase :: consumed, ?_, ?_⟩
            · simp only [List.cons_append]; exact congrArg (phase :: ·) hrest
            · intro ph hmem
              rcases List.mem_cons.1 hmem with rfl | hmem
              · exact hmem_ph
              · exact hmem_rest ph hmem

/-- **If the verifier accepts under the listed table of `L`, every input in `proofInputs seed π`
is already in `L`.** -/
theorem proofInputs_subset_of_accepted_listed (prog : LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) (seed : Digest) (L : List Bytes) (π : Proof)
    (hacc : Accepted (SecondDigest.seededSecondDigest prog input)
      (listedTable prog (keyedAnswers prog seed) L) keccakPermAnswers π) :
    ∀ x ∈ proofInputs seed π, x ∈ L := by
  by_cases hsh : openingShaped π = true
  · have hne : ∀ ph ∈ π.openings, ∀ o ∈ ph, ∀ x ∈ openingInputs seed o, x ≠ ivInput prog := by
      intro ph hph o ho x hx
      refine mem_proofInputs_ne_ivInput prog seed π ?_
      simp only [proofInputs, hsh, ↓reduceIte, List.mem_flatMap]
      exact ⟨ph, hph, o, ho, hx⟩
    unfold Accepted Rom.verify at hacc
    change ((SecondDigest.seedOf₂ prog input).run
      (listedTable prog (keyedAnswers prog seed) L) keccakPermAnswers).bind _ = some true at hacc
    rcases hs : (SecondDigest.seedOf₂ prog input).run
        (listedTable prog (keyedAnswers prog seed) L) keccakPermAnswers with _ | st
    · rw [hs] at hacc; simp at hacc
    · rw [hs, Option.bind_some] at hacc
      unfold runProofWithHash at hacc
      change (runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
        keccakPermAnswers (SecondDigest.programOf₂ prog input)
        ⟨⟨st, []⟩, π.stream, π.openings, []⟩).bind _ = some true at hacc
      rcases hr : runWithHash (m := Option) (listedTable prog (keyedAnswers prog seed) L)
          keccakPermAnswers (SecondDigest.programOf₂ prog input)
          ⟨⟨st, []⟩, π.stream, π.openings, []⟩ with _ | r
      · rw [hr] at hacc; simp at hacc
      · rw [hr, Option.bind_some] at hacc
        rcases r with _ | ⟨b, s'⟩
        · simp at hacc
        · cases b with
          | false => simp at hacc
          | true =>
            have hemp : s'.openings = [] := by
              have h' : (s'.stream.isEmpty && s'.openings.isEmpty) = true := Option.some.inj hacc
              simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
              exact h'.2
            obtain ⟨consumed, hcons, hmem⟩ :=
              runWithHash_listed_mem (SecondDigest.programOf₂ prog input)
                ⟨⟨st, []⟩, π.stream, π.openings, []⟩ true s' hne hr
            rw [hemp, List.append_nil] at hcons
            intro x hx
            simp only [proofInputs, hsh, ↓reduceIte, List.mem_flatMap] at hx
            obtain ⟨ph, hph, o, ho, hxo⟩ := hx
            exact hmem ph (hcons ▸ hph) o ho x hxo
  · intro x hx
    simp [proofInputs, hsh] at hx

/-! ## Membership invariance of `listedTable` and `listIndex`, and soundness of `replayHistory` -/

theorem listedTable_eq_of_mem_iff (prog : LeanIsaProgram) (H : Bytes → Option Digest)
    {L₁ L₂ : List Bytes} (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    listedTable prog H L₁ = listedTable prog H L₂ := by
  funext x
  simp only [listedTable, listedAnswers, List.mem_cons, h]

private theorem preimage_eq_some_iff (pairs : List (Bytes × Digest)) (d : Digest) (len : ℕ)
    (x : Bytes) :
    Extraction.preimage pairs d len = some x ↔
      (∃ d', (x, d') ∈ pairs ∧ d'.toList = d.toList ∧ x.length = len) ∧
        ∀ p' ∈ pairs, p'.2.toList = d.toList → p'.1.length = len → p'.1 = x := by
  let hit : Bytes × Digest → Bool := fun p ↦
    decide (p.2.toList = d.toList) && decide (p.1.length = len)
  have hhit : ∀ p, hit p = true ↔ p.2.toList = d.toList ∧ p.1.length = len := fun p ↦ by
    simp [hit]
  have hdef : Extraction.preimage pairs d len =
      match pairs.find? hit with
      | none => none
      | some p => if pairs.all (fun p' ↦ !hit p' || decide (p'.1 = p.1)) then some p.1 else none :=
    rfl
  rw [hdef]
  constructor
  · intro h
    rcases hf : pairs.find? hit with _ | p
    · rw [hf] at h; simp at h
    · rw [hf] at h
      dsimp only at h
      split at h
      · rename_i hall
        cases h
        have hpm := List.mem_of_find?_eq_some hf
        have hph := (hhit p).1 (List.find?_some hf)
        refine ⟨⟨p.2, hpm, hph.1, hph.2⟩, fun p' hp' hd' hl' ↦ ?_⟩
        have h1 := List.all_eq_true.1 hall p' hp'
        have hp'h : hit p' = true := (hhit p').2 ⟨hd', hl'⟩
        simp only [hp'h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
        exact h1
      · cases h
  · rintro ⟨⟨d', hmem, hd', hlen'⟩, huniq⟩
    have hex : ∃ p ∈ pairs, hit p = true := ⟨(x, d'), hmem, (hhit (x, d')).2 ⟨hd', hlen'⟩⟩
    obtain ⟨p, hf⟩ : ∃ p, pairs.find? hit = some p := by
      rcases h : pairs.find? hit with _ | p
      · obtain ⟨q, hqm, hqh⟩ := hex
        exact absurd (List.find?_eq_none.1 h q hqm) (by simp [hqh])
      · exact ⟨p, rfl⟩
    rw [hf]
    dsimp only
    have hpm := List.mem_of_find?_eq_some hf
    have hph := (hhit p).1 (List.find?_some hf)
    have hp1 : p.1 = x := huniq p hpm hph.1 hph.2
    have hall : pairs.all (fun p' ↦ !hit p' || decide (p'.1 = p.1)) = true := by
      rw [List.all_eq_true]
      intro p' hp'
      by_cases hh : hit p' = true
      · have h' := (hhit p').1 hh
        simp only [hh, Bool.not_true, Bool.false_or, decide_eq_true_eq]
        rw [hp1]
        exact huniq p' hp' h'.1 h'.2
      · simp [hh]
    rw [ite_eq_left hall, hp1]

theorem listIndex_eq_of_mem_iff (H : Bytes → Option Digest) {L₁ L₂ : List Bytes}
    (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : listIndex H L₁ = listIndex H L₂ := by
  funext d len
  have hpairs : ∀ p, p ∈ Extraction.answerPairs H L₁ ↔ p ∈ Extraction.answerPairs H L₂ := by
    intro p
    simp only [Extraction.answerPairs, List.mem_filterMap, Option.map_eq_some_iff, h]
  refine Option.ext fun x ↦ ?_
  simp only [listIndex, preimage_eq_some_iff, hpairs]

private theorem xrunWith_imp_runWithHash {H : Bytes → Option Digest}
    {F : KeccakState → Option KeccakState} {word : Digest → ℕ → ℕ → Word} {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev)
      {a : α} {s' : VerifierProgramState} {h' : List Ev},
      xrunWith H F word p s h = some (a, s', h') →
      runWithHash (m := Option) H F p s = some (some (a, s'))
  | .ret _, _, _, _, _, _, hx => by
    simp only [xrunWith, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, _⟩
    rfl
  | .fail, _, _, _, _, _, hx => by simp [xrunWith] at hx
  | .read k, s, h, a, s', h', hx => by
    simp only [xrunWith] at hx
    simp only [runWithHash]
    cases hs : s.stream with
    | nil => simp [hs] at hx
    | cons x xs =>
      rw [hs] at hx
      dsimp only at hx ⊢
      rcases ha : absorb (m := Option) F s.sponge x dsObserve with _ | sp
      · rw [ha] at hx; simp at hx
      · rw [ha, Option.bind_some] at hx
        simpa [bind, ha] using xrunWith_imp_runWithHash (k x) _ _ hx
  | .sample k, s, h, a, s', h', hx => by
    simp only [xrunWith] at hx
    simp only [runWithHash]
    rcases hsq : squeeze (m := Option) F s.sponge with _ | ⟨c, sp⟩
    · rw [hsq] at hx; simp at hx
    · rw [hsq, Option.bind_some] at hx
      simpa [bind, hsq] using xrunWith_imp_runWithHash (k c) _ _ hx
  | .grind bits k, s, h, a, s', h', hx => by
    simp only [xrunWith] at hx
    simp only [runWithHash]
    cases hs : s.stream with
    | nil => simp [hs] at hx
    | cons n xs =>
      rw [hs] at hx
      dsimp only at hx ⊢
      rcases ha : absorb (m := Option) F s.sponge n dsPowNonce with _ | sp
      · rw [ha] at hx; simp at hx
      · rw [ha, Option.bind_some] at hx
        rcases hsq : squeeze (m := Option) F sp with _ | ⟨c, sp'⟩
        · rw [hsq] at hx; simp at hx
        · rw [hsq, Option.bind_some] at hx
          split at hx
          · rename_i hpow
            simpa [bind, ha, hsq, hpow] using xrunWith_imp_runWithHash k _ _ hx
          · cases hx
  | .commit ht w k, s, h, a, s', h', hx => by
    simp only [xrunWith] at hx
    simp only [runWithHash]
    cases hs : s.stream with
    | nil => simp [hs] at hx
    | cons x0 rest0 =>
      cases rest0 with
      | nil => simp [hs] at hx
      | cons x1 xs =>
        rw [hs] at hx
        dsimp only at hx ⊢
        rcases ha0 : absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
        · rw [ha0] at hx; simp at hx
        · rw [ha0, Option.bind_some] at hx
          rcases ha1 : absorb (m := Option) F sp0 x1 dsObserve with _ | sp1
          · rw [ha1] at hx; simp at hx
          · rw [ha1, Option.bind_some] at hx
            rcases hd : digestFromHalves (x0, x1) with _ | root
            · rw [hd] at hx; simp at hx
            · rw [hd] at hx
              simpa [bind, ha0, ha1, hd] using xrunWith_imp_runWithHash k _ _ hx
  | .query i ps k, s, h, a, s', h', hx => by
    simp only [xrunWith] at hx
    simp only [runWithHash]
    rcases hr : s.roots[i]? with _ | ⟨root, ht, w⟩
    · simp [hr] at hx
    · cases ho : s.openings with
      | nil => simp [hr, ho] at hx
      | cons phase rest =>
        rw [hr, ho] at hx
        dsimp only at hx ⊢
        rcases hph : openPhaseWithHash (m := Option) H root ht w ps phase with _ | r
        · rw [hph] at hx; simp at hx
        · rw [hph] at hx
          rcases r with _ | rows
          · simp at hx
          · simpa [bind, hph] using xrunWith_imp_runWithHash (k rows) _ _ hx

private theorem indexAnswers_le (prog : LeanIsaProgram) (hash : Bytes → Option Digest)
    (pre : Digest → ℕ → Option Bytes) (x : Bytes) (d : Digest)
    (h : indexAnswers prog hash pre x = some d) : hash x = some d := by
  unfold indexAnswers at h
  split at h
  · exact h
  · rcases hh : hash x with _ | d'
    · rw [hh] at h; simp at h
    · rw [hh, Option.bind_some] at h
      split at h
      · cases h; rfl
      · cases h

/-- **If `replayHistory` succeeds, the verifier accepts under `hash` and `perm`.** -/
theorem accepted_of_replayHistory (V : SeededVerifier) (hash : Bytes → Option Digest)
    (pre : Digest → ℕ → Option Bytes) (perm : KeccakState → Option KeccakState) (π : Proof)
    {hist : List Ev} (h : replayHistory V hash pre perm π = some hist) :
    Accepted V hash perm π := by
  unfold replayHistory at h
  rcases hseed : V.seed.run (indexAnswers V.prog hash pre) perm with _ | st
  · rw [hseed] at h; simp at h
  · rw [hseed] at h
    dsimp only at h
    rcases hx : xrunWith (indexAnswers V.prog hash pre) perm (markedWord pre) V.program
        ⟨⟨st, []⟩, π.stream, π.openings, []⟩ [] with _ | ⟨b, s', hist'⟩
    · rw [hx] at h; simp at h
    · rw [hx] at h
      cases b with
      | false => simp at h
      | true =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        have hemp : (s'.stream.isEmpty && s'.openings.isEmpty) = true := h.1
        have hacc_idx : Accepted V (indexAnswers V.prog hash pre) perm π := by
          unfold Accepted Rom.verify
          change (V.seed.run (indexAnswers V.prog hash pre) perm).bind _ = some true
          rw [hseed, Option.bind_some]
          unfold runProofWithHash
          change (runWithHash (m := Option) (indexAnswers V.prog hash pre) perm V.program
            ⟨⟨st, []⟩, π.stream, π.openings, []⟩).bind _ = some true
          rw [xrunWith_imp_runWithHash V.program _ [] hx, Option.bind_some]
          exact congrArg some hemp
        exact Rom.accepted_mono (indexAnswers_le V.prog hash pre) (fun _ _ h ↦ h) hacc_idx

private theorem extractE_eq_none_of_not_accepted (V : SeededVerifier)
    (hash : Bytes → Option Digest) (pre : Digest → ℕ → Option Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof)
    (hna : ¬ Accepted V hash perm π) : extractE V hash pre perm π = none := by
  unfold extractE
  rcases hr : replayHistory V hash pre perm π with _ | hist
  · rfl
  · exact absurd (accepted_of_replayHistory V hash pre perm π hr) hna

/-! ## Awareness on the plain list gives awareness -/

/-- **A node's execution under `seed` from the list `L` alone**, without the proof's opening
inputs. -/
def plainNodeExecutionAt (G : SaltedGuest) (seed : Digest) (L : List Bytes)
    (s : NodeStatement) (n : ℕ) (π : Proof) : Option (Execution G.program) :=
  let answers := keyedAnswers G.program seed
  extractE (SecondDigest.seededSecondDigest G.program (nodeInputAt seed s n)) answers
    (listIndex answers L) keccakPermAnswers π

/-- **A node's decoding under `seed` from the list `L` alone**: the guest's decoder on that
execution, within its size bound and budget, parsed. -/
def plainNodeDecodingAt (G : SaltedGuest) (seed : Digest) (L : List Bytes)
    (s : NodeStatement) (n : ℕ) (π : Proof) : Option SaltedDecoding :=
  (plainNodeExecutionAt G seed L s n π).bind fun t ↦
    let input := Cost.encodeGuestWitnessDecoderInput G.program t
    (Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget t) input).bind
      Cost.decodeValue

/-- **The tree extracted under `seed` from the list alone**, down to `depth` levels below the
root. -/
def plainSaltedTree (G : SaltedGuest) (seed : Digest) (depth : ℕ) (o : TreeOutput) :
    List TreeNode :=
  extractNodes (plainNodeDecodingAt G seed o.list) 0 depth o.statement o.nodeCount o.proof

/-- **The tree extracted under `seed` from the list alone**, until its nodes are exhausted. -/
def plainExtractedTree (G : SaltedGuest) (seed : Digest) (o : TreeOutput) : Set TreeNode :=
  {node | ∃ depth, node ∈ plainSaltedTree G seed depth o}

/-- **Awareness on the plain list** for a salt: at every node of the tree extracted from the list
alone, the list explains every run of the verifier that accepts, and holds completely the committed
word of every level at which an unsupported member or residual passes its query group. -/
def PlainAwareFor (G : SaltedGuest) (salt : Salt) (output : AdversaryOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let answers := keyedAnswers G.program seed
  ∀ node ∈ plainExtractedTree G seed output.toTreeOutput,
    let verifier :=
      SecondDigest.seededSecondDigest G.program (nodeInputAt seed node.statement node.nodeCount)
    (Accepted verifier answers keccakPermAnswers node.proof →
        Accepted verifier (listedTable verifier.prog answers output.list) keccakPermAnswers
          node.proof) ∧
      ∀ level, QueryPassAt verifier answers keccakPermAnswers output.list node.proof level →
        WordComplete verifier answers keccakPermAnswers output.list node.proof level

private theorem extractNodes_plain_eq (G : SaltedGuest) (seed : Digest) (L : List Bytes) :
    ∀ (depth level : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof),
      (∀ node ∈ extractNodes (plainNodeDecodingAt G seed L) level depth s n π,
        let V := SecondDigest.seededSecondDigest G.program
          (nodeInputAt seed node.statement node.nodeCount)
        Accepted V (keyedAnswers G.program seed) keccakPermAnswers node.proof →
          Accepted V (listedTable G.program (keyedAnswers G.program seed) L)
            keccakPermAnswers node.proof) →
      extractNodes (plainNodeDecodingAt G seed L) level depth s n π =
        extractNodes (nodeDecodingAt G seed L) level depth s n π
  | 0, level, s, n, π, h => by
    simp only [extractNodes]
    have hhead := h ⟨level, s, n, π, plainNodeDecodingAt G seed L s n π⟩ List.mem_cons_self
    have hdec : plainNodeDecodingAt G seed L s n π = nodeDecodingAt G seed L s n π := by
      unfold plainNodeDecodingAt nodeDecodingAt plainNodeExecutionAt nodeExecutionAt
      dsimp only
      by_cases hacc : Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt seed s n))
          (keyedAnswers G.program seed) keccakPermAnswers π
      · have hsub := proofInputs_subset_of_accepted_listed G.program (nodeInputAt seed s n) seed L
          π (hhead hacc)
        have hm : ∀ x, x ∈ L ↔ x ∈ L ++ proofInputs seed π := fun x ↦
          ⟨List.mem_append_left _, fun hx ↦ (List.mem_append.1 hx).elim id (hsub x)⟩
        rw [listIndex_eq_of_mem_iff _ hm]
      · rw [extractE_eq_none_of_not_accepted _ _ _ _ _ hacc,
          extractE_eq_none_of_not_accepted _ _ _ _ _ hacc]
    rw [hdec]
  | depth + 1, level, s, n, π, h => by
    simp only [extractNodes]
    have hhead := h ⟨level, s, n, π, plainNodeDecodingAt G seed L s n π⟩ List.mem_cons_self
    have hdec : plainNodeDecodingAt G seed L s n π = nodeDecodingAt G seed L s n π := by
      unfold plainNodeDecodingAt nodeDecodingAt plainNodeExecutionAt nodeExecutionAt
      dsimp only
      by_cases hacc : Accepted (SecondDigest.seededSecondDigest G.program (nodeInputAt seed s n))
          (keyedAnswers G.program seed) keccakPermAnswers π
      · have hsub := proofInputs_subset_of_accepted_listed G.program (nodeInputAt seed s n) seed L
          π (hhead hacc)
        have hm : ∀ x, x ∈ L ↔ x ∈ L ++ proofInputs seed π := fun x ↦
          ⟨List.mem_append_left _, fun hx ↦ (List.mem_append.1 hx).elim id (hsub x)⟩
        rw [listIndex_eq_of_mem_iff _ hm]
      · rw [extractE_eq_none_of_not_accepted _ _ _ _ _ hacc,
          extractE_eq_none_of_not_accepted _ _ _ _ _ hacc]
    rw [hdec]
    congr 1
    cases hd : nodeDecodingAt G seed L s n π with
    | none => rfl
    | some decoding =>
      refine List.flatMap_congr fun child hchild ↦ ?_
      refine extractNodes_plain_eq G seed L depth (level + 1) child.1.statement child.2
        child.1.proof fun node hnode ↦ h node ?_
      simp only [extractNodes, hdec, hd, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨child, hchild, hnode⟩

/-- **With awareness on the plain list, the tree extracted from the list alone is the extracted
tree.** -/
theorem plainExtractedTree_eq_extractedTree (G : SaltedGuest) (salt : Salt)
    (output : AdversaryOutput) (h : PlainAwareFor G salt output) :
    plainExtractedTree G (seedOfSalt G.program salt) output.toTreeOutput =
      extractedTree G (seedOfSalt G.program salt) output.toTreeOutput := by
  have hdepth : ∀ depth, plainSaltedTree G (seedOfSalt G.program salt) depth output.toTreeOutput =
      saltedTree G (seedOfSalt G.program salt) depth output.toTreeOutput := fun depth ↦
    extractNodes_plain_eq G (seedOfSalt G.program salt) output.list depth 0
      output.statement output.nodeCount output.proof fun node hnode ↦ (h node ⟨depth, hnode⟩).1
  ext node
  simp only [plainExtractedTree, extractedTree, Set.mem_ofPred_eq, hdepth]

/-- **Awareness on the plain list gives awareness.** -/
theorem plainAwareFor_imp_awareFor (G : SaltedGuest) (salt : Salt) (output : AdversaryOutput)
    (h : PlainAwareFor G salt output) : AwareFor G salt output := by
  have htree := plainExtractedTree_eq_extractedTree G salt output h
  unfold AwareFor
  dsimp only
  intro node hnode level hQ
  have hnode' : node ∈ plainExtractedTree G (seedOfSalt G.program salt) output.toTreeOutput :=
    htree ▸ hnode
  obtain ⟨h1, h2⟩ := h node hnode'
  set seed := seedOfSalt G.program salt
  set answers := keyedAnswers G.program seed
  set V := SecondDigest.seededSecondDigest G.program
    (nodeInputAt seed node.statement node.nodeCount)
  have hacc : Accepted V answers keccakPermAnswers node.proof := hQ.1
  have hsub := proofInputs_subset_of_accepted_listed G.program
    (nodeInputAt seed node.statement node.nodeCount) seed output.list node.proof (h1 hacc)
  have hm : ∀ x, x ∈ output.list ++ proofInputs seed node.proof ↔ x ∈ output.list := fun x ↦
    ⟨fun hx ↦ (List.mem_append.1 hx).elim id (hsub x), List.mem_append_left _⟩
  have htab : listedTable G.program answers (output.list ++ proofInputs seed node.proof) =
      listedTable G.program answers output.list := listedTable_eq_of_mem_iff G.program answers hm
  have hhist : listedHistory V answers keccakPermAnswers
      (output.list ++ proofInputs seed node.proof) node.proof =
      listedHistory V answers keccakPermAnswers output.list node.proof := by
    simp only [listedHistory, V, htab]
  have hroots : listedRoots V answers keccakPermAnswers (output.list ++ proofInputs seed node.proof)
      node.proof = listedRoots V answers keccakPermAnswers output.list node.proof := by
    simp only [listedRoots, V, htab]
  have hQ' : QueryPassAt V answers keccakPermAnswers output.list node.proof level := by
    unfold QueryPassAt at hQ ⊢
    rw [← hhist]
    exact hQ
  have hW' := h2 level hQ'
  unfold WordComplete at hW' ⊢
  rw [hroots]
  simpa only [V, SecondDigest.seededSecondDigest, htab] using hW'

end
end Recursion.Salted

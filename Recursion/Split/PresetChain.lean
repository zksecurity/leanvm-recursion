/-
  Recursion.Split.PresetChain

  Rooted calls: absorptions and the verifier with a second public digest start in a root set and
  continue by the capacity of an earlier answer; along them the first discovery of every call is
  forward.
-/

import Recursion.Split.Preset
import Recursion.Split.Chain
import Recursion.Split.Referee
import Recursion.Split.Recover
import Recursion.Salted.Preset.Discipline

/-!
# Rooted calls

A list of calls is **rooted** at a set `R` of states (`RootedCalls R T cs`) when every call is in
`R` or has the `cap8` of the answer over `V ∘ U` of an earlier call. An absorption from the zero
state of data that starts with the bytes of a digest `d` is rooted at `d`'s root set
(`rootedCalls_absorb`: capacity zero and `laneDigest` `d`), and so are the verifier's calls with a
second public digest under answers that hash its IV input to `d` (`rootedCalls_verify₂`): its seed
call has `d` in lanes `0` to `3` and capacity zero, its other calls are duplex calls under the
discipline `SeedP`.

**Laid out in a log** (`LaidOut`): the halves of the calls stand in the log, from some position on,
in the order of the calls. Off the flags of a log, the calls of a rooted list laid out in it whose
halves it holds complete forward (`fwdEdge_of_rooted`), when the root set has capacity zero.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Rpm
open Recursion.Salted (InRoot SeedP HashOnly)
open OracleComp OracleSpec

/-! ## Rooted calls -/

/-- **Rooted calls** at `R`: every call is in `R` or has the `cap8` of the answer over `V ∘ U` of
an earlier call. -/
def RootedCalls (R : KeccakState → Prop) (T : PermutationPair) (cs : List KeccakState) : Prop :=
  ∀ (i : ℕ) (hi : i < cs.length), R cs[i] ∨
    ∃ (j : ℕ) (hj : j < i), cap8 cs[i] = cap8 (T.perm (cs[j]'(lt_trans hj hi)))

theorem RootedCalls.mono {R R' : KeccakState → Prop} {T : PermutationPair} {cs : List KeccakState}
    (h : RootedCalls R T cs) (hR : ∀ x, R x → R' x) : RootedCalls R' T cs := fun i hi ↦
  (h i hi).imp (hR _) id

theorem RootedCalls.append {R : KeccakState → Prop} {T : PermutationPair}
    {cs cs' : List KeccakState}
    (h : RootedCalls R T cs) (h' : RootedCalls R T cs') : RootedCalls R T (cs ++ cs') := by
  intro i hi
  rcases Nat.lt_or_ge i cs.length with hlt | hge
  · rcases h i hlt with hr | ⟨j, hj, hc⟩
    · left; rwa [List.getElem_append_left hlt]
    · right
      refine ⟨j, hj, ?_⟩
      rw [List.getElem_append_left hlt, List.getElem_append_left (lt_trans hj hlt)]
      exact hc
  · have hi' : i - cs.length < cs'.length := by rw [List.length_append] at hi; omega
    rcases h' (i - cs.length) hi' with hr | ⟨j, hj, hc⟩
    · left; rwa [List.getElem_append_right hge]
    · right
      refine ⟨j + cs.length, by omega, ?_⟩
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      simpa using hc

theorem rootedCalls_flatMap {R : KeccakState → Prop} {T : PermutationPair} {γ : Type}
    (g : γ → List KeccakState) :
    ∀ l : List γ, (∀ c ∈ l, RootedCalls R T (g c)) → RootedCalls R T (l.flatMap g)
  | [], _ => fun i hi ↦ by simp at hi
  | c :: l, hg => by
    rw [List.flatMap_cons]
    exact (hg c List.mem_cons_self).append
      (rootedCalls_flatMap g l fun c' hc' ↦ hg c' (List.mem_cons_of_mem _ hc'))

theorem getD_absBlk_zero {data : Bytes} (hr : rate ≤ data.length) {j : ℕ} (hj : j < rate) :
    (absBlk (data.length / rate) data 0).getD j 0 = data.getD j 0 := by
  have hn : 0 < data.length / rate := Nat.div_pos hr (by unfold rate; omega)
  simp only [absBlk, hn, ↓reduceIte, Nat.mul_zero, List.drop_zero, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hj]

/-- **An absorption is rooted** at the root set of the digest its data starts with. -/
theorem rootedCalls_absorb (T : PermutationPair) (d : Digest) {data : Bytes}
    (hd : digestBytes d <+: data) (hr : rate ≤ data.length) :
    RootedCalls (InRoot d) T
      (absorbCalls T.perm (data.length / rate) (Vector.replicate 25 0) data) := by
  intro i hi
  rw [absorbCalls_getElem]
  cases i with
  | zero =>
    left
    have hlen : (digestBytes d).length = 32 := digestBytes_length d
    refine Recursion.Salted.blockInput_inRoot fun j hj ↦ ?_
    rw [getD_absBlk_zero hr (by unfold rate; omega)]
    obtain ⟨t, rfl⟩ := hd
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j < (digestBytes d).length by omega)]
  | succ c =>
    right
    refine ⟨c, by omega, ?_⟩
    rw [absorbCalls_getElem, cap8_blockInput, absSt]

/-! ## The verifier with a second public digest -/

/-- The discipline under the seed gives its calls a root or an earlier answer's capacity. -/
theorem callsOk_of_seedP {ok : Bytes → Prop} {σ : Digest} {α : Type} :
    ∀ (X : OracleComp KeccakCalls α) (h : List KeccakState) {Q : α → List KeccakState → Prop},
      SeedP ok σ X h Q → CallsOk (fun h x ↦ InRoot σ x ∨ ∃ y ∈ h, cap8 x = cap8 y) X h
  | PFunctor.FreeM.pure _, _, _, _ => trivial
  | PFunctor.FreeM.liftBind (.inl _) k, h, _, hX => fun u ↦ callsOk_of_seedP (k u) h (hX.2 u)
  | PFunctor.FreeM.liftBind (.inr _) k, h, _, hX =>
    ⟨hX.1, fun y ↦ callsOk_of_seedP (k y) (y :: h) (hX.2 y)⟩

/-- **The verifier's calls under answers**: its seed call at the seed's input for the digest the
answers give its IV input, then the run's calls from that call's answer. -/
theorem verifyCalls_verifierComp₂ (H : Bytes → Option Digest) (f : KeccakState → KeccakState)
    (prog : LeanIsaProgram) (pi sd : Digest) (P : VerifierProgram Bool) (π : Proof) {d : Digest}
    (hd : H (Recursion.ivInput prog) = some d) :
    verifyCalls H f (verifierComp (SecondDigest.leanVmSeed₂ (bytecodeWords prog) pi sd) P π) =
      SecondDigest.seedInput₂ d pi sd :: verifyCalls H f (runProofWithHash callKeccak256
        callKeccakF1600 P (f (SecondDigest.seedInput₂ d pi sd)) π) := by
  have e : verifierComp (SecondDigest.leanVmSeed₂ (bytecodeWords prog) pi sd) P π =
      callKeccak256 (Recursion.ivInput prog) >>= fun d ↦
        callKeccakF1600 (SecondDigest.seedInput₂ d pi sd) >>= fun y ↦
          runProofWithHash callKeccak256 callKeccakF1600 P y π := by
    simp only [verifierComp, Rom.verify, Rom.Seed.run, Rom.Seed.hsRun,
      SecondDigest.leanVmSeed₂, bind_assoc, pure_bind]
    rfl
  rw [e]
  refine (verifyCalls_liftBind_hash H f (Recursion.ivInput prog) _).trans ?_
  rw [hd]
  exact verifyCalls_liftBind_perm H f _ _

/-- **The verifier's calls are rooted** at the root set of the digest its answers give its IV
input. -/
theorem rootedCalls_verify₂ (H : Bytes → Option Digest) (T : PermutationPair)
    (prog : LeanIsaProgram)
    (pi sd : Digest) (P : VerifierProgram Bool) (π : Proof) {d : Digest}
    (hd : H (Recursion.ivInput prog) = some d) :
    RootedCalls (InRoot d) T (verifyCalls H T.perm
      (verifierComp (SecondDigest.leanVmSeed₂ (bytecodeWords prog) pi sd) P π)) := by
  rw [verifyCalls_verifierComp₂ H T.perm prog pi sd P π hd]
  set s₀ := SecondDigest.seedInput₂ d pi sd
  set rest := verifyCalls H T.perm
    (runProofWithHash callKeccak256 callKeccakF1600 P (T.perm s₀) π)
  have hP : SeedP (fun _ ↦ True) d (runProofWithHash callKeccak256 callKeccakF1600 P (T.perm s₀) π)
      [T.perm s₀] fun _ _ ↦ True :=
    Recursion.Salted.seedP_runProof callKeccak256
      (fun _ ↦ Recursion.Salted.keyedOnly_callKeccak256 trivial) P List.mem_cons_self π
  have hr := verifyCalls_callsOk H T.perm _ _ _ (callsOk_of_seedP _ _ hP)
  intro i hi
  cases i with
  | zero =>
    left
    exact Recursion.Salted.inRoot_seedInput₂ d pi sd
  | succ i =>
    have hi' : i < rest.length := by simpa using hi
    rcases hr i hi' with h | ⟨y, hy, hc⟩
    · left; simpa using h
    · right
      rw [List.mem_append, List.mem_reverse, List.mem_singleton, List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩ | rfl
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        rw [List.length_take] at hj
        refine ⟨j + 1, by omega, ?_⟩
        simpa [List.getElem_take] using hc
      · exact ⟨0, by omega, by simpa using hc⟩

/-! ## Laid out in a log -/

/-- **Calls laid out in a log** from position `s`: the halves of the `i`-th call stand at
`s + 2i` and `s + 2i + 1`, wherever the log reaches them. -/
def LaidOut (T : PermutationPair) (ℓ : SplitLog) (s : ℕ) (cs : List KeccakState) : Prop :=
  ∀ (i : ℕ) (hi : i < cs.length), s + 2 * i + 1 < ℓ.length →
    ℓ[s + 2 * i]? = some (.fwd .u cs[i], T.1 cs[i]) ∧
      ℓ[s + 2 * i + 1]? = some (.fwd .v (T.1 cs[i]), T.perm cs[i])

theorem LaidOut.take {T : PermutationPair} {ℓ : SplitLog} {s : ℕ} {cs : List KeccakState}
    (h : LaidOut T ℓ s cs) (n : ℕ) : LaidOut T (ℓ.take n) s cs := by
  intro i hi hn
  rw [List.length_take] at hn
  obtain ⟨h1, h2⟩ := h i hi (by omega)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  exact ⟨h1, h2⟩

/-- **The calls of a log laid out** from their position: the halves of a list of calls. -/
theorem laidOut_flatMap (T : PermutationPair) (ℓ₁ ℓ₂ : SplitLog) (cs : List KeccakState) :
    LaidOut T (ℓ₁ ++ cs.flatMap (callHalves T) ++ ℓ₂) ℓ₁.length cs := by
  intro i hi _
  obtain ⟨h1, h2⟩ := getElem?_flatMap_callHalves T cs i hi
  have hlen := length_flatMap_callHalves T cs
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), Nat.add_sub_cancel_left, h1,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    show ℓ₁.length + 2 * i + 1 - ℓ₁.length = 2 * i + 1 by omega, h2]
  exact ⟨rfl, rfl⟩

/-- **Off the flags, rooted calls complete forward**: the calls of a list rooted at a set of
capacity zero, laid out in a log, whose halves the log holds, complete forward. -/
theorem fwdEdge_of_rooted {named : Bytes → Bytes} {T : PermutationPair} {ℓ : SplitLog}
    (hc : Consistent T ℓ) (hf : ¬ Flags named ℓ) {R : KeccakState → Prop}
    (hR : ∀ x, R x → cap8 x = zero8) {s : ℕ} {cs : List KeccakState} (hr : RootedCalls R T cs)
    (hl : LaidOut T ℓ s cs) :
    ∀ (i : ℕ) (hi : i < cs.length), s + 2 * i + 1 < ℓ.length → FwdEdge T ℓ cs[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hn
    obtain ⟨h1, h2⟩ := hl i hi hn
    have hu : cs[i] ∈ uDom ℓ := mem_uDom_of_mem (List.mem_of_getElem? h1)
    have hv : T.1 cs[i] ∈ vDom ℓ := mem_vDom_of_mem (List.mem_of_getElem? h2)
    refine fwdEdge_of_chain hc hf hu hv ?_
    rcases hr i hi with h | ⟨j, hj, hcj⟩
    · exact Or.inl (hR _ h)
    · exact Or.inr ⟨_, ih j hj (lt_trans hj hi) (by omega), hcj⟩

end Recursion.Split

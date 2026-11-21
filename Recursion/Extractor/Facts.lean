/-
  Recursion.Extractor.Facts

  What the statement about one proof uses of a seeded verifier: a certificate of its doom, the
  relation the stack's root dooms, the program as its front then the WHIR opening, the doom after
  the root and inside the opening, and the execution of a stack in the relation. leanVM's verifier
  has them.
-/

module

public import Recursion.Extractor.FrontDoom
public import Recursion.Extractor.NoQuery
public import LeanVM.Protocol.Extraction.Halting

/-!
# The facts of a seeded verifier

The proof of the statement about one proof (`ErasureCore`) and of its larger-list statements reads a
seeded verifier `V` only through the facts collected in `SeededVerifier.Facts V`:

* `cert`: a doom certificate of the program whose doom is `V.doom` (`cert_D`);
* `rel s q`: the relation of the stacks at sizes `s` that the stack's root dooms: after the root,
  the doom holds when no candidate of the root's word is in the relation and the stack has its
  shape (`RootPost`, `doom_root`);
* `program_eq`: the program is its front (`SeededVerifier.front`), then the WHIR opening at the
  batched claim, then acceptance; the public-input phase opens no column (`noQuery_phase`);
* `doom_opening`: past the front, inside the WHIR opening, the doom is a proposition fixed by the
  front and the doom of leanVM's WHIR specification at the deployed codes;
* `valid_of_rel`: a stack in the relation at admissible sizes runs to an execution that the
  verifier names valid (`V.valid`).

`seededLeanVm prog input` has them (`leanVmFacts`), with leanVM's certificate `leanVmCert` and the
leanISA relation for the public input.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open VerifierProgram

@[expose] public section

/-- **The stack's root leaves no candidate in the relation `rel`**, for the value `a` the
announced sizes gave: `a`'s layout is the verifier's at sizes `s`, the history's first commitment
is the word `W₀`, no candidate of `W₀` at level 0's Johnson threshold is in `rel` at `s`, and the
stack's is the only commitment, of level 0's shape. -/
def RootPost (prog : LeanIsaProgram) (rel : (s : Sizes) → Column (leanIsaμ prog s) → Prop)
    (a : Layout × ℕ) (h : List Ev) : Prop :=
  (∃ s W₀, a.1 = verifierLayout prog s ∧ firstWord h = some W₀ ∧
    ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (thrOf (leanIsaμ prog s) a.2) W₀, ¬ rel s q) ∧
  StackShape a.1.stackLog a.2 h

/-- **The facts of a seeded verifier** that the statement about one proof uses. -/
class SeededVerifier.Facts (V : SeededVerifier) where
  /-- A doom certificate of the program. -/
  cert : Cert V.program
  /-- Its doom is the verifier's. -/
  cert_D : ∀ h, cert.D h ↔ V.doom h
  /-- The relation of the stacks that the stack's root dooms. -/
  rel : (s : Sizes) → Column (leanIsaμ V.prog s) → Prop
  /-- The program is its front, then the WHIR opening at the batched claim, then acceptance. -/
  program_eq : V.program = (V.front.bind fun x ↦
    verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2) (Doom.batchedW x.2.1 x.2.2)).bind
      fun _ ↦ .ret true
  /-- The public-input phase opens no column. -/
  noQuery_phase : ∀ layout, NoQuery (V.publicPhase layout)
  /-- After the stack's root, the doom holds when no candidate is in the relation. -/
  doom_root : ∀ {l₁ : List Ev} {a : Layout × ℕ} {s : Sizes} {e : Ev},
    (readAnnouncedSizes (bytecodeWords V.prog)).after l₁ = some (.ret a) → Good V.prog a s →
    (commitStack a.1.stackLog a.2).after [e] = some (.ret ()) →
    RootPost V.prog rel a (l₁ ++ [e]) → V.doom (l₁ ++ [e])
  /-- Inside the WHIR opening, the doom is a proposition fixed by the front and the WHIR
  specification's doom. -/
  doom_opening : ∀ {pf : List Ev} {x : (Layout × ℕ) × List StackClaim × E},
    V.front.after pf = some (.ret x) →
    ∃ (Fz : Prop) (level : Whir.Level) (rest : List Whir.Level)
      (hc : Whir.ladder x.1.1.stackLog x.1.2 = some (level :: rest))
      (hℓ : level.fold = laneBits) (hμ : laneBits ≤ x.1.1.stackLog)
      (hκ₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).κ = x.1.1.stackLog - laneBits)
      (hR₀ : (Params.deployedCodes x.1.1.stackLog x.1.2 0).R = x.1.2)
      (hw : IsMultiaffine x.1.1.stackLog (Doom.batchedW x.2.1 x.2.2))
      (hA : LadderArith x.1.1.stackLog (Params.deployedCodes x.1.1.stackLog x.1.2) 0 0
        (level :: rest))
      (hε : whirEps (Params.deployedCodes x.1.1.stackLog x.1.2) (level :: rest) ≤ εLean),
      ∀ l, l ≠ [] →
        (verifyWhirT x.1.1.stackLog x.1.2 (Doom.batchedT x.2.1 x.2.2)
          (Doom.batchedW x.2.1 x.2.2)).retSplit l = none →
        (V.doom (pf ++ l) ↔
          Fz ∧ (whirSpec (εmax := εLean) (t := Doom.batchedT x.2.1 x.2.2) hc hℓ hμ hκ₀ hR₀ hw hA
            hε 0).D pf l)
  /-- A stack in the relation at admissible sizes runs to a valid execution. -/
  valid_of_rel : ∀ {s : Sizes} {q : Column (leanIsaμ V.prog s)}, s.Admissible V.prog → rel s q →
    ∃ t, Extraction.candidateExecution V.prog V.publicInput (verifierLayout V.prog s)
        (q.values : Vector K (2 ^ _)) = some t ∧ V.valid t
  /-- A valid execution passes the extractor's test. -/
  holds_of_valid : ∀ {t : Execution V.prog}, V.valid t → V.holds t = true

/-- **The relation the stack's root dooms**, of a seeded verifier with the facts. -/
abbrev SeededVerifier.rel (V : SeededVerifier) [V.Facts] :
    (s : Sizes) → Column (leanIsaμ V.prog s) → Prop :=
  SeededVerifier.Facts.rel (V := V)

namespace SeededVerifier.Facts

variable {V : SeededVerifier} [V.Facts]

theorem doom_read {h : List Ev} {k : E → VerifierProgram Bool} (x : E) (hr : V.program.Reachable h)
    (ha : V.program.after h = some (.read k)) (hD : V.doom h) : V.doom (h ++ [Ev.read x]) :=
  (cert_D _).1 ((cert (V := V)).read x hr ha ((cert_D _).2 hD))

theorem doom_grind {h : List Ev} {b : ℕ} {k : VerifierProgram Bool} (hr : V.program.Reachable h)
    (ha : V.program.after h = some (.grind b k)) (hD : V.doom h) : V.doom (h ++ [Ev.grind b]) :=
  (cert_D _).1 ((cert (V := V)).grind hr ha ((cert_D _).2 hD))

theorem doom_commit {h : List Ev} {ht w : ℕ} {k : VerifierProgram Bool} (word : Word)
    (hr : V.program.Reachable h) (ha : V.program.after h = some (.commit ht w k))
    (hw : PartShaped w word) (hD : V.doom h) : V.doom (h ++ [Ev.commit ht w word]) :=
  (cert_D _).1 ((cert (V := V)).commit word hr ha hw ((cert_D _).2 hD))

theorem not_doom_accept {h : List Ev} (hr : V.program.Reachable h)
    (ha : V.program.after h = some (.ret true)) : ¬ V.doom h :=
  fun hD ↦ (cert (V := V)).final hr ha ((cert_D _).2 hD)

end SeededVerifier.Facts

/-! ## leanVM's verifier -/

/-- **leanVM's verifier has the facts**: leanVM's certificate, the leanISA relation for the public
input, and leanVM's lemmas on its program and its doom. -/
noncomputable instance leanVmFacts (prog : LeanIsaProgram) (input : PublicInput) :
    (seededLeanVm prog input).Facts where
  cert := leanVmCert prog input
  cert_D _ := Iff.rfl
  rel s q := M3Holds (leanIsaInstance prog s) input q
  program_eq := by
    show programOf prog input = _
    rw [programOf, leanVmProgram_eq, verifyExecutionClaims_eq_front]
  noQuery_phase _ := noQuery_publicInputPhase _ _
  doom_root hl hg hce hpost := by
    show (leanVmCert prog input).D _
    rw [show (leanVmCert prog input).D = (leanVmSpec prog input).D [] from
      Spec.toCert_D (leanVmSpec prog input)]
    exact leanVmSpec_D_commit prog input hl hg hce hpost
  doom_opening hx := cert_D_opening prog input hx
  valid_of_rel hs h := Halting.candidateExecution_of_extracted hs h
  holds_of_valid _ := rfl

end
end Recursion

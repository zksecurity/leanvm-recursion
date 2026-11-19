/-
  RecursionStatement.Doom.Commit

  The executable doom of the stack's root: the candidates of a committed word, the sizes a layout
  was built from, the commitment's doom and the stack's shape.
-/

module

public import RecursionStatement.Doom.Segments
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.Extraction.Defs

/-!
# The stack's root

* `candList μ R W`: the candidates of the committed word `W` at the Johnson threshold, the list
  decoder's stacks (`decodeStacks`) whose encoding agrees with `W` on enough listed columns
  (`listedAgreement`). At the deployed shapes they are exactly `Candidates μ R (thrOf μ R) W`.
* `sizesOf layout`: the sizes the verifier's layout was built from, the memory's log-size and the
  row counts its push blocks carry (`verifierLayout_injective`).
* `stackCands prog s ρ W`: the candidates of `W` as stacks of the verifier's layout at sizes `s`;
  a `CandSource` gives such a list for every sizes and rate, and `firstCandsWith cl h` reads the
  list `cl` at the history's first word.
* `commitDoomB σ`, `stackShapeB`, `commitPostB σ`: `CommitDoom`, `StackShape` and `CommitPost`,
  computed from a source of candidates, the relation of the stack's root at segment functions `σ`;
  `commitB σ`: the doom of the stack's root (`commitSpec`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-- The listed columns at which the word `W` agrees with the encoding of `q` on every lane. -/
def listedAgreement {μ : ℕ} (R : ℕ) (W : Word) (q : Vector K (2 ^ μ)) : Finset ℕ :=
  (Extraction.agreement R W q).filter fun v ↦ (W v).length = 2 ^ laneBits

/-- **The candidates of a committed word**, computed: the decoded stacks agreeing with `W` on at
least the Johnson threshold of listed columns. -/
def candList (μ R : ℕ) (W : Word) : List (Column μ) :=
  ((Extraction.decodeStacks μ R W).filter fun q ↦
    decide (Extraction.johnsonThreshold μ R ≤ (listedAgreement R W q).card)).map fun q ↦ ⟨q⟩

/-- The row count an opcode table's push blocks carry. -/
def rowsOf (layout : Verifier.Layout) (t : Fin 6) : ℕ :=
  ((layout.push.find? fun b ↦ decide (b.owner = t.val)).map (·.rows)).getD 0

/-- **The sizes a layout was built from**: its memory's log-size and its push blocks' row
counts. -/
def sizesOf (layout : Verifier.Layout) : Option Sizes :=
  if h : 0 < layout.logMemory then some ⟨layout.logMemory, h, rowsOf layout⟩ else none

/-- **The candidates of a committed word** at sizes `s` and rate `ρ`, as stacks of the verifier's
layout. -/
def stackCands (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ) (W : Word) :
    List (Column (verifierLayout prog s).stackLog) :=
  candList (verifierLayout prog s).stackLog ρ W

/-- **A source of candidates** for every sizes and rate. -/
abbrev CandSource (prog : LeanIsaProgram) : Type :=
  (s : Sizes) → ℕ → Word → List (Column (verifierLayout prog s).stackLog)

/-- The candidates of the history's first commitment from the source `cl`. -/
def firstCandsWith {C : Type} (cl : Word → List C) (h : List Ev) : List C :=
  match firstWord h with
  | some W => cl W
  | none => []

/-- **`CommitDoom` at `σ`, computed** from the source `cands`: the history has a first
commitment, and none of its candidates satisfies the relation of the stack's root at `σ`, at the
sizes the layout was built from. -/
def commitDoomB (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)
    (cands : CandSource prog) (a : Verifier.Layout × ℕ) (h : List Ev) : Bool :=
  match sizesOf a.1 with
  | some s => (firstWord h).isSome &&
      (firstCandsWith (cands s a.2) h).all fun q ↦
        !decide (Seg.M3Holds σ prog s input (toI prog s q))
  | none => false

/-- **`StackShape`, computed** on partly shaped words: one commitment, of level 0's shape. -/
def stackShapeB (μ R : ℕ) (h : List Ev) : Bool :=
  match commits h with
  | [(ht, w, _)] => decide (ht = μ - laneBits + R) && decide (w = 2 ^ laneBits)
  | _ => false

/-- **`CommitPost` at `σ`, computed.** -/
def commitPostB (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)
    (cands : CandSource prog) (a : Verifier.Layout × ℕ) (h : List Ev) : Bool :=
  commitDoomB σ prog input cands a h && stackShapeB a.1.stackLog a.2 h

/-- The doom of the stack's root at `σ`, computed. -/
def commitB (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput)
    (cands : CandSource prog) (a : Verifier.Layout × ℕ) : List Ev → List Ev → Bool :=
  bindB (liftOption (Whir.ladder a.1.stackLog a.2)) noneB fun config ↦
    match config with
    | [] => noneB
    | _ :: _ => oneB (commitPostB σ prog input cands a)

end
end Recursion.Doom

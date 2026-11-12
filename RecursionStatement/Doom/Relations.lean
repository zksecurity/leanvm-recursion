/-
  RecursionStatement.Doom.Relations

  Doom on a relation, computed over a list of candidates, and the decidability of the relations
  leanVM's phases are doomed on.
-/

module

public import RecursionStatement.Doom.Rules
public import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsa

/-!
# Doom on a relation

`hdoomB cl r x h`: the history has a first commitment `W`, and no candidate of `cl W` puts `x` in
the relation `r` decides (leanVM's `HDoom`, its candidates listed); `memB R` decides `R` by its
instance. Every relation the phases are doomed on is a finite
check on the candidate: the instances below decide them, each by the computation the relation
states.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front CompPoly

@[expose] public section

/-- **`HDoom`, computed** over the listed candidates `cl W` of the history's first commitment,
for a relation decided by `r`. -/
def hdoomB {ι : Type} {O : ι → Type} (cl : Word → List (∀ i, O i)) {S : Type}
    (r : S → (∀ i, O i) → Bool) (x : S) (h : List Ev) : Bool :=
  match firstWord h with
  | some W => (cl W).all fun o ↦ !r x o
  | none => false

/-- A relation decided by its instance. -/
def memB {ι : Type} {O : ι → Type} {S : Type} (R : Set ((S × ∀ i, O i) × Unit))
    [DecidablePred (· ∈ R)] (x : S) (o : ∀ i, O i) : Bool :=
  decide (((x, o), ()) ∈ R)

/-! ## The relations, decided -/

section Seams

variable (I : M3Instance)

instance instDecidableZeroOnHi (δ : ℕ → E) (acc : List E) (n : ℕ) :
    Decidable (KeccakZero.ZeroOnHi δ acc n) :=
  Nat.decidableBallLT _ _

instance instDecidableHoldsOn {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6))
    (acc : List E) : Decidable (r.HoldsOn c acc) :=
  Nat.decidableForallFin _

instance instDecidableAuxAt (p : List E) (q : Column I.μ) : Decidable (I.auxAt p q) :=
  decidable_of_iff (I.keccak.all fun r ↦ decide (r.HoldsOn (I.keccakColumn r q)
      (p.take (min r.logSteps I.τmax)))) (by
    unfold M3Instance.auxAt
    cases I.keccak <;> simp)

instance instDecidableColumnClaimHolds (q : Column I.μ) (c : ColumnClaim I) : Decidable (c.Holds q) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableMemCommit : DecidablePred (· ∈ Seam.commit I) := fun p ↦
  inferInstanceAs (Decidable (M3Holds I p.1.1 (theStack p.1.2)))

instance instDecidableMemBus : DecidablePred (· ∈ Seam.bus I) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance instDecidableMemTable : DecidablePred (· ∈ Seam.table I) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidableMemPub : DecidablePred (· ∈ Seam.pub I) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableMemAfterChallenge : DecidablePred (· ∈ Bus.afterChallenge I) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

end Seams

section Gkr

variable {X : Type} {ι : Type} {O : ι → Type} (nside μ : ℕ)
  (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval E μ)
  (riders : X → (∀ i, O i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

instance instDecidableRidersZero (x : X) (o : ∀ i, O i) : Decidable (Gkr.RidersZero μ riders x o) :=
  List.decidableBAll _ _

instance instDecidableMemRelIn : DecidablePred (· ∈ Gkr.relIn nside μ leaves riders) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableMemLayerRel (m : ℕ) : DecidablePred (· ∈ Gkr.layerRel nside μ leaves riders m) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableMemRelOut : DecidablePred (· ∈ Gkr.relOut nside μ leaves riders) := fun _ ↦
  @instDecidableAnd _ _ (Nat.decidableForallFin _) (List.decidableBAll _ _)

end Gkr

section Round

variable {X : Type} {ι : Type} {O : ι → Type} {d : ℕ}

instance instDecidableMemRelMid (Φ : SumcheckRound.Family E X O Unit d)
    [∀ ctx j c, Decidable (Φ.inv ctx j c)] (j : ℕ) : DecidablePred (· ∈ SumcheckRound.relMid Φ j) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

end Round

end
end Recursion.Doom

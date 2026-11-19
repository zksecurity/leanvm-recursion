/-
  RecursionStatement.Count.WhirPrice

  The price of leanVM's compiled pruning at a WHIR level, as definitions.
-/

module

public import LeanVM.Cost.Bounds.PMLane.ShapeDefs
public import LeanVM.Protocol.Whir.Params.Check

/-!
# The WHIR levels' list decoder, priced

A WHIR level's code is read off its certificate `c` (`Whir.Params.Cert`): `c.κ` message
variables, rate `2^-c.R`, the agreement threshold `certThr c`. Its interleaved list decoding runs
leanVM's lane decoder and prefix pruning (`Extraction.pruneUpTo`) on the `K`-lanes of the level's
oracle. `whirPrunePrice c U` is the bound leanVM proves for its compiled pruning on `pmSolver`
(`pruneUpToPMC_cost`, `pruneBound`) on `U` lanes of a word read in `64` steps a column with
columns of `U` words: per lane the candidates of leanVM's lane decoder (`decoderLaneBoundPM`, at
`whirPrices`), at most `max 1 ℓ` of them (`ℓ` the interpolation's `Y`-cap), and at most
`c.listHi` survivors, the Johnson list bound of the certificate's code.

`whirPrices` are leanVM's margin prices (`marginPrices`) with the PM-basis leaf priced at
`13000·r³` and `40000·r²`: at one WHIR level, `(κ, R) = (2, 7)`, leanVM's interpolation model
exceeds its price at the margin prices.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol.Whir

@[expose] public section

/-- A level's agreement threshold from its certificate. -/
def certThr (c : Params.Cert) : ℕ :=
  (Extraction.ceilSqrt (2 ^ 44 * c.D * c.n) + c.e * c.n + 2 ^ 22 - 1) / 2 ^ 22

end
end Recursion.Doom

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Extraction
open LeanVM.Cost.Bounds.Decoder LeanVM.Cost.Bounds.PMBasis Recursion.Doom

@[expose] public section

/-- **The prices of the WHIR levels' lane decoder**: leanVM's margin prices, the PM-basis leaf
at `13000·r³` and `40000·r²`. -/
def whirPrices : PMPrices := { marginPrices with leafCube := 13000, leafSquare := 40000 }

/-- The number of candidates of a lane at a level: at most the interpolation's `Y`-cap, and one. -/
def whirLaneCands (c : Params.Cert) : ℕ :=
  max 1 (CompPoly.GuruswamiSudan.interpolationYCap
    (gsParamsFor (2 ^ c.κ) (2 ^ (c.κ + c.R)) (certThr c)).interp)

/-- **leanVM's compiled pruning at a level**, on `U` lanes of a word read in `64` steps a column,
columns of `U` words: the lanes' candidates at `whirPrices`, at most `whirLaneCands c` per lane,
at most `c.listHi` survivors. -/
def whirPrunePrice (c : Params.Cert) (U : ℕ) : ℕ :=
  pruneBound c.κ c.R U 64 U (decoderLaneBoundPM whirPrices c.κ c.R (certThr c) 13)
    (whirLaneCands c) c.listHi

/-- The pruning's price at every level of every admissible ladder, on at most `192` lanes. -/
def whirPruneMax : ℕ := 2 ^ 99

/-- The decoded messages at every level of every admissible ladder. -/
def whirListMax : ℕ := 2 ^ 25

end
end Recursion.Steps

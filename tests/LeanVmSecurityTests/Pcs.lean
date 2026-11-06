/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Pcs.Decoder
public import LeanVmSecurity.Pcs.Radius
meta import LeanVmSecurity.Pcs.Decoder
meta import LeanVmSecurity.Pcs.Radius

/-! Executable regressions for numeric cube indexing, discrete radii and basis conversion. -/

@[expose] public section
namespace LeanVmSecurityTests.Pcs
open LeanVmSecurity.Field LeanVmSecurity.Pcs CompPoly

#guard (List.finRange 256).all fun i => (cubeEquiv 8).symm (mask 8 i) = i
#guard ((cubeEquiv 0).symm (fun i => Fin.elim0 i)).val = 0
#guard agreementCutoff 8192 16384 3 = 15447
#guard agreementCutoff 512 8192 3 = 2728
#guard agreementCutoff 32 4096 3 = 476
#guard !(decide (johnsonAgreement 8192 16384 3 15446)) &&
  decide (johnsonAgreement 8192 16384 3 15447)
#guard !(decide (johnsonAgreement 512 8192 3 2727)) &&
  decide (johnsonAgreement 512 8192 3 2728)
#guard !(decide (johnsonAgreement 32 4096 3 475)) &&
  decide (johnsonAgreement 32 4096 3 476)

/-- A linear polynomial whose normalized novel coefficients are one and one. -/
def linearMessage : Whir.Table K 2 := polynomialMessage 2 (by decide)
  (CPolynomial.C 1 + CPolynomial.X)

#guard (List.finRange 4).map (fun i => linearMessage (mask 2 i)) = [1, 1, 0, 0]

end LeanVmSecurityTests.Pcs

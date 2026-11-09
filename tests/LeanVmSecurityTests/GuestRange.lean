/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangePinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangePinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Full emitted-range acceptance and mutations of source-control and return-ABI certificates. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestRange
open LeanVmSecurity.Recursion.Translation
open Dsl

#guard match Pinned.parsed with
  | none => false
  | some raw => RangePinned.accepted raw

#guard match Pinned.parsed with
  | none => false
  | some raw => (RangePinned.certificates.all fun (f, certificate) =>
      !Range.validate Dsl.Pinned.source raw f { certificate with condition := certificate.condition + 1 })

#guard match Pinned.parsed with
  | none => false
  | some raw => (RangePinned.certificates.all fun (f, certificate) =>
      !Range.validate Dsl.Pinned.source raw { f with size := f.size - 1 } certificate)

#guard match Pinned.parsed with
  | none => false
  | some raw => (RangePinned.certificates.all fun (f, certificate) =>
      !Range.validate Dsl.Pinned.source raw f { certificate with transfers := [] })

#guard match Pinned.parsed with
  | none => false
  | some raw => (RangePinned.certificates.all fun (f, certificate) =>
      !Range.validate Dsl.Pinned.source raw f { certificate with source := .returned [] })

end LeanVmSecurityTests.GuestRange

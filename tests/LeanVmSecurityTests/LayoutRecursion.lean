/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest
public import LeanVmSecurity.Wire.Announcement
meta import LeanVmSecurity.Wire.Announcement

/-! Announcement parsing, public cap rejection and heterogeneously sized child records. -/

@[expose] public section
namespace LeanVmSecurityTests.LayoutRecursion
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol

/-- A small program for checking production parameter construction. -/
def program : Program := ⟨1, by decide, fun _ => .setConstant (gpow 2) 0⟩

/-- Eight setup scalars transported without any subsequent prover messages. -/
def announcementBytes (scalars : Fin 8 → E) : Wire.ProofBytes :=
  Wire.Transport.serialize ⟨⟨List.ofFn scalars, by simp only [List.length_ofFn]; decide⟩, ⟨[], by decide⟩⟩

/-- Different memory dimensions and row counts survive parsing; malformed scalars and caps reject. -/
def announcementRegression : IO Unit := do
  let first : Compiled.Announcement := ⟨⟨![0, 0, 1, 0, 0, 0], 16⟩, 1⟩
  let second : Compiled.Announcement := ⟨⟨![3, 2, 4, 1, 0, 1], 17⟩, 2⟩
  for announcement in [first, second] do
    unless decide (parse announcement = some announcement) do
      throw (IO.userError "announcement round trip changed a setup integer")
  let some firstParams := Compiled.paramsOf program Instance.productionChoices ⟨fun _ => 0⟩ first |
    throw (IO.userError "first valid layout rejected")
  let some secondParams := Compiled.paramsOf program Instance.productionChoices ⟨fun _ => 0⟩ second |
    throw (IO.userError "second valid layout rejected")
  unless firstParams.1 != secondParams.1 do
    throw (IO.userError "different memory dimensions share a fixed parameter setup")
  let invalid := [
    { first with layout := { first.layout with memoryLog := 15 } },
    { first with layout := { first.layout with memoryLog := 33 } },
    { first with layout := { first.layout with memoryLog := 32 } },
    { first with layout := { first.layout with executed := fun _ => 2 ^ 32 + 1 } },
    { first with rate := 0 }, { first with rate := 5 }]
  for announcement in invalid do
    unless (Compiled.paramsOf program Instance.productionChoices ⟨fun _ => 0⟩ announcement).isNone do
      throw (IO.userError "invalid production cap accepted")
  let upper := fun i : Fin 8 => if i.val = 0 then E.ofLimbs (K.ofBits 16) 1 0 else first.scalars i
  unless (Wire.parseAnnouncement (announcementBytes upper)).isNone do
    throw (IO.userError "announcement upper limb accepted")
  let short : Wire.Transport := ⟨⟨(List.ofFn first.scalars).take 7, by simp only [List.length_take, List.length_ofFn]; decide⟩,
    ⟨[], by decide⟩⟩
  unless (Wire.parseAnnouncement short.serialize).isNone do
    throw (IO.userError "truncated announcement accepted")
where
  /-- Parse the initial eight scalars from their production transport. -/
  parse (announcement : Compiled.Announcement) := Wire.parseAnnouncement (announcementBytes announcement.scalars)

#eval announcementRegression

/-- The guest interface accepts two children with independently indexed transcript bodies. -/
def heterogeneousChildren (setup : Recursion.Setup)
    (first second : Compiled.CheckedAnnouncement setup.program)
    (firstBody : Recursion.Node.OccurrenceProof (setup.node first))
    (secondBody : Recursion.Node.OccurrenceProof (setup.node second))
    (firstStatement secondStatement : Recursion.Statement setup)
    (firstEmitted secondEmitted : Recursion.Claim setup) : List (Recursion.Child setup) :=
  [⟨{ firstStatement with announcement := first.val }, ⟨first, firstBody⟩, firstEmitted⟩,
    ⟨{ secondStatement with announcement := second.val }, ⟨second, secondBody⟩, secondEmitted⟩]

end LeanVmSecurityTests.LayoutRecursion

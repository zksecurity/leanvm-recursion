/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Verifier
public import LeanVmSecurity.Compiled.Indexed

/-! Production setup discovery from the eight initial proof scalars. -/

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- Decode the eight setup integers, rejecting missing scalars and nonzero upper limbs. -/
def parseAnnouncement (bytes : ProofBytes) : Option Compiled.Announcement := do
  let transport ← parseTransport bytes
  match transport.stream.val with
  | memory :: xor :: mul :: set :: deref :: jump :: keccak :: rate :: _ =>
    let nat := fun scalar : E => (scalar.limb 0).toBitVec.toNat
    let announcement : Compiled.Announcement :=
      ⟨⟨![nat xor, nat mul, nat set, nat deref, nat jump, nat keccak], nat memory⟩, nat rate⟩
    if transport.stream.val.take 8 = List.ofFn announcement.scalars then some announcement else none
  | _ => none

/-- A parsed proof body carries its own checked production announcement. -/
structure AnnouncedBody (prog : Semantics.Program) (choices : Instance.JohnsonChoices) where
  /-- The cap certificate for the eight setup scalars read from these bytes. -/
  announcement : Compiled.CheckedAnnouncement prog
  /-- The body is parsed at the dimensions derived from that announcement. -/
  body : ProofBody (setupData (announcement.params choices ⟨fun _ => 0⟩))

/-- Discover the setup in the proof, check its caps, and parse the body at those dimensions. -/
def parseAnnounced (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (bytes : ProofBytes) : Option (AnnouncedBody prog choices) := do
  let announcement ← parseAnnouncement bytes
  if valid : announcement.Valid prog then
    let checked : Compiled.CheckedAnnouncement prog := ⟨announcement, valid⟩
    let body ← parse (setupData (checked.params choices ⟨fun _ => 0⟩)) bytes
    return ⟨checked, body⟩
  else none

/-- Verify with the production setup discovered in this proof's setup bytes. -/
def verifyAnnouncedBytes (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (statement bytecode : ByteArray) (bytes : ProofBytes) : Bool :=
  match parsePublicInput statement, parseAnnounced prog choices bytes with
  | some input, some parsed =>
    check (setupData (parsed.announcement.params choices ⟨fun _ => 0⟩)) bytecode input parsed.body
  | _, _ => false

/-- A parsed announcement selects exactly the certified parameter constructor. -/
theorem parseAnnounced_params (prog : Semantics.Program) (choices : Instance.JohnsonChoices)
    (parsed : AnnouncedBody prog choices) (input : Semantics.PublicInput) :
    Compiled.paramsOf prog choices input parsed.announcement.val =
      some ⟨Instance.stackVars prog parsed.announcement.val.layout, Instance.packs parsed.announcement.val.layout,
        parsed.announcement.params choices input⟩ := by
  simp only [Compiled.paramsOf, parsed.announcement.property, ↓reduceDIte, Compiled.CheckedAnnouncement.params]

end LeanVmSecurity.Wire

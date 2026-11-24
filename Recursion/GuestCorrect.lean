/-
  Recursion.GuestCorrect

  The salted guest is correct.
-/

module

public import RecursionStatement.Salted.TreeProgram
public import LeanVM.SaltedGuest.EndCorrect

/-!
# The salted guest is correct

**`saltedGuest_correct`**: the salted guest (`saltedGuest`, leanVM's
`LeanVM/SaltedGuest/EndDecoder.lean`) is correct (`SaltedGuest.Correct`). leanVM's
`End.saltedGuest_correct` (`LeanVM/SaltedGuest/EndCorrect.lean`) states its four clauses: it is
knowledge sound; on a valid execution of at most `2^30` steps its decoder runs within `2^52` steps,
and a decoded statement and its children's have at most `2^20` signature claims; its batching
hints have at most `log₂ |bytecode|` rounds; and its decoder program has at most `2^64` bits.

The recursion's decoder bound `decoderBound` is `2^51`: on a valid execution of at most `2^30`
steps the decoder's price is at most `saltedPrice30` (leanVM's
`Bounds.saltedDecoderPrice_le_of_steps30`), which is `2053965827132468`, about `2^50.87`, so at
most `2^51` (**`saltedPrice30_le`**).
-/

namespace Recursion.Salted

open LeanVM.SaltedGuest.End (saltedGuest)

@[expose] public section

/-- **The salted decoder's price at `2^30` steps is at most `2^51`.** -/
theorem saltedPrice30_le : LeanVM.SaltedGuest.Bounds.saltedPrice30 ≤ 2 ^ 51 := by
  decide +kernel

/-- **The salted guest is correct**: knowledge sound, its decoder within `2^51` steps on an
execution of at most `2^30` steps, its decoded statements of at most `2^20` signature claims, its
batching hints of at most `log₂ |bytecode|` rounds and its decoder program of at most `2^64`
bits. -/
theorem saltedGuest_correct : saltedGuest.Correct :=
  let h := LeanVM.SaltedGuest.End.saltedGuest_correct
  ⟨h.1, fun input t hv ↦
      ⟨fun hs ↦ (LeanVM.SaltedGuest.Bounds.saltedDecoderPrice_le_of_steps30 hv hs).trans
        saltedPrice30_le, (h.2.1 input t hv).2⟩, h.2.2.1, h.2.2.2⟩

end
end Recursion.Salted

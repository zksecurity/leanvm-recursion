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
`End.saltedGuest_correct` (`LeanVM/SaltedGuest/EndCorrect.lean`) states three of its clauses: it
is knowledge sound; on a valid execution of at most `2^30` steps its decoder runs within `2^52`
steps, and a decoded statement and its children's have at most `2^20` signature claims; and its
batching hints have at most `log₂ |bytecode|` rounds.

The recursion's decoder bound `decoderBound` is `2^51`: on a valid execution of at most `2^30`
steps the decoder's price is at most `saltedPrice30` (leanVM's
`Bounds.saltedDecoderPrice_le_of_steps30`), which is `2053965829417304`, about `2^50.87`, so at
most `2^51` (**`saltedPrice30_le`**).

The decoder program has at most `2^26` bits (**`saltedGuest_decoderBits`**): leanVM bounds its bit
length by `Decoder.saltedDecoderBitsBound` (`Decoder.bits_le`, `Decoder.sum_ofList_le`), which is
`57790849`, about `2^25.8`, and the kernel evaluates it below `2^26`
(**`saltedDecoderBitsBound_le`**).
-/

namespace Recursion.Salted

open LeanVM.SaltedGuest.End (saltedGuest)

@[expose] public section

/-- **The salted decoder's price at `2^30` steps is at most `2^51`.** -/
theorem saltedPrice30_le : LeanVM.SaltedGuest.Bounds.saltedPrice30 ≤ 2 ^ 51 := by
  decide +kernel

/-- **The salted decoder's bound on its bit length is at most `2^26`.** -/
theorem saltedDecoderBitsBound_le :
    LeanVM.SaltedGuest.Decoder.saltedDecoderBitsBound ≤ 2 ^ 26 := by
  decide +kernel

open LeanVM.Cost LeanVM.SaltedGuest.Decoder in
/-- **The salted guest's decoder program has at most `2^26` bits.** -/
theorem saltedGuest_decoderBits : saltedGuest.decoder.bits ≤ 2 ^ 26 := by
  have h1 := bits_le saltedDecoder
  have hl : saltedDecoder.toList.length = saltedDecoderLength := size_ofList _
  have h2 := sum_ofList_le (termB saltedDecoderLength)
    (decoderProgramBodiesOf decTopKC.costIdx decTopKC.costDeps)
  rw [hl] at h1
  have e : saltedDecoder = MachineProgram.ofList
      (decoderProgramBodiesOf decTopKC.costIdx decTopKC.costDeps) := rfl
  rw [← e] at h2
  have h := saltedDecoderBitsBound_le
  unfold saltedDecoderBitsBound at h
  unfold saltedDecoderLength at hl h1 h2 h
  unfold decoderProgramBodiesOf at h2
  unfold LeanVM.SaltedGuest.End.saltedGuest
  dsimp only
  omega

/-- **The salted guest is correct**: knowledge sound, its decoder within `2^51` steps on an
execution of at most `2^30` steps, its decoded statements of at most `2^20` signature claims, its
batching hints of at most `log₂ |bytecode|` rounds and its decoder program of at most `2^26`
bits. -/
theorem saltedGuest_correct : saltedGuest.Correct :=
  let h := LeanVM.SaltedGuest.End.saltedGuest_correct
  ⟨h.1, fun input t hv ↦
      ⟨fun hs ↦ (LeanVM.SaltedGuest.Bounds.saltedDecoderPrice_le_of_steps30 hv hs).trans
        saltedPrice30_le, (h.2.1 input t hv).2⟩, h.2.2.1, saltedGuest_decoderBits⟩

end
end Recursion.Salted

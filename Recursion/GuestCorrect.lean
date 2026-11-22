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
-/

namespace Recursion.Salted

open LeanVM.SaltedGuest.End (saltedGuest)

@[expose] public section

/-- **The salted guest is correct**: knowledge sound, its decoder within `2^52` steps on an
execution of at most `2^30` steps, its decoded statements of at most `2^20` signature claims, its
batching hints of at most `log₂ |bytecode|` rounds and its decoder program of at most `2^64`
bits. -/
theorem saltedGuest_correct : saltedGuest.Correct :=
  let h := LeanVM.SaltedGuest.End.saltedGuest_correct
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end
end Recursion.Salted

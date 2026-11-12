/-
  Recursion.Game

  The closed escape game decides the escape over complete words.
-/

module

public import RecursionStatement.Game
public import Recursion.Doom.Game
public import Recursion.Doom.Whir

/-!
# The escape game

The stacked opening is decided (`Doom.stackedDecides`), hence the Keccak reduction and what follows
it (`Doom.keccakDecides`), hence leanVM's doom on every run (`Doom.doomFrom_iff`) and the escape
game (`Doom.escapeGameWith_iff`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- **The computed doom is leanVM's.** -/
theorem leanVmDoomDecides_holds : LeanVmDoomDecides :=
  fun prog _ _ hr ↦ Doom.doomFrom_iff (Doom.keccakDecides (Doom.stackedDecides prog)) hr

/-- **The escape game decides the escape over complete words.** -/
theorem escapeGameDecides_holds : EscapeGameDecides :=
  fun prog input hash perm L π ↦
    Doom.escapeGameWith_iff prog input (Doom.keccakDecides (Doom.stackedDecides prog)) hash perm L π

end
end Recursion

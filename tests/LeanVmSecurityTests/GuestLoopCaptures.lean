/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopCutpoints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Anchors

/-! Equal contents of copied loop captures do not identify their distinct physical frame runs. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurityTests.GuestLoopCaptures
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A single stack capture occupies the helper's ordinary first parameter cell. -/
def map : FrameMap := [("capture", ⟨none, .stack 2 1⟩)]

/-- Every defined cell has equal contents, so the physical distinction is independent of copied data. -/
def read (_ : K) : Option E := some 0

/-- By-value transfer preserves every cell independently of the two physical iteration-frame bases. -/
theorem copied (a b : K) : Transfer read (.stackBuf 1) (.buffer a 1) (.buffer b 1) := by
  change 1 = 1 ∧ 1 = 1 ∧ ∀ i, i < 1 → read (a * gpow i) = read (b * gpow i)
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- The capture is represented exactly in its original frame. -/
theorem original (fp : K) : map.Represents (map.environment read fp) read fp :=
  map.represents_environment read fp

/-- The same exact environment cannot be represented by a capture copied to a distinct physical frame run. -/
theorem distinct (before after : K) (different : before * gpow 2 ≠ after * gpow 2) :
    ¬ map.Represents (map.environment read before) read after := by
  intro represented
  have same := represented "capture"
  change some (⟨.buffer (before * gpow 2) 1, none⟩ : Binding) =
    some (⟨.buffer (after * gpow 2) 1, none⟩ : Binding) at same
  have bases := congrArg (fun binding : Binding => binding.value) (Option.some.inj same)
  exact different (Value.buffer.inj bases).1

/-- Source address observation exposes the original physical buffer base directly. -/
theorem address (ast : Ast) (fp : K) :
    Eval ast read (map.environment read fp) (.call "addr" [.var "capture"])
      (.scalar (ofK (fp * gpow 2))) := by
  exact .addr (.var (b := ⟨.buffer (fp * gpow 2) 1, none⟩) rfl)

/-- Equal-content by-value captures can expose different source addresses. -/
theorem different_addresses (before after : K) (different : before * gpow 2 ≠ after * gpow 2) :
    ofK (before * gpow 2) ≠ ofK (after * gpow 2) := fun same => different (ofK_injective same)

/-- The enclosing physical run remains exactly represented through a checked saved frame pointer. -/
theorem anchored (image : K → Option E) (before after : K)
    (saved : image (after * gpow 1) = some (ofK before)) :
    (map.anchor [1]).Represents (map.environment image before) image after :=
  (map.represents_environment image before).anchor [1]
    (Compiler.resolveFrame_saved image after before 1 saved)

/-- Anchored indexing reads the enclosing run at its original physical address. -/
example : (map.anchor [1]).encode ⟨[], []⟩ (.index (.var "capture") (.lit 0)) =
    some (.scalar (.load (Compiler.frameTerm [1]) (gpow 2 * gpow 0))) := by rfl

end LeanVmSecurityTests.GuestLoopCaptures

/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expansion
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expansion

/-! Exact-frame translation checks, poisoned metadata and static specialization regressions. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurityTests.GuestFrameCheck
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A source context with no user functions or top-level arrays. -/
def ast : Ast := ⟨[], []⟩

/-- A physical buffer alias, scalar advice and a constrained binding share the exact declared frame. -/
def body : List Stmt := [
  .let_ 1 "buffer" (.stackBuf 4),
  .let_ 2 "view" (.slice (.var "buffer") (.lit 1) (.lit 3)),
  .letHintWitness 3 "advice" "stream",
  .let_ 4 "x" (.lit 7),
  .assertEq 5 (.var "advice") (.var "x")]

/-- The actual bytecode constraint fixes the hinted scalar cell. -/
def premises : List Equation := [⟨.local (gpow 10), .constant (literal 7)⟩]

/-- Every source binding identifies its exact physical destination and static reading. -/
def clauses : List FrameClause := [
  .stack 2,
  .binding ⟨none, .stack 3 2⟩ .pure,
  .hint 10,
  .binding ⟨some 7, .scalar 10⟩ (.scalar (.symm (.premise 0))),
  .assertion (.left (.premise 0))]

#guard (checkFrameBlock ast premises [] body clauses).isSome
#guard (checkFrameBlock ast premises [] body (clauses.set 1 (.binding ⟨none, .stack 4 2⟩ .pure))).isNone
#guard (checkFrameBlock ast premises [] body (clauses.set 2 (.hint 11))).isNone
#guard (checkFrameBlock ast premises [] body (clauses.set 3
  (.binding ⟨some 8, .scalar 10⟩ (.scalar (.symm (.premise 0)))))).isNone
#guard (checkFrameBlock ast [] [] body clauses).isNone
#guard (checkFrameBlock ast premises [] body (clauses.take 4)).isNone

#guard (checkFrameStep ast [("buffer", ⟨none, .stack 2 4⟩)] []
  (.hintWitness 6 (.var "buffer") "stream") (.advice (.computed .pure))).isSome
#guard (checkFrameStep ast [("pointer", ⟨none, .scalar 10⟩)] premises
  (.hintWitness 6 (.var "pointer") "stream") (.advice (.computed (.scalar (.left (.premise 0)))))).isSome
#guard (checkFrameStep ast [("pointer", ⟨none, .scalar 11⟩)] premises
  (.hintWitness 6 (.var "pointer") "stream") (.advice (.computed (.scalar (.left (.premise 0)))))).isNone

/-- Every accepted sample executes in any image satisfying its actual instruction constraint. -/
theorem checked_body (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ next, Block ast read [] body (.next next) := by
  have checked : (checkFrameBlock ast premises [] body clauses).isSome = true := by decide
  obtain ⟨result, accepted⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨next, execution, _⟩ := checkFrameBlock_sound ast premises read fp valid body clauses [] result []
    (by intro name; rfl) accepted
  exact ⟨next, execution⟩

/-- Integer readings retain their own arithmetic even when the runtime cell is unavailable. -/
def staticMap : FrameMap := [("n", ⟨some 3, .scalar 50⟩), ("buffer", ⟨none, .stack 2 4⟩)]

#guard staticMap.integer ast (.add (.var "n") (.lit 5)) == some 8
#guard staticMap.integer ast (.call "len" [.var "buffer"]) == some 4
#guard (staticMap.encode ast (.index (.var "buffer") (.lit 4))).isNone
#guard (staticMap.encode ast (.slice (.var "buffer") (.lit 3) (.lit 2))).isNone
#guard (staticMap.encode ast (.slice (.var "buffer") (.lit 0) (.lit 5))).isNone
#guard (staticMap.encode ast (.lit (2 ^ 128))).isNone
#guard (staticMap.encode ast (.fieldDiv (.lit 0) (.lit 0))).isNone

#guard checkFrameStore ast staticMap [⟨.local (gpow 3), .constant (literal 7)⟩]
  (.var "buffer") (.lit 1) (.lit 7) (.premise 0)
#guard !checkFrameStore ast staticMap [⟨.local (gpow 6), .constant (literal 7)⟩]
  (.var "buffer") (.lit 4) (.lit 7) (.premise 0)
#guard (encodeStore ast [] (.lit 1) (.gpow 3)).isSome

#guard (checkFrameBlock ast premises [] [.let_ 1 "values" (.listLit [.lit 7])]
  [.initialized 10 [.premise 0]]).isSome
#guard (checkFrameBlock ast premises [] [.let_ 1 "values" (.listLit [.lit 7])]
  [.initialized 11 [.premise 0]]).isNone
#guard (checkFrameBlock ast premises [] [.let_ 1 "values" (.listLit [.lit 7, .lit 7])]
  [.initialized 10 [.premise 0]]).isNone

/-- Unrolled counter substitution keeps the final iteration's lexical binding. -/
def unrollClauses : List FrameClause := [
  .binding ⟨some 0, .constant (0, 0, 0)⟩ (.scalar (.constant (literal 0))),
  .binding ⟨some 1, .constant (1, 0, 0)⟩ (.scalar (.constant (literal 1)))]

#guard (checkFrameUnroll ast [] [] "i" (.lit 0) (.lit 2)
  [.let_ 1 "x" (.var "i")] unrollClauses).isSome
#guard (checkFrameUnroll ast [] [] "i" (.lit 2) (.lit 1) [] []).isNone
#guard (checkFrameUnroll ast [] [] "i" (.lit 0) (.lit 2)
  [.let_ 1 "x" (.var "i")] (unrollClauses.take 1)).isNone
#guard (staticMap.specialize ast [⟨"N", .const⟩] [.add (.var "n") (.lit 5)]
  [.let_ 1 "x" (.var "N")]).isSome

/-- Dynamic allocations evaluate the size but leave the advised pointer origin unread. -/
example : (heapAllocation [] "heap" (.scalar 20)).environment (fun _ => none) 1 =
    [("heap", ⟨.scalar 0, none⟩)] := rfl

#guard (checkFrameStep ast [] [] (.let_ 1 "heap" (.heapBufDyn (.lit 8)))
  (.heapDynamic 20 (.computed (.constant (literal 8))))).isSome
#guard (checkFrameStep ast [("size", ⟨none, .scalar 2⟩)] []
  (.let_ 1 "heap" (.heapBufDyn (.var "size"))) (.heapDynamic 20 (.computed (.constant 8)))).isNone

/-- An unread allocation pointer can be scaled at its exact lexical location. -/
def lexicalPointer : FrameMap := [("allocation", ⟨none, .scalar 10⟩)]

/-- The destination preserves the compiler's original base and generator offset. -/
def lexicalTarget : Compiler.FrameBinding := ⟨none, .address (some 10) 4 none⟩

/-- Scaling does not introduce an addressability premise for an unused pointer. -/
def lexicalStatement : Stmt := .let_ 1 "slice" (.mul (.var "allocation") (.gpow 4))

#guard (checkFrameStep ⟨[], []⟩ lexicalPointer [] lexicalStatement (.lexicalScale lexicalTarget)).isSome
#guard (checkFrameStep ⟨[], []⟩ lexicalPointer [] lexicalStatement
  (.lexicalScale ⟨none, .address (some 11) 4 none⟩)).isNone
#guard (checkFrameStep ⟨[], []⟩ lexicalPointer [] lexicalStatement
  (.lexicalScale ⟨none, .address (some 10) 5 none⟩)).isNone
#guard (checkFrameStep ⟨[], []⟩ lexicalPointer [] lexicalStatement
  (.lexicalScale { lexicalTarget with integer := some 4 })).isNone
#guard (checkFrameStep ⟨[], []⟩ [] [] lexicalStatement (.lexicalScale lexicalTarget)).isNone

#guard (checkFrameStep ast [("size", ⟨none, .scalar 2⟩)] []
  (.let_ 1 "heap" (.heapBufDyn (.var "size"))) (.heapDynamic 20 .lexical)).isSome
#guard (checkFrameStep ast [("size", ⟨none, .stack 2 1⟩)] []
  (.let_ 1 "heap" (.heapBufDyn (.var "size"))) (.heapDynamic 20 .lexical)).isNone
#guard (checkFrameStep ast [] []
  (.let_ 1 "heap" (.heapBufDyn (.var "missing"))) (.heapDynamic 20 .lexical)).isNone

end LeanVmSecurityTests.GuestFrameCheck

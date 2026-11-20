# One doom program: report

Branch `one-doom` of `zksecurity/leanvm-recursion`, from `recursion` at `7c75203`, one commit `9894de6`. The full `lake build` passes (6387 jobs; 6389 before, two modules fewer). The diff adds no `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or heartbeat options; the pinned `#guard_msgs` axiom checks pass.

## Layout

- `RecursionStatement/Doom.lean`: `doomAt σ prog input` (namespace `Recursion`) is the executable doom, `Doom.leanVmWith σ prog input (Doom.stackCands prog) (Doom.whirTail prog)`; `leanVmDoom prog input := doomAt deployedSegments prog input`; `escapeGame`, `LeanVmDoomDecides`, `EscapeGameDecides` as before.
- `RecursionStatement/Doom/Segments.lean` (moved from `Seg/Relations.lean`): `Segments`, `deployedSegments` and leanVM's relations at `σ`. They keep the namespace `Recursion.Seg` (`Seg.inst`, `Seg.colAt`, `Seg.M3Holds`, `Seg.WireHolds`, ...): about 700 references in `Recursion/Seg/` use it, and `Seg.X` reads as leanVM's `X` at segment functions.
- `RecursionStatement/Doom/{Bus,Table,Commit,Pub,Keccak,Ring,Cert}.lean`: each phase that reads a segment is defined once, in place of the parameterless one, in namespace `Recursion.Doom`, with `σ` as first argument: `abB`, `abB4`, `gkrB`, `busAtB`, `busTailB4`, `busThenB4`, `tableRelB`, `tableSumcheckB`, `tablePhaseB`, `busTableB`, `commitDoomB`, `commitPostB`, `commitB`, `claimsHoldB`, `auxB`, `pubPreB`, `pubPostB`, `pubPhaseB`, `pubPartB`, `pubGuardB` (new in `Doom/Pub`), `restPubB`, `gkrKB`, `keccakPhaseKB`, `keccakPartB`, `restB`, `realB`, `leanVmB`, `doomFrom`, `leanVmWith`. The parts that read no segment are unchanged. `escapeGameWith` takes no `σ` and reads `doomFrom deployedSegments`.
- `RecursionStatement/Doom/Relations.lean` keeps `hdoomB`, `memB` and the instances the doom uses; the instances for leanVM's own relations, used only by the deleted copies, are gone.
- `RecursionStatement/Seg/`: `Keys.lean`, `Guard.lean`, `Test.lean` only.
- Proofs: `Recursion/Seg/Decide.lean` (the doom at `σ` decides `Seg.leanVmSpec σ`) stays where it was. `Recursion/Doom/` proves that the doom at `deployedSegments` decides leanVM's `leanVmSpec`. In `Recursion/Density/`, the form lemmas (`FrontBus`, `FrontKeccak`) hold at any `σ`, and `Nest`, `Split`, `Front`, `FrontDecides` are at `deployedSegments`. `Recursion/Seg/Guard.lean`: past `committed` the reduction's doom is the same at any two segment functions (`gkrKB_pastCommitted σ σ'`, `keccakPhaseKB_pastCommitted`, `keccakPartB_pastCommitted`).

## End statements whose text changed

`SegmentDoomReadsKeys` (`RecursionStatement/Seg/Keys.lean`), `Seg.doomAt` → `doomAt`:

```lean
def SegmentDoomReadsKeys : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (σ σ' : Segments) (h h' : List Ev),
    h <+: h' → NoBnd h h' → (∀ k ∈ Seg.segmentKeys prog h, σ k.1 k.2 = σ' k.1 k.2) →
    doomAt σ prog input h' = doomAt σ' prog input h'
```

`SegmentDoomAfterProduct` (`RecursionStatement/Seg/Guard.lean`), at the definitions that remain:

```lean
def SegmentDoomAfterProduct : Prop :=
  ∀ (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog)) (input : PublicInput)
    (cl : List Verifier.ColumnClaim)
    (dS : List Verifier.ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (p₀ : List E) (pc : List Verifier.ColumnClaim) (h₀ l₁ l₂ : List Ev) (σ : Segments),
    Doom.pubPointOf cl = some p₀ →
    (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).after l₁ =
      some (.ret pc) →
    Seg.PastCommitted l₂ →
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    Doom.restPubB σ prog s ρ cs input cl (Doom.keccakPartB σ prog s ρ cs dS) h₀ (l₁ ++ l₂) =
      (Doom.pubGuardB σ prog s ρ cs input cl p h₀ &&
        Doom.pubPartB deployedSegments prog s ρ cs input cl p
          (Doom.keccakPartB deployedSegments prog s ρ cs dS) h₀ (l₁ ++ l₂))
```

`SegmentDoomSparse` (`RecursionStatement/Seg/Test.lean`), `Seg.doomAt` → `doomAt`:

```lean
def SegmentDoomSparse : Prop :=
  ∀ (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput) {h : List Ev}
    {p : VerifierProgram Bool}, (programOf prog input).Reachable h → Boundary h →
    (programOf prog input).after h = some p → doomAt σ prog input h = true →
    (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (fun h ↦ doomAt σ prog input h = true) h p ≤
      2⁻¹ ^ 128
```

`leanVmDoom` (`RecursionStatement/Doom.lean`), which `LeanVmDoomDecides`, `escapeGame` and the referee read; their text is unchanged:

```lean
def doomAt (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev) : Bool :=
  Doom.leanVmWith σ prog input (Doom.stackCands prog) (Doom.whirTail prog) h

def leanVmDoom (prog : LeanIsaProgram) (input : PublicInput) (h : List Ev) : Bool :=
  doomAt deployedSegments prog input h
```

`LeanVmDoomDecides`, `EscapeGameDecides`, `WitnessCIRefereeDecides`, `SegmentKeysBound`, `SplitDoomSparse`, `SplitDoomDecides`, `leanVmSplitTest`, `guestHalvesSplitEscape`: text unchanged, still proved and pinned.

## Merged or removed

- `SegmentDoomDecides` is `LeanVmDoomDecides` by definition: removed, with `segmentDoomDecides` and its axiom check in `Recursion/Theorems.lean`. The README, `docs/games.md` and the `Theorems.lean` docstring cite `leanVmDoomDecides`. `Seg.splitDoom_iff` uses `leanVmDoomDecides`.
- `Recursion/Seg/Agree.lean` (`doomAt_deployed`, `doomAt_deployed_iff`, `leanVmWith_deployed` and the other `_deployed` equalities): removed. `claimTrueB_endStates_deployed` moved to `Recursion/Doom/Keccak.lean`: at Keccak's segments the states twelve rounds into each segment are leanVM's `statesAt` at depth `0`; the leanVM-side `decides_gkrK` needs it. It relates `Seg.endStates` to leanVM's `KeccakGkr.statesAt`, not two copies.
- `RecursionStatement/Seg/Doom.lean`, and the parameterless versions of the definitions listed under the layout (28 of them; `pubGuardB` is new): removed.

## Line counts

`find RecursionStatement Recursion -name '*.lean' | xargs cat | wc -l`: 37101 before, 36677 after (−424). The diff: 42 files, +575, −999.

## Not done: one set of decide proofs

The decide proofs still come in two families over the same Booleans. `Recursion/Seg/Decide.lean` proves that `doomAt σ` decides the group specification `Seg.leanVmSpec σ` (`decides_ab` … `decides_leanVmSpec`, `doomFrom_iff`, `doomAt_iff`). `Recursion/Doom/` proves that `doomAt deployedSegments` decides leanVM's `leanVmSpec`, a `Spec` (`Doom.decides_ab` … `Doom.decides_leanVmSpec`, `Doom.doomFrom_iff`). The obstructions to deriving the second from the first:

1. The phase specifications at `σ` (`Seg.Read.abSpec`, `Seg.busTableSpec`, `Seg.pubPhaseSpec`, `Seg.keccakPhaseSpec`, ...) are leanVM's compositions rebuilt on a column reader (`Recursion/Seg/BusSpec`, `TableSpec`, `PubSpec`, `KeccakSpec`), not leanVM's definitions applied to something. At `deployedSegments` their dooms are not usable as definitional equalities: `(Seg.busTableSpec deployedSegments …).D = (busTableSpec_leanIsa …).D := rfl` times out at 400000 heartbeats, and `Seg.KeccakPre deployedSegments … ↔ KeccakPre … := Iff.rfl` and the same for `Seg.PubPre` hit the maximum recursion depth at `maxRecDepth 10000`. The relations themselves do unify: `CommitPost`, `PubPost`, `WireHolds`, `auxAt`, `M3Holds`, `afterChallenge`, `busSeam` and `leaves` at `deployedSegments` are leanVM's by `rfl`, which the leanVM-side proofs use.
2. `Seg.gkrSpec σ` continues with leanVM's `midSpec` through `GroupSpec.ofMove`, whose doom is `True` on the empty local run. The doom of `Seg.leanVmSpec deployedSegments` therefore agrees with `(leanVmCert prog input).D` only on runs, not pointwise. A bridge `(Seg.leanVmSpec deployedSegments prog input).D [] h ↔ (leanVmCert prog input).D h` on reachable `h` would be an agreement proof through every composition from `gkrSpec` to `leanVmSpec`, and through every phase by propositional equalities because of 1: the length of the leanVM-side decide proofs it would replace.
3. The leanVM-side phase lemmas are also used by `Recursion/Density/FrontDecides.lean` (`frontSpec`, leanVM's composition at a family of candidates), so they stay in any case.

A smaller saving not taken: the leanVM side could use `Seg.commitDoomB_iff`, `Seg.commitPostB_iff` and `Seg.decides_commitSpec` at `deployedSegments` (`CommitPost` unifies), about 45 lines, but they sit in `Recursion/Seg/Decide.lean`, downstream of `Recursion/Doom/`; it needs `Seg.CommitDoom` and `Seg.CommitPost` moved out of `Recursion/Seg/Assemble.lean`.

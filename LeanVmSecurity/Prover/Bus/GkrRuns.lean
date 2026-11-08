/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.IdentityRuns
public import LeanVmSecurity.Prover.Bus.Packed8

/-! Quartic messages over retained runs of identity child rows. -/
set_option maxRecDepth 16384
@[expose] public section
namespace LeanVmSecurity.Prover.Bus

/-- Certified identity intervals for adjacent pairs of four-child rows. -/
abbrev IdentityPairRuns (values : ScalarBuffer) :=
  Array (IdentityRun (fun row => identityRow values (2*row) ∧ identityRow values (2*row+1)))

/-- Adjacent identity rows can be omitted before any of their eight children are loaded. -/
def pairIdentityRuns (values : ScalarBuffer) (runs : List (IdentityRun (identityRow values))) :
    IdentityPairRuns values :=
  (runs.map IdentityRun.coarsen).toArray

/-- Adding an empty quartic contribution leaves the accumulator unchanged. -/
theorem addTail_zero (coeffs : Vector Scalar 4) : addTail coeffs #v[zero,zero,zero,zero] = coeffs := by
  rw [addTail_eq]
  apply Vector.ext
  intro c hc
  have empty (i : Fin 4) : (#v[zero,zero,zero,zero] : Vector Scalar 4)[i] = zero := by
    fin_cases i <;> rfl
  apply BF64.WordExt3.toField_injective
  simp only [Vector.getElem_ofFn,empty,add,BF64.WordExt3.toField_add,zero_toField,add_zero,
    Fin.getElem_fin]

/-- One ordered quartic update, skipping certified identity pairs before their child loads. -/
@[inline] def trackedMessageStep (values equality : ScalarBuffer) (runs : List (IdentityRun (identityRow values)))
    (i : USize) (coeffs : Vector Scalar 4) : Vector Scalar 4 :=
  if inIdentityRuns (pairIdentityRuns values runs) i.toNat then coeffs
  else
    addTail coeffs (pairTail (equality.getD i zero)
      (values.getD (8*i) one) (values.getD (8*i+4) one)
      (values.getD (8*i+1) one) (values.getD (8*i+5) one)
      (values.getD (8*i+2) one) (values.getD (8*i+6) one)
      (values.getD (8*i+3) one) (values.getD (8*i+7) one))

/-- Accumulate quartic coefficients while skipping entire tracked identity pairs. -/
def roundTailTracked (values equality : ScalarBuffer) (runs : List (IdentityRun (identityRow values))) :
    Vector Scalar 4 :=
  CompStark.Sumcheck.indexFold equality.length.toUSize (trackedMessageStep values equality runs) 0 #v[zero,zero,zero,zero]

/-- Retained identity runs preserve every coefficient of the full packed message. -/
theorem roundTailTracked_eq (values equality : ScalarBuffer) (runs : List (IdentityRun (identityRow values))) :
    roundTailTracked values equality runs = roundTailPacked values equality := by
  unfold roundTailTracked roundTailPacked roundTailPackedWith
  apply congrArg (fun update => CompStark.Sumcheck.indexFold equality.length.toUSize update 0 #v[zero,zero,zero,zero])
  funext i coeffs
  dsimp only [trackedMessageStep]
  split
  · rename_i member
    obtain ⟨lo,hi⟩ := inIdentityRuns_valid (pairIdentityRuns values runs) i.toNat member
    have child := identityRow_pair_machine values i lo hi
    have h0 : values.getD (8*i) one = one := by simpa only [show Nat.toUSize 0 = (0 : USize) from rfl,USize.add_zero] using child ⟨0,by decide⟩
    have h1 : values.getD (8*i+1) one = one := child ⟨1,by decide⟩
    have h2 : values.getD (8*i+2) one = one := child ⟨2,by decide⟩
    have h3 : values.getD (8*i+3) one = one := child ⟨3,by decide⟩
    have h4 : values.getD (8*i+4) one = one := child ⟨4,by decide⟩
    have h5 : values.getD (8*i+5) one = one := child ⟨5,by decide⟩
    have h6 : values.getD (8*i+6) one = one := child ⟨6,by decide⟩
    have h7 : values.getD (8*i+7) one = one := child ⟨7,by decide⟩
    rw [h0,h1,h2,h3,h4,h5,h6,h7]
    simp only [pairTail,equal,decide_true,Bool.true_and,↓reduceIte,addTail_zero]
  · rfl

/-- Eight adjacent pair messages with transposed child columns and equality lanes. -/
structure Message8 where
  /-- Identity pairs omitted before reading child columns. -/
  skip : Vector Bool 8
  /-- Low-suffix equality factors. -/
  weights : Scalar8
  /-- Eight input child columns across eight adjacent pairs. -/
  children : Vector Scalar8 8

/-- Load one block of child columns, omitting all source reads of tracked identity pairs. -/
def loadMessage8 (values equality : ScalarBuffer) (pairs : IdentityPairRuns values)
    (block : Nat) : Message8 :=
  let skip := Vector.ofFn fun lane : Fin 8 => inIdentityRuns pairs (block*8+lane.val).toUSize.toNat
  ⟨skip,
    Scalar8.ofFn (fun lane => equality.getD (block*8+lane.val).toUSize zero),
    Vector.ofFn fun c => Scalar8.ofFn fun lane =>
      if skip[lane] then one
      else values.getD (8*(block*8+lane.val).toUSize+c.val.toUSize) one⟩

/-- Consume one lane from a transposed child-message block. -/
@[inline] def messageLane8 (packed : Message8) (lane : Fin 8) (coeffs : Vector Scalar 4) : Vector Scalar 4 :=
  if packed.skip[lane] then coeffs else
    addTail coeffs (pairTail (packed.weights.get lane)
      (packed.children[0].get lane) (packed.children[4].get lane)
      (packed.children[1].get lane) (packed.children[5].get lane)
      (packed.children[2].get lane) (packed.children[6].get lane)
      (packed.children[3].get lane) (packed.children[7].get lane))

/-- Accumulate messages from eight transposed child columns per loaded block. -/
def roundTailEight (values equality : ScalarBuffer) (runs : List (IdentityRun (identityRow values))) :
    Vector Scalar 4 :=
  foldEightLoaded equality.length (loadMessage8 values equality (pairIdentityRuns values runs)) messageLane8 #v[zero,zero,zero,zero]

/-- Transposed eight-lane closures preserve the exact identity-skipping message. -/
theorem roundTailEight_eq (values equality : ScalarBuffer) (runs : List (IdentityRun (identityRow values))) :
    roundTailEight values equality runs = roundTailTracked values equality runs := by
  unfold roundTailEight roundTailTracked
  have lanes : ∀ block lane (bound : block*8+lane.val < equality.length) coeffs,
      messageLane8 (loadMessage8 values equality (pairIdentityRuns values runs) block) lane coeffs =
        trackedMessageStep values equality runs (block*8+lane.val).toUSize coeffs := by
    intro block lane bound coeffs
    simp only [messageLane8,loadMessage8,trackedMessageStep,Fin.getElem_fin,Vector.getElem_ofFn,Scalar8.get_ofFn]
    split
    · rfl
    · simp_all only [show Nat.toUSize 0 = (0 : USize) from rfl,USize.add_zero]
      rfl
  rw [foldEightLoaded_eq equality.length _ _
    (fun coeffs i => trackedMessageStep values equality runs i.val.toUSize coeffs) lanes]
  rw [CompStark.Sumcheck.indexFold_zero,USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)]
  exact foldFinRange equality.length (fun coeffs i => trackedMessageStep values equality runs i.toUSize coeffs) _

/-- Native tracked messages use one transposed eight-lane load per block. -/
@[csimp] theorem roundTailTracked_code : @roundTailTracked = @roundTailEight := by
  funext values equality runs
  exact (roundTailEight_eq values equality runs).symm

/-- One restricted child coordinate, supplied without source reads for retained identity pairs. -/
@[inline] def foldTrackedValue (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (pairs : IdentityPairRuns values) (i : USize) (hi : i.toNat < values.length/8*4) : Scalar :=
  have fits : 2*(values.length/8)*4 ≤ values.length := by omega
  if inIdentityRuns pairs (i.toNat/4) then one
  else
    let low := 2*i-i%(4 : Nat).toUSize
    let high := low+(4 : Nat).toUSize
    have bounds := CompStark.Sumcheck.packedPairIndices (values.length/8) 4 values.length values.bounded fits i hi
    r.interpolate
      (values.data.read low (by dsimp only [low]; rw [bounds.1]; have := CompStark.Sumcheck.pairIndex_lt (values.length/8) 4 ⟨i.toNat,hi⟩; omega) values.bounded)
      (values.data.read high (by dsimp only [high,low]; rw [bounds.2]; have := CompStark.Sumcheck.pairIndex_lt (values.length/8) 4 ⟨i.toNat,hi⟩; omega) values.bounded)

/-- Restrict packed child columns, filling tracked identity pairs without reading their source rows. -/
def ScalarBuffer.foldTracked (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) : ScalarBuffer :=
  let out := values.length/8*4
  have bounded : 8*out < USize.size := by have := values.bounded; dsimp only [out]; omega
  ⟨out,CompStark.Sumcheck.fillScalars out bounded (foldTrackedValue values r (pairIdentityRuns values runs)),bounded⟩

/-- Skipping identity input reads preserves every packed output byte. -/
theorem ScalarBuffer.foldTracked_eq (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) : values.foldTracked r runs = values.foldChildren r := by
  unfold ScalarBuffer.foldTracked ScalarBuffer.foldChildren
  dsimp only
  congr 1
  unfold CompStark.Sumcheck.foldPacked
  apply congrArg (CompStark.Sumcheck.fillScalars _ _)
  funext i hi
  unfold foldTrackedValue
  split
  · rename_i member
    obtain ⟨lo,high⟩ := inIdentityRuns_valid (pairIdentityRuns values runs) (i.toNat/4) member
    have bound : i.toNat/4 < values.length/8 := by omega
    have property := identityRow_fold values r (i.toNat/4) bound lo high ⟨i.toNat%4,by omega⟩
    have index : 4*(i.toNat/4)+i.toNat%4 = i.toNat := by omega
    simp only [index,Nat.toUSize,USize.ofNat_toNat] at property
    unfold ScalarBuffer.getD CompStark.Sumcheck.PackedScalars.getD at property
    have nativeBound : i < (values.foldChildren r).length.toUSize := by
      change i < (values.length/8*4).toUSize
      rw [USize.lt_iff_toNat_lt,USize.toNat_ofNat_of_lt' (by have := values.bounded; omega)]
      exact hi
    rw [dite_eq_left nativeBound] at property
    change (CompStark.Sumcheck.foldPacked r (values.length/8) 4 values.length values.data
      values.bounded (by omega)).read i hi (by have := values.bounded; omega) = one at property
    rw [CompStark.Sumcheck.foldPacked_read] at property
    exact property.symm
  · rfl

/-- Fill each restricted eight-lane output block before writing its coefficient planes. -/
def ScalarBuffer.foldTrackedEight (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) : ScalarBuffer :=
  let pairs := pairIdentityRuns values runs
  let out := values.length/8*4
  have bounded : 8*out < USize.size := by have := values.bounded; dsimp only [out]; omega
  ⟨out,fillEight out bounded (fun block => Scalar8.ofFn fun lane =>
    if bound : block*8+lane.val < out then
      foldTrackedValue values r pairs (block*8+lane.val).toUSize (by
        rw [USize.toNat_ofNat_of_lt' (by omega)]; exact bound)
    else zero),bounded⟩

/-- Packed eight-lane fold closures preserve the complete byte buffer. -/
theorem ScalarBuffer.foldTrackedEight_eq (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) :
    values.foldTrackedEight r runs = values.foldTracked r runs := by
  unfold ScalarBuffer.foldTrackedEight ScalarBuffer.foldTracked
  dsimp only
  congr 1
  apply fillEight_eq
  intro block lane bound
  rw [Scalar8.get_ofFn,dite_eq_left bound]

/-- Native restrictions write one loaded eight-lane closure per packed block. -/
@[csimp] theorem ScalarBuffer.foldTracked_code : @ScalarBuffer.foldTracked = @ScalarBuffer.foldTrackedEight := by
  funext values r runs
  exact (ScalarBuffer.foldTrackedEight_eq values r runs).symm

/-- Coarsen tracked identity intervals and retain them for the restricted packed table. -/
def foldIdentityRuns (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) :
    List (IdentityRun (identityRow (values.foldChildren r))) :=
  runs.map fun run =>
    let pair := run.coarsen
    ⟨pair.first,min pair.stop (values.length/8),fun row low high => by
      have inside : row < pair.stop := lt_of_lt_of_le high (Nat.min_le_left _ _)
      have bound : row < values.length/8 := lt_of_lt_of_le high (Nat.min_le_right _ _)
      exact identityRow_fold values r row bound (pair.valid row low inside).1 (pair.valid row low inside).2⟩

/-- Product-tree round state with certified identity runs for each of its three child tables. -/
structure TrackedGkrState where
  /-- Complete protocol state. -/
  state : GkrRoundState
  /-- Eager identity intervals for the push tree. -/
  runs0 : List (IdentityRun (identityRow state.children[0]))
  /-- Eager identity intervals for the pull tree. -/
  runs1 : List (IdentityRun (identityRow state.children[1]))
  /-- Eager identity intervals for the count tree. -/
  runs2 : List (IdentityRun (identityRow state.children[2]))

/-- Read a retained tree's eager identity metadata without rebuilding earlier scans. -/
@[inline] def TrackedGkrState.runs (tracked : TrackedGkrState) (s : Fin 3) :
    List (IdentityRun (identityRow tracked.state.children[s])) :=
  match s with
  | ⟨0,_⟩ => tracked.runs0
  | ⟨1,_⟩ => tracked.runs1
  | ⟨2,_⟩ => tracked.runs2

/-- Carry restricted identity runs to the exact packed buffer produced without identity reads. -/
def trackedFoldRuns (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared)
    (runs : List (IdentityRun (identityRow values))) :
    List (IdentityRun (identityRow (values.foldTracked r runs))) :=
  (foldIdentityRuns values r runs).map fun run => run.map (fun row h => by
    simpa only [ScalarBuffer.foldTracked_eq] using h)

/-- Send one quartic message and restrict the three tables while retaining identity intervals. -/
def gkrRoundTracked (recycled : Array Scalar) (lambda : Scalar) (tracked : TrackedGkrState) (round : Nat) :
    Except String TrackedGkrState := do
  let state := tracked.state
  let equality ← ScalarBuffer.ofArray (equalityTable (recycled.extract (round+1) recycled.size))
  let messages := Vector.ofFn fun s => roundTailTracked state.children[s] equality (tracked.runs s)
  let coeffs := Array.ofFn fun c : Fin 4 =>
    add (messages[0])[c] (mul lambda (add (messages[1])[c] (mul lambda (messages[2])[c])))
  let (r,sampled) := (state.writer.writeAll coeffs).sample
  let shared := CompStark.Sumcheck.prepare r
  let children := Vector.ofFn fun s => state.children[s].foldTracked shared (tracked.runs s)
  return ⟨⟨children,state.point.push r,sampled⟩,
    by simpa only [children,Vector.getElem_ofFn,Fin.getElem_fin,TrackedGkrState.runs] using trackedFoldRuns state.children[0] shared tracked.runs0,
    by simpa only [children,Vector.getElem_ofFn,Fin.getElem_fin,TrackedGkrState.runs] using trackedFoldRuns state.children[1] shared tracked.runs1,
    by simpa only [children,Vector.getElem_ofFn,Fin.getElem_fin,TrackedGkrState.runs] using trackedFoldRuns state.children[2] shared tracked.runs2⟩

/-- Identity-run tracking retains the exact complete GKR round state and transcript. -/
theorem gkrRoundTracked_eq (recycled : Array Scalar) (lambda : Scalar) (tracked : TrackedGkrState) (round : Nat) :
    (gkrRoundTracked recycled lambda tracked round).map TrackedGkrState.state =
      gkrRound recycled lambda tracked.state round := by
  have messages (equality : ScalarBuffer) :
      (Vector.ofFn fun s => roundTailTracked tracked.state.children[s] equality (tracked.runs s)) =
        tracked.state.children.map (fun tree => roundTailPacked tree equality) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn,Vector.getElem_map,roundTailTracked_eq,Fin.getElem_fin]
  have children (shared : CompStark.Sumcheck.Prepared) :
      (Vector.ofFn fun s => tracked.state.children[s].foldTracked shared (tracked.runs s)) =
        tracked.state.children.map (fun tree => tree.foldChildren shared) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn,Vector.getElem_map,ScalarBuffer.foldTracked_eq,Fin.getElem_fin]
  unfold gkrRoundTracked gkrRound
  dsimp only
  cases ScalarBuffer.ofArray (equalityTable (recycled.extract (round+1) recycled.size)) with
  | error error => rfl
  | ok equality =>
    change Except.ok (GkrRoundState.mk _ _ _) = Except.ok (GkrRoundState.mk _ _ _)
    rw [messages,children]

/-- Traverse all parent-coordinate rounds with one initial identity scan and retained intervals. -/
def gkrTrackedLoop (recycled : Array Scalar) (lambda : Scalar) :
    List Nat → TrackedGkrState → Except String TrackedGkrState
  | [],tracked => .ok tracked
  | round::rest,tracked => do
    let next ← gkrRoundTracked recycled lambda tracked round
    gkrTrackedLoop recycled lambda rest next

/-- Erasing tracked runs recovers the exact ordered scalar-round state machine. -/
theorem gkrTrackedLoop_eq (recycled : Array Scalar) (lambda : Scalar) (indices : List Nat)
    (tracked : TrackedGkrState) :
    (gkrTrackedLoop recycled lambda indices tracked).map TrackedGkrState.state =
      indices.foldlM (gkrRound recycled lambda) tracked.state := by
  induction indices generalizing tracked with
  | nil => rfl
  | cons round rest ih =>
    have same := gkrRoundTracked_eq recycled lambda tracked round
    cases result : gkrRoundTracked recycled lambda tracked round with
    | error error =>
      simp only [result,Except.map] at same
      rw [gkrTrackedLoop,result]
      change Except.error error = _
      rw [List.foldlM_cons,← same]
      rfl
    | ok next =>
      simp only [result,Except.map] at same
      rw [gkrTrackedLoop,result]
      change (gkrTrackedLoop recycled lambda rest next).map TrackedGkrState.state = _
      rw [List.foldlM_cons,← same]
      exact ih next

/-- Scan identity rows once before the first round and retain their coarsened runs. -/
def gkrRoundsTracked (recycled : Array Scalar) (lambda : Scalar) (count : Nat) (state : GkrRoundState) :
    Except String GkrRoundState :=
  (gkrTrackedLoop recycled lambda (List.range count)
    ⟨state,layerIdentityRuns state.children[0],layerIdentityRuns state.children[1],layerIdentityRuns state.children[2]⟩).map TrackedGkrState.state

/-- Identity tracking preserves the complete GKR descent of each radix-four layer. -/
@[csimp] theorem gkrRounds_code : @gkrRounds = @gkrRoundsTracked := by
  funext recycled lambda count state
  exact (gkrTrackedLoop_eq recycled lambda (List.range count) ⟨state,layerIdentityRuns state.children[0],layerIdentityRuns state.children[1],layerIdentityRuns state.children[2]⟩).symm

end LeanVmSecurity.Prover.Bus

/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PackedWords
public import LeanVmSecurity.Prover.Keccak.PackedProofs
public import LeanVmSecurity.Prover.Keccak.PackedTableValues
public import LeanVmSecurity.Prover.Keccak.PackedAccumulation
public import LeanVmSecurity.Prover.Keccak.EndpointRuns
import all CompPoly.Fields.Binary.BF64.WordExt3Dot

/-! Shared retained rows, exact packed-buffer projections and fused pair messages. -/
@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Complete extension reads determine every byte of a packed extension table. -/
theorem PackedE.ext_get (a b : PackedE) (size : a.size = b.size)
    (same : ∀ i, i < a.size → a.get i = b.get i) : a = b := by
  rcases a with ⟨n,⟨a,ha⟩⟩
  rcases b with ⟨m,⟨b,hb⟩⟩
  change n = m at size
  subst m
  suffices a = b by subst b; rfl
  apply packed_ext a b (by omega)
  intro i
  have hin : i.val/3 < n := by have := i.isLt; omega
  have hs := same (i.val/3) hin
  simp only [PackedE.get,hin,dite_eq_left,WordExt3.read,Packed.read] at hs
  have hrem : i.val%3 = 0 ∨ i.val%3 = 1 ∨ i.val%3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have offset : i.val = 3*(i.val/3) := by omega
    have h := congrArg WordExt3.c0 hs
    convert h using 1 <;> congr 1 <;> apply Fin.ext <;> exact offset
  · have offset : i.val = 3*(i.val/3)+1 := by omega
    have h := congrArg WordExt3.c1 hs
    convert h using 1 <;> congr 1 <;> apply Fin.ext <;> exact offset
  · have offset : i.val = 3*(i.val/3)+2 := by omega
    have h := congrArg WordExt3.c2 hs
    convert h using 1 <;> congr 1 <;> apply Fin.ext <;> exact offset
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- A generated row retained together with the key that determines every byte. -/
structure RowCache {Key Value : Type} (generate : Key → Value) where
  /-- Exact source key. -/
  key : Key
  /-- Generated value shared by equal consecutive keys. -/
  row : Value
  /-- Agreement with generation from the retained key. -/
  valid : row = generate key
/-- Reuse the preceding row buffer for equal source blocks. -/
def reuseRow {Key Value : Type} [BEq Key] [LawfulBEq Key] (generate : Key → Value)
    (previous : Option (RowCache generate)) (key : Key) : RowCache generate :=
  match previous with
  | none => ⟨key,generate key,rfl⟩
  | some cached => if same : key == cached.key then
      ⟨key,cached.row,by rw [cached.valid,eq_of_beq same]⟩
    else ⟨key,generate key,rfl⟩
/-- Every reused row retains the requested block key. -/
theorem reuseRow_key {Key Value : Type} [BEq Key] [LawfulBEq Key] (generate : Key → Value)
    (previous : Option (RowCache generate)) (key : Key) : (reuseRow generate previous key).key = key := by
  cases previous with
  | none => rfl
  | some cached => simp only [reuseRow]; split <;> rfl
/-- Generate an ordered row sequence while sharing each repeated source block's buffer. -/
def shareRowsLoop {Key Value : Type} [BEq Key] [LawfulBEq Key] (key : Nat → Key) (generate : Key → Value) :
    List Nat → Option (RowCache generate) → Array Value → Array Value
  | [],_,out => out
  | i::indices,previous,out =>
    let cached := reuseRow generate previous (key i)
    shareRowsLoop key generate indices (some cached) (out.push cached.row)
/-- Sharing row buffers preserves the entire ordered array of generated rows. -/
theorem shareRowsLoop_eq {Key Value : Type} [BEq Key] [LawfulBEq Key] (key : Nat → Key) (generate : Key → Value)
    (indices : List Nat) (previous : Option (RowCache generate)) (out : Array Value) :
    shareRowsLoop key generate indices previous out = out ++ (indices.map fun i => generate (key i)).toArray := by
  induction indices generalizing previous out with
  | nil => simp only [shareRowsLoop,List.map_nil,Array.append_empty]
  | cons i indices ih =>
    rw [shareRowsLoop,ih,(reuseRow generate previous (key i)).valid,reuseRow_key]
    simp only [List.map_cons,List.push_append_toArray]
/-- Repeated block keys occupy one physical row buffer throughout an ordered generation pass. -/
def shareRows {Key Value : Type} [BEq Key] [LawfulBEq Key] (key : Nat → Key) (generate : Key → Value)
    (count : Nat) : Array Value := shareRowsLoop key generate (List.range count) none #[]
/-- Complete row sharing equals direct generation at every logical row. -/
theorem shareRows_eq {Key Value : Type} [BEq Key] [LawfulBEq Key] (key : Nat → Key) (generate : Key → Value)
    (count : Nat) : shareRows key generate count = Array.ofFn (fun i : Fin count => generate (key i.val)) := by
  rw [shareRows,shareRowsLoop_eq,Array.empty_append]
  apply Array.ext
  · simp only [List.size_toArray,List.length_map,List.length_range,Array.size_ofFn]
  · intro i hi hj
    simp only [List.getElem_toArray,List.getElem_map,List.getElem_range,Array.getElem_ofFn]
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Packed-row equality compares the complete length and every stored byte. -/
instance : BEq PackedE where
  beq a b := a.size == b.size && a.data.val.bytes == b.data.val.bytes
/-- Packed-row equality has precisely structural equality as its successful result. -/
instance : LawfulBEq PackedE where
  eq_of_beq := by
    intro a b h
    rcases a with ⟨na,⟨⟨wa,ba,hba⟩,hwa⟩⟩
    rcases b with ⟨nb,⟨⟨wb,bb,hbb⟩,hwb⟩⟩
    change (na == nb && ba == bb) = true at h
    have hn : na = nb := eq_of_beq (Bool.and_eq_true_iff.mp h).1
    have hb : ba = bb := ByteArray.ext (eq_of_beq (show (ba.data == bb.data) = true from (Bool.and_eq_true_iff.mp h).2))
    have hw : wa = wb := by change wa = 3*na at hwa; change wb = 3*nb at hwb; omega
    subst nb; subst bb; subst wb
    rfl
  rfl := by
    intro a
    change (a.size == a.size && a.data.val.bytes.data == a.data.val.bytes.data) = true
    simp only [BEq.rfl,Bool.and_self]
/-- Expand shared physical row buffers only at a protocol boundary. -/
def expandRows (rows : Array PackedE) : PackedE :=
  PackedE.ofArray (Array.ofFn fun i : Fin (rows.size*1600) => (rows[i.val/1600]!).get (i.val%1600))
/-- Expansion has the complete logical row-major length. -/
theorem expandRows_size (rows : Array PackedE) : (expandRows rows).size = rows.size*1600 := by
  simp only [expandRows,PackedE.ofArray,Array.size_ofFn]
/-- Expansion reads each logical position directly from its shared row buffer. -/
theorem expandRows_get (rows : Array PackedE) (i : Nat) (hi : i < rows.size*1600) :
    (expandRows rows).get i = (rows[i/1600]!).get (i%1600) := by
  rw [expandRows,PackedE.get_ofArray _ _ (by simpa only [Array.size_ofFn] using hi),Array.getElem_ofFn]
/-- Fold a physical pair once, using the prepared scalar throughout its 1,600 positions. -/
def foldSharedRow (map : CompStark.Sumcheck.Prepared) (pair : PackedE × PackedE) : PackedE :=
  PackedE.ofArray (Array.ofFn fun j : Fin 1600 =>
    let low := pair.1.get j.val
    WordExt3.add low (map.mul (WordExt3.add low (pair.2.get j.val))))
/-- Consecutive equal input pairs reuse the exact same physical folded-row buffer. -/
def foldSharedRows (rows : Array PackedE) (r : WordExt3) : Array PackedE :=
  shareRows (fun i => (rows[2*i]!,rows[2*i+1]!)) (foldSharedRow (CompStark.Sumcheck.prepare r)) (rows.size/2)
/-- A shared folded row has exactly the affine interpolation at each position. -/
theorem foldSharedRow_get (map : CompStark.Sumcheck.Prepared) (pair : PackedE × PackedE)
    (j : Nat) (hj : j < 1600) :
    (foldSharedRow map pair).get j =
      WordExt3.add (pair.1.get j) (map.mul (WordExt3.add (pair.1.get j) (pair.2.get j))) := by
  rw [foldSharedRow,PackedE.get_ofArray _ _ (by simpa only [Array.size_ofFn] using hj),Array.getElem_ofFn]
/-- Shared folding reads the physical pair authored for each logical output row. -/
theorem foldSharedRows_get (rows : Array PackedE) (r : WordExt3) (i : Nat) (hi : i < rows.size/2) :
    (foldSharedRows rows r)[i]! =
      foldSharedRow (CompStark.Sumcheck.prepare r) (rows[2*i]!,rows[2*i+1]!) := by
  rw [foldSharedRows,shareRows_eq,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hi),Array.getElem_ofFn]
/-- Logical shared-row folds preserve the complete packed restriction buffer. -/
theorem foldSharedRows_eq (rows : Array PackedE) (r : WordExt3) :
    expandRows (foldSharedRows rows r) = foldPacked (expandRows rows) 1600 r := by
  have shape : (foldSharedRows rows r).size = rows.size/2 := by
    simp only [foldSharedRows,shareRows_eq,Array.size_ofFn]
  apply PackedE.ext_get
  · rw [expandRows_size,foldPacked_size,expandRows_size,shape]
    omega
  · intro i hi
    rw [expandRows_size,shape] at hi
    have ho : i < (expandRows rows).size/(2*1600)*1600 := by rw [expandRows_size]; omega
    rw [foldPacked_get _ _ _ _ ho,expandRows_get _ _ (by rw [shape]; exact hi)]
    rw [foldSharedRows_get _ _ _ (by omega),foldSharedRow_get _ _ _ (by omega),
      CompStark.Sumcheck.prepared_mul_eq]
    rw [expandRows_get _ _ (by omega),expandRows_get _ _ (by omega)]
    have low : (2*(i/1600)*1600+i%1600)/1600 = 2*(i/1600) := by omega
    have high : (2*(i/1600)*1600+i%1600+1600)/1600 = 2*(i/1600)+1 := by omega
    have lowj : (2*(i/1600)*1600+i%1600)%1600 = i%1600 := by omega
    have highj : (2*(i/1600)*1600+i%1600+1600)%1600 = i%1600 := by omega
    rw [low,high,lowj,highj]
    rfl
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
open scoped BigOperators
/-- Four bitsliced words per position determine one retained sixteen-pack block. -/
def blockWords (w : SlicedWitness) (d m b : Nat) : Array UInt64 :=
  Array.ofFn fun i : Fin 6400 => (w.layers[12*(m+1)-d]!)[i.val/4*(2^w.nLog/64)+4*b+i.val%4]!
/-- One extension coordinate reconstructed from the source block's sixteen binary packs. -/
def blockValue (maps : Array (Array W × Array W)) (bits : Array UInt64) (j : Nat) : W := Id.run do
  let mut value := lane 0
  for q in [:16] do
    let word := bits[j*4+q/4]! >>> (16*(q%4)).toUInt64
    let (low,high) := maps[q]!
    value := WordExt3.add value (WordExt3.add low[(word &&& 255).toNat]!
      high[((word >>> 8) &&& 255).toNat]!)
  return value
/-- Block reconstruction is the exact sum of its sixteen byte-map pairs. -/
theorem blockValue_sum (maps : Array (Array W × Array W)) (bits : Array UInt64) (j : Nat) :
    blockValue maps bits j = ∑ q : Fin 16,
      let word := bits[j*4+q.val/4]! >>> (16*(q.val%4)).toUInt64
      let pair := maps[q.val]!
      pair.1[(word &&& 255).toNat]!+pair.2[((word >>> 8) &&& 255).toNat]! := by
  let term (q : Nat) :=
    let word := bits[j*4+q/4]! >>> (16*(q%4)).toUInt64
    let pair := maps[q]!
    pair.1[(word &&& 255).toNat]!+pair.2[((word >>> 8) &&& 255).toNat]!
  have hf := foldl_value_sum id (fun value q => value+term q) term (fun _ _ => rfl)
    (List.range 16) (0 : W)
  simp only [id_eq,list_range_sum,zero_add] at hf
  simp only [blockValue,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure,Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  generalize hxs : List.range 16 = xs at hf ⊢
  change xs.foldl (fun value q => value+term q) 0 = _
  rw [hf]
  exact (Fin.sum_univ_eq_sum_range term 16).symm
/-- Captured block words preserve the source's exact bitsliced coordinates. -/
theorem blockWords_get (w : SlicedWitness) (d m b i : Nat) (hi : i < 6400) :
    (blockWords w d m b)[i]! = (w.layers[12*(m+1)-d]!)[i/4*(2^w.nLog/64)+4*b+i%4]! := by
  rw [getElem!_pos _ _ (by simpa only [blockWords,Array.size_ofFn] using hi)]
  exact Array.getElem_ofFn ..
/-- Reconstructing a captured raw block preserves every retained native table cell. -/
theorem blockValue_eq (w : SlicedWitness) (d : Nat) (mu point : Array W) (m b j : Nat) (hj : j < 1600) :
    blockValue (foldedPackMaps mu point) (blockWords w d m b) j = packedTableValue w d mu point m b j := by
  rw [blockValue_sum,packedTableValue_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hq := q.isLt
  have hi : j*4+q.val/4 < 6400 := by omega
  have hd : (j*4+q.val/4)/4 = j := by omega
  have hm : (j*4+q.val/4)%4 = q.val/4 := by omega
  rw [blockWords_get w d m b _ hi,hd,hm]
/-- A physical retained row generated once for each consecutive distinct raw block. -/
def renderBlock (maps : Array (Array W × Array W)) (bits : Array UInt64) : PackedE :=
  PackedE.ofArray (Array.ofFn fun j : Fin 1600 => blockValue maps bits j.val)
/-- Build retained extension rows directly while sharing repeated padding blocks. -/
def packedSharedRows (w : SlicedWitness) (d : Nat) (mu point : Array W) : Array PackedE :=
  let rows := 2^(w.nLog-4)/16
  shareRows (fun i => blockWords w d (i/rows) (i%rows)) (renderBlock (foldedPackMaps mu point)) (2*rows)
/-- Direct shared-row generation has precisely the complete native retained table bytes. -/
theorem packedSharedRows_eq (w : SlicedWitness) (d : Nat) (mu point : Array W) :
    expandRows (packedSharedRows w d mu point) = packedTable w d mu point := by
  let rows := 2^(w.nLog-4)/16
  have shape : (packedSharedRows w d mu point).size = 2*rows := by
    simp only [packedSharedRows,shareRows_eq,Array.size_ofFn]
    rfl
  apply PackedE.ext_get
  · rw [expandRows_size,shape,packedTable_size]
  · intro i hi
    rw [expandRows_size,shape] at hi
    have hrows : 0 < rows := by omega
    have segment : i/1600/rows < 2 := (Nat.div_lt_iff_lt_mul hrows).mpr (by omega)
    have block : i/1600%rows < rows := Nat.mod_lt _ hrows
    have pos : i%1600 < 1600 := Nat.mod_lt _ (by decide)
    rw [expandRows_get _ _ (by rw [shape]; exact hi)]
    have rowIndex : i/1600 < 2*rows := by omega
    have readrow : (packedSharedRows w d mu point)[i/1600]! =
        renderBlock (foldedPackMaps mu point) (blockWords w d (i/1600/rows) (i/1600%rows)) := by
      rw [packedSharedRows,shareRows_eq,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using rowIndex),Array.getElem_ofFn]
    rw [readrow,renderBlock,PackedE.get_ofArray _ _ (by simpa only [Array.size_ofFn] using pos),Array.getElem_ofFn,blockValue_eq _ _ _ _ _ _ _ pos]
    have offset : (i/1600/rows*rows+i/1600%rows)*1600+i%1600 = i := by
      rw [Nat.div_add_mod',Nat.div_add_mod']
    have hg := packedTable_get w d mu point ⟨i/1600/rows,segment⟩ (i/1600%rows) block ⟨i%1600,pos⟩
    change (packedTable w d mu point).get ((i/1600/rows*rows+i/1600%rows)*1600+i%1600) = _ at hg
    rw [offset] at hg
    exact hg.symm
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Equal retained row pairs give identical endpoint accumulators at arbitrary row indices. -/
theorem packRowEndpoints_reindex (left right : PackedE) (weights constants : Array W) (lr rr j : Nat)
    (z0 z1 z2 i0 i1 i2 : UInt64)
    (same : ∀ position, position < 3200 → left.get (3200*lr+position) = right.get (3200*rr+position)) :
    packRowEndpoints left weights constants lr j z0 z1 z2 i0 i1 i2 =
      packRowEndpoints right weights constants rr j z0 z1 z2 i0 i1 i2 := by
  conv_lhs => rw [packRowEndpoints]
  conv_rhs => rw [packRowEndpoints]
  split
  · rename_i bound
    have shifted (k : Nat) : shift j k < 1600 := (LeanVmSecurity.Keccak.Gkr.along ⟨j,bound⟩ k).isLt
    have low1 := same (shift j 1) (by have := shifted 1; omega)
    have high1 := same (1600+shift j 1) (by have := shifted 1; omega)
    have low2 := same (shift j 2) (by have := shifted 2; omega)
    have high2 := same (1600+shift j 2) (by have := shifted 2; omega)
    simp only [← Nat.add_assoc] at high1 high2
    rw [low1,high1,low2,high2]
    exact packRowEndpoints_reindex left right weights constants lr rr (j+1) _ _ _ _ _ _ same
  · rfl
termination_by 1600-j
/-- A local two-row scratch table has exactly its two referenced physical row values. -/
theorem expandRows_pair (rows : Array PackedE) (row position : Nat)
    (bound : 2*row+2 ≤ rows.size) (hp : position < 3200) :
    (expandRows rows).get (3200*row+position) =
      (expandRows #[rows[2*row]!,rows[2*row+1]!]).get position := by
  rw [expandRows_get _ _ (by omega),expandRows_get _ _ (by simpa using hp)]
  have low : (3200*row+position)/1600 = 2*row+position/1600 := by omega
  have pos : (3200*row+position)%1600 = position%1600 := by omega
  rw [low,pos]
  have choices : position/1600 = 0 ∨ position/1600 = 1 := by omega
  rcases choices with h | h <;> simp only [h,Nat.add_zero] <;> rfl
/-- A folded pair and its next-message endpoints produced while both rows are local. -/
structure SharedFoldPair where
  /-- First folded row. -/
  low : PackedE
  /-- Second folded row. -/
  high : PackedE
  /-- Exact selected and leading coefficients. -/
  endpoints : W × W
  deriving Inhabited
/-- Restrict four source rows and consume the two outputs before publishing their shared buffers. -/
def sharedFoldPair (map : CompStark.Sumcheck.Prepared) (weights constants : Array W)
    (source : (PackedE × PackedE) × (PackedE × PackedE)) : SharedFoldPair :=
  let low := foldSharedRow map source.1
  let high := foldSharedRow map source.2
  let scratch := expandRows #[low,high]
  ⟨low,high,packRowEndpointsNative scratch weights constants 0 (by rw [expandRows_size]; simp) 0 0 0 0 0 0 0⟩
/-- Equal repeated padding quartets share both output buffers and their complete endpoint pair. -/
def sharedFoldPairs (rows : Array PackedE) (r : W) (weights constants : Array W) : Array SharedFoldPair :=
  shareRows (fun i => ((rows[4*i]!,rows[4*i+1]!),(rows[4*i+2]!,rows[4*i+3]!)))
    (sharedFoldPair (CompStark.Sumcheck.prepare r) weights constants) (rows.size/4)
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Shared quartet generation retains the exact outputs authored for every logical pair. -/
theorem sharedFoldPairs_get (rows : Array PackedE) (r : W) (weights constants : Array W)
    (i : Nat) (hi : i < rows.size/4) :
    (sharedFoldPairs rows r weights constants)[i]! =
      sharedFoldPair (CompStark.Sumcheck.prepare r) weights constants
        ((rows[4*i]!,rows[4*i+1]!),(rows[4*i+2]!,rows[4*i+3]!)) := by
  rw [sharedFoldPairs,shareRows_eq,getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hi),Array.getElem_ofFn]
/-- Publish the two references per completed pair and a final unpaired row when present. -/
def publishSharedRows (rows : Array PackedE) (r : W) (pairs : Array SharedFoldPair) : Array PackedE :=
  Array.ofFn fun i : Fin (rows.size/2) =>
    if i.val < rows.size/4*2 then
      let pair := pairs[i.val/2]!
      if i.val%2 = 0 then pair.low else pair.high
    else foldSharedRow (CompStark.Sumcheck.prepare r) (rows[2*i.val]!,rows[2*i.val+1]!)
/-- Publish shared output-row references from the fused quartet pass. -/
def sharedFoldRows (rows : Array PackedE) (r : W) (weights constants : Array W) : Array PackedE :=
  publishSharedRows rows r (sharedFoldPairs rows r weights constants)
/-- Immediate pair-message consumption preserves the complete logical output-row array. -/
theorem sharedFoldRows_eq (rows : Array PackedE) (r : W) (weights constants : Array W) :
    sharedFoldRows rows r weights constants = foldSharedRows rows r := by
  rw [foldSharedRows,shareRows_eq]
  apply Array.ext
  · simp only [sharedFoldRows,publishSharedRows,Array.size_ofFn]
  · intro i hi hj
    simp only [sharedFoldRows,publishSharedRows,Array.getElem_ofFn]
    split
    · rename_i paired
      rw [sharedFoldPairs_get _ _ _ _ _ (by omega)]
      by_cases even : i%2 = 0
      · rw [ite_eq_left even]
        have offset : 4*(i/2) = 2*i := by omega
        simp only [sharedFoldPair,offset]
      · rw [ite_eq_right even]
        have offset0 : 4*(i/2)+2 = 2*i := by omega
        have offset1 : 4*(i/2)+3 = 2*i+1 := by omega
        simp only [sharedFoldPair,offset0,offset1]
    · rfl
/-- Shared publication preserves every byte of the complete native restriction buffer. -/
theorem sharedFoldRows_table (rows : Array PackedE) (r : W) (weights constants : Array W) :
    expandRows (sharedFoldRows rows r weights constants) = foldPacked (expandRows rows) 1600 r := by
  rw [sharedFoldRows_eq,foldSharedRows_eq]
/-- A complete shared output pair retains its two authored row references. -/
theorem sharedFoldRows_pair (rows : Array PackedE) (r : W) (weights constants : Array W)
    (i : Nat) (hi : i < rows.size/4) :
    (sharedFoldRows rows r weights constants)[2*i]! = (sharedFoldPairs rows r weights constants)[i]!.low ∧
    (sharedFoldRows rows r weights constants)[2*i+1]! = (sharedFoldPairs rows r weights constants)[i]!.high := by
  have low : 2*i < rows.size/2 := by omega
  have high : 2*i+1 < rows.size/2 := by omega
  constructor
  · rw [getElem!_pos _ _ (by simpa only [sharedFoldRows,publishSharedRows,Array.size_ofFn] using low)]
    simp only [sharedFoldRows,publishSharedRows,Array.getElem_ofFn]
    simp only [show 2*i < rows.size/4*2 by omega,ite_true,show 2*i/2 = i by omega,
      show 2*i%2 = 0 by omega]
  · rw [getElem!_pos _ _ (by simpa only [sharedFoldRows,publishSharedRows,Array.size_ofFn] using high)]
    simp only [sharedFoldRows,publishSharedRows,Array.getElem_ofFn]
    simp only [show 2*i+1 < rows.size/4*2 by omega,ite_true,show (2*i+1)/2 = i by omega,
      show ¬(2*i+1)%2 = 0 by omega,ite_false]
/-- Retained pair endpoints equal the native endpoint row of the complete output table. -/
theorem sharedFoldPairs_endpoints (rows : Array PackedE) (r : W) (weights constants : Array W)
    (i : Nat) (hi : i < rows.size/4) :
    (sharedFoldPairs rows r weights constants)[i]!.endpoints =
      packRowEndpoints (expandRows (sharedFoldRows rows r weights constants)) weights constants i 0 0 0 0 0 0 0 := by
  have pair := sharedFoldRows_pair rows r weights constants i hi
  let built := (sharedFoldPairs rows r weights constants)[i]!
  have localEq : built.endpoints = packRowEndpoints (expandRows #[built.low,built.high]) weights constants 0 0 0 0 0 0 0 0 := by
    dsimp only [built]
    rw [sharedFoldPairs_get _ _ _ _ _ hi]
    change packRowEndpointsNative _ _ _ _ _ _ _ _ _ _ _ _ = _
    rw [packRowEndpointsNative_eq]
    rfl
  rw [localEq]
  apply packRowEndpoints_reindex
  intro position hp
  simp only [Nat.mul_zero,Nat.zero_add]
  rw [expandRows_pair _ i position (by simp only [sharedFoldRows,publishSharedRows,Array.size_ofFn]; omega) hp]
  rw [pair.1,pair.2]
end LeanVmSecurity.Prover.Keccak
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Native pack endpoints are an ordered sum of the exact row-pair endpoints. -/
theorem packEndpoints_ordered (table : PackedE) (weights constants eq : Array W) :
    packEndpoints table weights constants eq =
      (List.range (table.size/3200)).foldl (fun sums row =>
        let endpoints := packRowEndpoints table weights constants row 0 0 0 0 0 0 0
        (WordExt3.add sums.1 (WordExt3.mul eq[row]! endpoints.1),
          WordExt3.add sums.2 (WordExt3.mul eq[row]! endpoints.2))) (lane 0,lane 0) := by
  simp only [packEndpoints,packRowEndpointsNative_eq,forIn'_eq_forIn,
    Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure,
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range',USize.toNat_zero]
/-- Sum cached pair endpoints with the claim's logical equality weights. -/
def sumSharedPairs (pairs : Array SharedFoldPair) (eq : Array W) : W × W :=
  weightedEndpointRuns pairs.size (fun row => pairs[row]!.endpoints) eq
/-- The fused shared quartet pass retains the complete following endpoint sum. -/
theorem sumSharedPairs_eq (rows : Array PackedE) (r : W) (weights constants eq : Array W) :
    sumSharedPairs (sharedFoldPairs rows r weights constants) eq =
      packEndpoints (expandRows (sharedFoldRows rows r weights constants)) weights constants eq := by
  rw [sumSharedPairs,weightedEndpointRuns_eq,packEndpoints_ordered]
  dsimp only [addWeightedEndpoints]
  have pairsSize : (sharedFoldPairs rows r weights constants).size = rows.size/4 := by
    simp only [sharedFoldPairs,shareRows_eq,Array.size_ofFn]
  have outputSize : (expandRows (sharedFoldRows rows r weights constants)).size/3200 = rows.size/4 := by
    simp only [expandRows_size,sharedFoldRows,publishSharedRows,Array.size_ofFn]
    omega
  rw [pairsSize,outputSize]
  apply foldl_congr_mem
  intro sums row hrow
  rw [sharedFoldPairs_endpoints _ _ _ _ _ (List.mem_range.mp hrow)]
/-- Restrict shared rows and cache their next message in the same local pair pass. -/
def foldSharedEndpoints (rows : Array PackedE) (r : W) (weights constants eq : Array W) :
    Array PackedE × (W × W) :=
  let pairs := sharedFoldPairs rows r weights constants
  (publishSharedRows rows r pairs,sumSharedPairs pairs eq)
/-- Shared fused restrictions preserve the entire native buffer. -/
theorem foldSharedEndpoints_table (rows : Array PackedE) (r : W) (weights constants eq : Array W) :
    expandRows (foldSharedEndpoints rows r weights constants eq).1 = foldPacked (expandRows rows) 1600 r :=
  sharedFoldRows_table rows r weights constants
/-- Shared fused restrictions retain the exact complete following endpoint message. -/
theorem foldSharedEndpoints_message (rows : Array PackedE) (r : W) (weights constants eq : Array W) :
    (foldSharedEndpoints rows r weights constants eq).2 =
      packEndpoints (expandRows (foldSharedEndpoints rows r weights constants eq).1) weights constants eq :=
  sumSharedPairs_eq rows r weights constants eq
/-- Compute endpoints with one local scratch buffer for one retained physical pair. -/
def sharedPairEndpoints (weights constants : Array W) (pair : PackedE × PackedE) : W × W :=
  packRowEndpointsNative (expandRows #[pair.1,pair.2]) weights constants 0
    (by rw [expandRows_size]; simp) 0 0 0 0 0 0 0
/-- Repeated logical padding pairs share the same computed endpoints. -/
def sharedEndpoints (rows : Array PackedE) (weights constants eq : Array W) : W × W :=
  let cached := shareRows (fun i => (rows[2*i]!,rows[2*i+1]!)) (sharedPairEndpoints weights constants) (rows.size/2)
  weightedEndpointRuns cached.size (fun row => cached[row]!) eq
/-- Shared initial endpoint generation preserves the complete native endpoint sum. -/
theorem sharedEndpoints_eq (rows : Array PackedE) (weights constants eq : Array W) :
    sharedEndpoints rows weights constants eq = packEndpoints (expandRows rows) weights constants eq := by
  rw [sharedEndpoints,weightedEndpointRuns_eq,packEndpoints_ordered,shareRows_eq,Array.size_ofFn,expandRows_size]
  dsimp only [addWeightedEndpoints]
  have size : rows.size*1600/3200 = rows.size/2 := by omega
  rw [size]
  apply foldl_congr_mem
  intro sums row hrow
  have hr : row < rows.size/2 := List.mem_range.mp hrow
  rw [getElem!_pos (Array.ofFn fun i : Fin (rows.size/2) =>
    sharedPairEndpoints weights constants (rows[2*i.val]!,rows[2*i.val+1]!)) row
    (by simpa only [Array.size_ofFn] using hr),Array.getElem_ofFn]
  have same : sharedPairEndpoints weights constants (rows[2*row]!,rows[2*row+1]!) =
      packRowEndpoints (expandRows rows) weights constants row 0 0 0 0 0 0 0 := by
    rw [sharedPairEndpoints,packRowEndpointsNative_eq]
    simp only [USize.toNat_zero]
    apply packRowEndpoints_reindex
    intro position hp
    simp only [Nat.mul_zero,Nat.zero_add]
    rw [expandRows_pair _ row position (by omega) hp]
  rw [same]
end LeanVmSecurity.Prover.Keccak

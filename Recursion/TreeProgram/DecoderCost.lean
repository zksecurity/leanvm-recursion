/-
  Recursion.TreeProgram.DecoderCost

  The guest decoder's top within its budget, in any program holding its bodies.
-/

module

public import LeanVM.Cost.Bounds.Guest.Budget

/-!
# The guest decoder's top within its budget, in any program

leanVM bounds the decoder program's price (`Bounds.Guest.decoderPrice_le_at`) in its own program,
`compiledGuestWitnessDecoder`; its proof uses the program only through `Includes` of the compiled
top's bodies. `decTopPrice_le_at` is that proof in any program `P` holding them, and
`decTopPrice_le_budget` the price with the entry's `13` within `guestWitnessDecoderBudget` on
every valid execution of the guest (as `Bounds.Guest.decoderPriceWithinBudget`).
-/

namespace Recursion.TreeProgram

open LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Bounds.Guest LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.Fast LeanVM.Extraction.Fast
open LeanVM.Guest.Located LeanVM.Node

public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

/-- **The decoder's top in a program holding its bodies**, on an execution of the guest whose
counts are at most `M` and which is otherwise valid: with the entry's `13`, within
`guestDecoderPriceAt M` (leanVM's `decoderPrice_le_at`, its proof at `P`). -/
theorem decTopPrice_le_at (hP : Includes P Decoder.decTopC.costDeps) (M : ℕ) (hM : M ≤ 2 ^ 34) (input : PublicInput)
    (t : Execution LeanVM.Guest.guestProgram)
    (hv : ValidExecution LeanVM.Guest.guestProgram input t)
    (hcv : ValidCounts discreteLogTables (Decoder.mainVal
      (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory))) M) :
    machineCost P Decoder.decTopC.costIdx [encodeValue LeanVM.Guest.guestProgram,
        encodeValue t.logMemorySize, encodeValue (Decoder.memoryVector t.memory)] + 13 ≤
      guestDecoderPriceAt M t.logMemorySize LeanVM.Guest.guestProgram.logSize t.stepCount := by
  unfold guestDecoderPriceAt
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hlen := replayStatesOf_length hv
  have hc : CountsWithin discreteLogTables (Decoder.mainVal
      (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)))
      16 M M :=
    ⟨by norm_num, hM, hM, hcv.kids, by have := hcv.slots; omega,
      by have := hcv.slots; omega, hcv.xClaims, hcv.sClaims, hcv.rawX, hcv.rawS⟩
  set states := Decoder.replayStatesOf (powTable t.logMemorySize) (powTable LeanVM.Guest.guestProgram.logSize)
    LeanVM.Guest.guestProgram (Decoder.memoryVector t.memory) with hstates
  set e := guestDecoderEntryTableKeyExponent t.stepCount
  have hn : 2 * states.length < 2 ^ e :=
    lt_of_le_of_lt (by omega) (tableExponent_spec t.stepCount)
  have hrd := readerClosure_runs P (by includes) (Decoder.memoryVector t.memory)
  have hR := readerClosure_cost P (by includes) hκ (Decoder.memoryVector t.memory)
  have hLg : ∀ x : K, machineCost P Decoder.discreteLogWithC.costIdx
      [encodeValue discreteLogTables, encodeValue x] ≤ 122420 :=
    fun x ↦ discreteLogWith_cost P (by includes) x
  have hB : ∀ (w : E) (n : ℕ), n ≤ 34 → machineCost P
      Decoder.powBelowC.costIdx
      [encodeValue discreteLogTables, encodeValue w, encodeValue n] ≤ 706 :=
    fun w n hn ↦ powBelow_cost P (by includes)
        discreteLogTables w n hn
  have hpre : ∀ (j : ℕ) (fp : K), RunsApp P
      (.closure Decoder.decTopStatesC.lam1.costIdx [encodeValue discreteLogTables,
        encodeValue preTable, encodeValue genPows, readerV t.logMemorySize (Decoder.memoryVector t.memory)]) [encodeValue j, encodeValue fp]
      (encodeValue (preTestAt discreteLogTables preTable genPows
        (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)) j fp)) := fun j fp ↦
    RunsApp.of_spec (Decoder.decTopStatesC.lam1.costSpec P
        (by includes)
      discreteLogTables preTable genPows _ _ hrd j fp)
  have hPr : ∀ (j : ℕ) (fp : K), j < 2 ^ 64 → appCost P
      (.closure Decoder.decTopStatesC.lam1.costIdx [encodeValue discreteLogTables,
        encodeValue preTable, encodeValue genPows, readerV t.logMemorySize (Decoder.memoryVector t.memory)]) [encodeValue j, encodeValue fp] ≤
      guestDecoderPreconditionPrice := fun j fp hj ↦ by
    rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, Decoder.decTopStatesC.lam1.costEq P (by includes) _ _ _ _ _ hrd, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil]
    have := preTestAt_cost_deployed P (by includes) discreteLogTables _ _ hrd 1271 hR
      706 hB preTable preTable_shape genPows j hj fp
    unfold guestDecoderPreconditionPrice
    omega
  have he1 := keyExponent_pos t.stepCount
  have hpos := replayStatesOf_length_pos (powTable t.logMemorySize)
    (powTable LeanVM.Guest.guestProgram.logSize) LeanVM.Guest.guestProgram (Decoder.memoryVector t.memory)
  rw [← hstates] at hpos
  have hE := entryArrayT_cost P _ _ hrd 1271 hR _ _ hpre _ hPr
    (by includes) Decoder.pcTableT 2 7093 e pcTableT_getD_lt pcTableT_getD_length
    (fun k hk ↦ pcTableT_get_cost P (by includes) k hk) states hn
  obtain ⟨hok, hsz⟩ := entryArrayT_ok (Decoder.memReader (powTable t.logMemorySize)
    (Decoder.memoryVector t.memory)) (preTestAt discreteLogTables preTable genPows
    (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)))
    Decoder.pcTableT 2 pcTableT_getD_lt pcTableT_getD_length states
  have hF : ∀ (k : ℕ) (a r : List E) (v : V), k < 2 ^ 64 → a.length + r.length ≤ 16 →
      machineCost P Decoder.frameAtAC.costIdx
        [encodeValue (Decoder.entryArrayT Decoder.pcTableT
          (preTestAt discreteLogTables preTable genPows (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)))
          states (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory))), readerV t.logMemorySize (Decoder.memoryVector t.memory), encodeValue k,
          encodeValue a, encodeValue r, encodeValue v] ≤ guestDecoderFramePrice e :=
    fun k a r v hk hl ↦ (frameAtA_cost P _ _ hrd 1271 hR
        (by includes) e _
      hok (by omega) k hk a r v).trans (frameAtAPrice_le e _ hl)
  have hFp : ∀ (j : ℕ) (args rets : List E), j < 2 ^ 64 → args.length + rets.length ≤ 16 →
      machineCost P Decoder.frameFpAC.costIdx
        [encodeValue (Decoder.entryArrayT Decoder.pcTableT
          (preTestAt discreteLogTables preTable genPows (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)))
          states (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory))),
          encodeValue j, encodeValue args, encodeValue rets] ≤ guestDecoderFramePrice e :=
    fun j args rets hj hl ↦ (frameFpA_cost P (by includes) e _
      hok (by omega) j hj args rets).trans (frameFpAPrice_le e _ hl)
  have hFp4 : ∀ (args rets : List E), args.length + rets.length ≤ 64 →
      machineCost P Decoder.frameFpAC.costIdx
        [encodeValue (Decoder.entryArrayT Decoder.pcTableT
          (preTestAt discreteLogTables preTable genPows (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)))
          states (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory))),
          encodeValue 37, encodeValue args, encodeValue rets] ≤ 4 * guestDecoderFramePrice e :=
    fun args rets hl ↦ (frameFpA_cost P (by includes) e _
      hok (by omega) 37 (by norm_num) args rets).trans (frameFpAPrice_le64 e _ hl)
  have hσ : ∀ v : V, RunsApp P
      (.closure Decoder.decTopStatesC.lam0.costIdx [readerV t.logMemorySize (Decoder.memoryVector t.memory)]) [encodeValue v]
      (encodeValue (Decoder.mainVal (Decoder.memReader (powTable t.logMemorySize) (Decoder.memoryVector t.memory)) v)) := fun v ↦
    RunsApp.of_spec (Decoder.decTopStatesC.lam0.costSpec P (by includes) _ _ hrd v)
  have hS : ∀ v : V, appCost P
      (.closure Decoder.decTopStatesC.lam0.costIdx [readerV t.logMemorySize (Decoder.memoryVector t.memory)]) [encodeValue v] ≤
        1271 + 1525 := fun v ↦ by
    rw [appCost_fn, List.cons_append, List.nil_append,
      Decoder.decTopStatesC.lam0.costEq P (by includes) _ _ hrd, List.length_cons, List.length_nil]
    have := mainVal_cost P (by includes) hrd hR v; omega
  have hW := frameWit_cost P discreteLogTables (by includes) (by includes)
    (by includes) (by includes) (by includes)
    (gLog_bound P (by includes)) readerTabs readerTabs_ok hrd hR hσ hS
    _ (guestDecoderFramePrice e) hF hFp (4 * guestDecoderFramePrice e) hFp4 125634
    (fun p q ↦ cursorLength_cost P (by includes) discreteLogTables 122420 hLg
      discreteLogWith_lt p q)
    hc 8192 (by norm_num) (fun c hck ↦ valid_cursor hv c hck)
  have hT := decTop_cost P hP LeanVM.Guest.guestProgram hκ (Decoder.memoryVector t.memory) 17940 16430885 _ _
    (preTable_cost P (by includes)).le (pcTableT_cost P (by includes))
    hE hW hc
  have hk := (topConst_eq_at M (guestDecoderFramePrice e)).le
  rw [addressTablesPrice_eq] at hT
  rw [entryArrayStatePrice_eq] at hT
  rw [← hstates] at hT
  have h1 := Nat.mul_le_mul_left (runnerStepPrice t.logMemorySize LeanVM.Guest.guestProgram.logSize + 46) hlen
  have h2 := Nat.mul_le_mul_left (guestDecoderStateFilingPrice e) hlen
  rw [Nat.add_mul]
  omega

/-- **The decoder's top in a program holding its bodies, within its budget**: on every valid
execution of the guest, its price and the entry's `13` are within `guestWitnessDecoderBudget`. -/
theorem decTopPrice_le_budget (hP : Includes P Decoder.decTopC.costDeps) (input : PublicInput)
    (t : Execution LeanVM.Guest.guestProgram)
    (hv : ValidExecution LeanVM.Guest.guestProgram input t) :
    machineCost P Decoder.decTopC.costIdx [encodeValue LeanVM.Guest.guestProgram,
        encodeValue t.logMemorySize, encodeValue (Decoder.memoryVector t.memory)] + 13 ≤
      guestWitnessDecoderBudget t := by
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have h := decTopPrice_le_at P hP _ (Nat.pow_le_pow_right (by norm_num) (by omega)) input t hv
    (valid_counts hv)
  rw [LeanVM.Guest.guest_logSize] at h
  have h2 := guestDecoderPriceAt_le_budget_add (M := 2 ^ t.logMemorySize) hκ (steps_lt_of_valid hv)
  unfold guestWitnessDecoderBudget
  refine h.trans (h2.trans ?_)
  generalize Nat.log2 (t.stepCount + 1) = lg
  generalize 2 ^ t.logMemorySize = M
  nlinarith [Nat.zero_le (lg * M), Nat.zero_le M]

end

end Recursion.TreeProgram

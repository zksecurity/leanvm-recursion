/-
  Recursion.Record.Program

  The record reader as a program of leanVM's cost machine, run.
-/

module

public import Recursion.Record.Price
public import Recursion.Salted.Shift
public import Recursion.Salted.Decode
public import LeanVM.Cost.ExtractorProgram

/-!
# The record reader's program

`readerProgram`: function `0` on a prepared root and a record calls the compiled reader
(`readRecordC`); the compiled functions follow.

**`reader_runs`**: in a program that holds the reader's program shifted by `o`, function `o` on the
prepared root of a root output under the seed and a record whose forward calls are answered by
Keccak-f[1600] returns the prepared output of the tree output with the list read off the record,
its index the index of the list under the keyed hash, and the list, within `readCallPrice D` a call
of the record and `readFixedPrice D` and `3`, for a record of `N` calls, `N + 2 ≤ 2^D` and
`N < 2^126`.
-/

namespace Recursion.Record

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash Recursion.Salted Recursion.ErasureTree

public section

/-- **The reader's entry**, on a prepared root (position `0`) and a record (position `1`): the
compiled reader. -/
@[expose] def readerEntry : Term := .call readRecordC.costIdx [.position 0, .position 1]

/-- **The reader's bodies**: the entry at `0`, then the compiled functions. -/
@[expose] def readerBodies : List (ℕ × Term) := (0, readerEntry) :: readRecordC.costDeps

/-- **The record reader's program.** Function `0` is the reader on a prepared root and a record. -/
@[expose] def readerProgram : MachineProgram := MachineProgram.ofList readerBodies

theorem reader_increasing : increasingFrom 0 (readRecordC.costDeps.map (·.1)) = true := by
  decide +kernel

theorem readerBodies_nodup : (readerBodies.map (·.1)).Nodup := by
  obtain ⟨hpos, hnd⟩ := nodup_of_increasingFrom 0 _ reader_increasing
  exact List.nodup_cons.2 ⟨fun h ↦ lt_irrefl 0 (hpos 0 h), hnd⟩

theorem reader_includes : Includes readerProgram readerBodies :=
  includes_ofList _ readerBodies_nodup

theorem reader_includesParts : Includes readerProgram readRecordC.costDeps :=
  reader_includes.mono fun _ hp ↦ List.mem_cons_of_mem _ hp

theorem reader_entry : readerProgram[0]? = some readerEntry :=
  reader_includes.get (i := 0) (b := readerEntry) List.mem_cons_self

/-- **The reader, run** in its own program. -/
theorem reader_runs_own (prog : LeanIsaProgram) (seed : Digest) (o : RootOutput)
    (record : PermutationTranscript)
    (hcalls : ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1) {D : ℕ}
    (hD : record.length + 2 ≤ 2 ^ D) (h126 : record.length < 2 ^ 126) :
    ∃ c, RunsBody readerProgram 0 [encodeValue (preparedRoot seed o), encodeValue record]
        (encodeValue (preparedOutput seed ⟨o.statement, o.proof, recordList seed record, o.daRoot⟩
          (keyedIndexOf (ivInput prog) seed (recordList seed record)), recordList seed record)) c ∧
      c ≤ readCallPrice D * record.length + readFixedPrice D + 3 := by
  have hP := reader_includesParts
  have hspec := readRecordC.costSpec readerProgram (by includes) (preparedRoot seed o) record
  rw [readRecord_eq prog seed o record hcalls] at hspec
  have hc := readRecord_cost readerProgram (by includes) (preparedRoot seed o) record hD h126
  refine ⟨_, RunsBody.intro reader_entry (Runs.call (RunsList.cons (Runs.var rfl)
    (RunsList.cons (Runs.var rfl) RunsList.nil)) hspec), ?_⟩
  unfold readRecordC.costIdx at hc
  omega

end

end Recursion.Record

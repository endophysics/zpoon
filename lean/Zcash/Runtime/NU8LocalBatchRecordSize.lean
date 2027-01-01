module

public import Zcash.Runtime.NU8SelectedMixedCapacity

@[expose] public section
namespace Zcash.Runtime.NU8BatchOwner

open Zcash.Experimental.NU8 Parallel.SpendBatch
open NU8Capacity.Transport

/-- The selected local owner stores no canonical provider request. Its positive
row carries the typed chunk, the acquired and prior bytes, and the typed draw
coordinates. Each of the latter two representations costs at most 16 bytes
per member of an eligible group. The final byte is the observation tag. -/
def chunkRecordNeed (sequence : Nat) (members : List Member) : Nat :=
  (toString sequence).utf8ByteSize +
    (members.map fun m => callRecordBytes ⟨m.call,true⟩).sum + 2 * (16 * 16) + 1

/-- Consecutive slots are priced at their actual decimal sequence widths. -/
def chunkRecordsNeed (sequence : Nat) : List (List Member) → Nat
  | [] => 0
  | members :: more => chunkRecordNeed sequence members + chunkRecordsNeed (sequence + 1) more

/-- Count the retained observation alongside each owner entry. -/
def journalRecordBytes (entries : List OwnedEntry) : Nat :=
  (entries.map fun e => batchEntryBytes e + 1).sum

theorem journalRecordBytes_eq (entries : List OwnedEntry) :
    journalRecordBytes entries = (entries.map batchEntryBytes).sum + entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp only [journalRecordBytes,List.map_cons,List.sum_cons,List.length_cons] at *; omega

end Zcash.Runtime.NU8BatchOwner

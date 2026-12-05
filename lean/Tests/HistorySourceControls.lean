import Tests.WireV1BlockFixtures
import Zcash.Validation.Historical.HistoryExec

namespace Tests.HistorySourceControls

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.CheckedHistory

private def header := Tests.WireV1BlockFixtures.header

-- Structural transactions only: fixed V4 wire footprints plus the conditional
-- binding signature, authored independently of any writer and not admitted.
private def v4 (spends outputs : Bool) : ByteArray :=
  ⟨#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89] ++ Array.replicate 18 0 ++
    (if spends then #[1] ++ Array.replicate 384 0x31 else #[0]) ++
    (if outputs then #[1] ++ Array.replicate 948 0x42 else #[0]) ++ #[0] ++
    (if spends || outputs then Array.replicate 64 0x53 else #[])⟩

private def raw := header ++ ⟨#[4]⟩ ++ v4 false false ++ v4 true false ++ v4 false true ++ v4 true true

private def headerId (bytes : ByteArray) : Hash32 := BitVec.ofNat 256 (bytes.size * 256 + bytes[140]!.toNat)

private def fingerprint (bytes : ByteArray) : Hash32 := BitVec.ofNat 256 (bytes.size * 256 + bytes[bytes.size - 1]!.toNat)

private def hashField (first last : Nat) : Hash32 := BitVec.ofNat 256 (first + last * 256 ^ 31)

private def empty : Transaction :=
  ⟨0, 4, true, 0x892f2085, 0, 29, 0, [], [], by decide, [], 0, [], [], none, none, none, none⟩

private def active : Transaction := { empty with saplingCommitments := [42] }

private def projected : Block where
  rawSha256 := fingerprint raw
  hash := headerId header
  parentHash := hashField 0x11 0x91
  version := 5
  time := 0x12345678
  nBits := 0x2007ffff
  merkleRoot := hashField 0x22 0x92
  commitment := hashField 0x33 0x93
  rawSize := raw.size
  transactions := [empty, active, active, active]

private def disposition (result : Except Error Unit) : Option Error :=
  match result with | .ok _ => none | .error error => some error

-- Same total is not enough: moving one activity to a different occurrence fails.
#guard countActivities projectedActivity projected.transactions == ⟨3, 0, 0⟩
#guard disposition (checkRawFields headerId fingerprint raw projected) == none
#guard disposition (checkRawFields headerId fingerprint raw
  { projected with transactions := [active, empty, active, active] }) == some .rawMismatch
#guard disposition (checkRawFields headerId fingerprint raw
  { projected with transactions := [empty, active, active] }) == some .rawMismatch
#guard disposition (checkRawFields headerId fingerprint raw
  { projected with hash := projected.hash ^^^ 1 }) == some .rawMismatch
-- Rebind the interpreted fingerprint so the exact header fields reject by themselves.
private def wrongTime := raw.set! 100 0x79
#guard disposition (checkRawFields headerId fingerprint wrongTime
  { projected with rawSha256 := fingerprint wrongTime }) == some .rawMismatch
#guard disposition (checkRawFields headerId fingerprint (raw.set! (raw.size - 1) 0x54) projected) == some .rawMismatch
#guard disposition (checkRawFields headerId fingerprint (raw.push 0) projected) == some .rawFraming

end Tests.HistorySourceControls

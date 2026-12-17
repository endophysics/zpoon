module

import Zcash.Experimental.NU8
import Tests.HistoricalSourceDomain
meta import Zcash.Experimental.NU8
meta import Tests.HistoricalSourceDomain

namespace Tests.WireV7Shielded
open Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded Zcash.Validation.Historical
open Tests.HistoricalSourceDomain (nu8Parent)

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError name)
  IO.println name

private def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0x31⟩
private def sig : SignatureValue := ⟨⟨#[0]⟩, bytes 64⟩
private def s : Sapling.Value :=
  ⟨[], [⟨0,0,0,bytes 580,bytes 80⟩], ⟨none, [], [], [bytes 192], sig⟩⟩
private def o : Protocol.Value :=
  ⟨[⟨0,0,0,0,0,bytes 580,bytes 80⟩], 0, ⟨bytes 32, bytes 4992, [sig], sig⟩⟩

#eval check "writer-output-only" (Sapling.encode s).isOk
#eval check "writer-no-extra-anchor" (!(Sapling.encode {s with auth.anchor := some (bytes 32)}).isOk)
#eval check "writer-missing-anchor" (!(Sapling.encode {s with
  spends := [⟨0,0,0⟩], auth.spendProofs := [bytes 192], auth.spendSigs := [sig]}).isOk)
#eval check "writer-ciphertext-tail" (!(Sapling.encode {s with outputs := [⟨0,0,0,bytes 579,bytes 81⟩]}).isOk)
#eval check "writer-missing-output-proof" (!(Sapling.encode {s with auth.outputProofs := []}).isOk)
#eval check "writer-short-spend-proof" (!(Sapling.encode {s with
  spends := [⟨0,0,0⟩], auth.anchor := some (bytes 32),
  auth.spendProofs := [bytes 191], auth.spendSigs := [sig]}).isOk)
#eval check "writer-zero-extra" (!(Sapling.encode {s with auth.binding.info := ⟨#[0,1]⟩}).isOk)
#eval check "writer-disabled" (Protocol.encode .orchard o).isOk
#eval check "writer-ironwood-cross" (Protocol.encode .ironwood {o with flags := 7}).isOk
#eval check "writer-orchard-cross" (!(Protocol.encode .orchard {o with flags := 7}).isOk)
#eval check "writer-reserved" (!(Protocol.encode .ironwood {o with flags := 8}).isOk)
#eval check "writer-short-proof" (!(Protocol.encode .orchard {o with auth.proof := bytes 4991}).isOk)
#eval check "writer-missing-action-sig" (!(Protocol.encode .orchard {o with auth.actionSigs := []}).isOk)
#eval check "writer-short-binding" (!(Protocol.encode .ironwood {o with auth.binding.signature := bytes 63}).isOk)
#eval check "writer-empty-info" (!(Protocol.encode .ironwood {o with auth.binding.info := .empty}).isOk)
#eval check "writer-unknown-info" (Protocol.encode .ironwood {o with auth.binding.info := ⟨#[253,0,1]⟩}).isOk
#eval check "binding-empty" (context (some 0) none == some .empty)
#eval check "index-zero" (context (some 0) (some 0) == some ⟨#[0,0]⟩)
#eval check "index-order" (context (some 0) (some 258) == some ⟨#[2,1]⟩)
#eval check "index-last" (context (some 0) (some 65535) == some ⟨#[255,255]⟩)
#eval check "index-overflow" (context (some 0) (some 65536) == none)
#eval check "unknown-context" (context (some 3) none == none)

private def raw := ByteArray.mk #[0] ++ bytes 64
#eval check "raw-empty-info" (readExact readSignature ⟨raw,0,raw.size⟩).isOk
#eval check "checked-empty-info" (!(readExact readRecord ⟨raw,0,raw.size⟩).isOk)

-- Reach the real mixed-block preparation boundary with *only* stable transactions.
-- The framing planner is the positive prerequisite, not a branch-name check.
private def stable (v6 : Bool) : ByteArray :=
  if v6 then ByteArray.mk #[6,0,0,128,152,182,132,216,227,23,70,55] ++ ⟨Array.replicate 14 0⟩
  else ByteArray.mk #[5,0,0,128,10,39,167,38,180,208,214,194] ++ ⟨Array.replicate 13 0⟩

private def cutoff (v6 : Bool) : Bool := Id.run do
  let block := (ByteArray.mk (Array.replicate 140 0)) ++ ByteArray.mk #[0,1] ++ stable v6
  let c : Cursor := ⟨block,0,block.size⟩
  let .ok _ := MixedBlockProjection.planExact c | return false
  match MixedBlockValidation.prepareExactM (m := Id) (fun _ => []) (fun _ => []) 0 nu8Parent c 0 with
  | .error (.prepare (.unsupported .nu8)) => return true
  | _ => return false

#eval check "nu8-v5-only" (cutoff false)
#eval check "nu8-v6-only" (cutoff true)
end Tests.WireV7Shielded

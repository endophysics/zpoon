module

public import Zcash.Transaction.V7.Transparent.Reassemble
public import Zcash.Transaction.V7.Shielded.Reassemble
public import Zcash.Transaction.V7.Coinbase.Proofs
meta import Zcash.Transaction.V7.Transparent.Reassemble
meta import Zcash.Transaction.V7.Shielded.Reassemble
meta import Zcash.Transaction.V7.Coinbase.Proofs

public section

namespace Downstream.V7Transparent
open Zcash.Encoding.Fields
open Zcash.Transaction.V7

/-- Independently checked projections of one source cursor share one envelope.
The coinbase result is decoded from its actual type-1 effect occurrence; both
reassemblers preserve the entire original envelope, including all other maps. -/
theorem composed {c : Cursor} (t : Transparent.Checked c) (s : Shielded.Checked c)
    {i : Nat} {entry : Envelope.Located Span} {cb : Coinbase.View} {money : Int}
    (coinbase : Envelope.lookup t.view.envelope.effects 1 = some (i,entry))
    (decoded : Coinbase.decode money (Envelope.payloadCursor t.view.envelope entry) = some cb) :
    t.view.envelope = s.view.envelope ∧
    t.view.envelope.effects[i]? = some entry ∧
    (Envelope.payloadCursor t.view.envelope entry).bytes = c.bytes ∧
    Coinbase.Source money (Envelope.payloadCursor t.view.envelope entry) cb ∧
    t.reconstruct = some (c.bytes.extract c.position c.limit) ∧
    s.reconstruct = some (c.bytes.extract c.position c.limit) := by
  obtain ⟨tn, tw, te⟩ := t.source.envelope
  obtain ⟨sn, sw, se⟩ := s.source.envelope
  have ht := (Envelope.decodeExact_iff c t.view.envelope tn).mpr ⟨tw,te⟩
  have hs := (Envelope.decodeExact_iff c s.view.envelope sn).mpr ⟨sw,se⟩
  have same := Except.ok.inj (ht.symm.trans hs)
  have scope := tw.payload_scope (.inl (Envelope.lookup_mem coinbase).1)
  exact ⟨(Prod.mk.inj same).1, Envelope.lookup_index coinbase, scope.2.2.2.1,
    (Coinbase.decode_iff ..).mp decoded, t.reconstruct_original, s.reconstruct_original⟩

private def bytes (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

-- A transparent output, a coinbase economic payload, a Sapling spend, and an
-- opaque effect occur in one envelope. Field bytes are structural examples only.
private def sample (height : UInt8) : ByteArray :=
  ByteArray.mk #[7,0,0,128, 32,163,135,135, 1,0,0,0, 0,0,0,0,
    0, 4, 0,0,13, 0,1,0,0,0,0,0,0,0,0,0,0,0,
    1,0,15, height,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,
    2,0,98,1] ++ bytes 96 4 ++ ByteArray.mk #[0, 42,9,1,0xaa,
    1,2,0,253,100,1] ++ bytes 32 5 ++ bytes 192 6 ++
    ByteArray.mk #[1,0] ++ bytes 64 7 ++ ByteArray.mk #[1,0] ++ bytes 64 8

private def inspect (c : Cursor) (height : UInt8) : Bool := Id.run do
  let input := c.bytes.extract c.position c.limit
  let .ok t := Transparent.decodeWithBudget ⟨.forCursor c,1⟩ c | return false
  let .ok s := Shielded.decodeWithBudget ⟨.forCursor c,1⟩ c | return false
  let .projected x := t.selection | return false
  let some sapling := s.sapling | return false
  let some (_, coinbase) := Envelope.lookup t.envelope.effects 1 | return false
  let some cb := Coinbase.decode 2100000000000000 (Envelope.payloadCursor t.envelope coinbase) | return false
  return decide (t.envelope = s.envelope ∧ x.owner.envelope = t.envelope ∧
    sapling.owner.envelope = t.envelope ∧ cb.height = height.toNat ∧
    x.body.effects.outputs.length = 1 ∧
    t.reassemble = some input ∧ s.reassemble = some input ∧
    t.remainder.effects.length = 3)

private def batch : Bool := Id.run do
  let first := sample 1
  let second := sample 2
  let bytes := first ++ second
  let cursors : List (Cursor × UInt8) :=
    [(⟨bytes, 0, first.size⟩, 1), (⟨bytes, first.size, bytes.size⟩, 2)]
  return cursors.all (fun (c, height) => inspect c height) && decide (first ≠ second)

#guard batch
end Downstream.V7Transparent

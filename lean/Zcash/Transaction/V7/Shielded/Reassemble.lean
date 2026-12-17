module

public import Zcash.Transaction.V7.Shielded.Assembly
public import Zcash.Transaction.V7.Shielded.ProjectionProofs
public import Zcash.Transaction.V7.Shielded.ReconstructionProofs
public import Zcash.Transaction.V7.Envelope.WriterProofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

/-- A public result includes the same original cursor in its type. -/
structure Checked (c : Cursor) where
  view : Projection
  source : Source c view

def project (b : Budget) (c : Cursor) : Except Error (Checked c) :=
  match h : decodeWithBudget b c with
  | .error e => .error e
  | .ok p => .ok ⟨p, ((decodeWithBudget_iff ..).mp h).1⟩

theorem project_iff (b : Budget) (c : Cursor) (p : Projection) :
    (∃ h, project b c = .ok ⟨p,h⟩) ↔ Source c p ∧ b.Allows p := by
  rw [← decodeWithBudget_iff]
  unfold project
  split
  · next _ h => simp [h]
  · next q h =>
    simp only [h, Except.ok.injEq, Checked.mk.injEq]
    constructor
    · rintro ⟨_, eq⟩; exact eq
    · rintro rfl; exact ⟨((decodeWithBudget_iff ..).mp h).1, rfl⟩

open Assembly

def Checked.reconstruct {c} (p : Checked c) := p.view.reassemble

private def Restores (v : Envelope.View) (t : Nat) (out : Option Payloads) :=
  ∃ e a, (v.join t).effect = some e ∧ (v.join t).auth = some a ∧
    out = some ⟨e.2.item.body.extract v.cursor.bytes, a.2.item.body.extract v.cursor.bytes⟩

private theorem restore_pair {α β v t x R} {mat : ByteArray → ByteArray → α → β}
    {encode : β → Except DecodeError Payloads}
    (law : ∀ {e a : Cursor} {w}, R e a w → encode (mat e.bytes a.bytes w) =
      .ok ⟨e.bytes.extract e.position e.limit, a.bytes.extract a.position a.limit⟩)
    (spec : SelectionSpec v t R x) (known : (v.join t).variant = some 0) :
    Restores v t (writePair mat encode x) := by
  cases x with
  | none => exact (spec known).elim
  | some x =>
    obtain ⟨⟨_, eq, he, ha, _⟩, body⟩ := spec
    refine ⟨x.owner.effect, x.owner.auth, he, ha, ?_⟩
    simp only [writePair, Option.bind_some, Owned.materialize, law body, Except.toOption]
    simp only [Owner.effectCursor, Owner.authCursor, Envelope.payloadCursor, eq, Span.extract]

private theorem restore_all {c p} (s : Source c p) (k : Envelope.Key) (understood : Understood k)
    (mem : k ∈ Envelope.keys p.envelope.effects ∨ k ∈ Envelope.keys p.envelope.auths) :
    Restores p.envelope k.typeId ((writeAll p).get k.typeId) := by
  obtain ⟨wireEnd, wire, _⟩ := s.envelope
  have known := wire.join_variant (k := k) (by
    simp only [List.mem_append]
    exact mem.imp_left Or.inr)
  rw [understood.1] at known
  rcases understood.2 with h | h | h <;> rw [h] at known ⊢
  · exact restore_pair Sapling.BodySpec.reconstruct s.sapling known
  · exact restore_pair (Protocol.BodySpec.reconstruct (pool := .orchard)) s.orchard known
  · exact restore_pair (Protocol.BodySpec.reconstruct (pool := .ironwood)) s.ironwood known

private theorem map_rebuild (w : Written) (bytes : ByteArray) (pick : Payloads → ByteArray)
    (xs : List (Envelope.Located Span)) (ok : ∀ x ∈ xs, Understood x.item.key →
      ∃ b, w.get x.item.key.typeId = some b ∧ pick b = x.item.body.extract bytes) :
    xs.mapM (rebuild w bytes pick) = some (xs.map (Envelope.materializeBundle bytes)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head : rebuild w bytes pick x = some (Envelope.materializeBundle bytes x) := by
      by_cases supported : Understood x.item.key
      · obtain ⟨b, found, body⟩ := ok x (.head _) supported
        simp [rebuild, supported, found, body, Envelope.materializeBundle]
      · simp [rebuild, supported]
    rw [List.mapM_cons, head, ih (fun y m => ok y (.tail _ m))]
    rfl

theorem Checked.reconstruct_original {c} (p : Checked c) :
    p.reconstruct = some (c.bytes.extract c.position c.limit) := by
  obtain ⟨n, wire, last⟩ := p.source.envelope
  have es := map_rebuild (writeAll p.view) p.view.envelope.cursor.bytes Payloads.effect
    p.view.envelope.effects (by
      intro x mem known
      obtain ⟨e, _, he, _, out⟩ := restore_all p.source _ known
        (.inl (List.mem_map.mpr ⟨x, mem, rfl⟩))
      have lookup : Envelope.lookup p.view.envelope.effects x.item.key.typeId = some (e.1,e.2) := he
      have found := Envelope.lookup_mem lookup
      have eq := Envelope.ordered_located_unique wire.2.2.2.2.effects found.1 mem found.2
      exact ⟨_,out,by simp [eq]⟩)
  have as_ := map_rebuild (writeAll p.view) p.view.envelope.cursor.bytes Payloads.auth
    p.view.envelope.auths (by
      intro x mem known
      obtain ⟨_, a, _, ha, out⟩ := restore_all p.source _ known
        (.inr (List.mem_map.mpr ⟨x, mem, rfl⟩))
      have lookup : Envelope.lookup p.view.envelope.auths x.item.key.typeId = some (a.1,a.2) := ha
      have found := Envelope.lookup_mem lookup
      have eq := Envelope.ordered_located_unique wire.2.2.2.2.auths found.1 mem found.2
      exact ⟨_,out,by simp [eq]⟩)
  simp only [Checked.reconstruct, Projection.reassemble, es, as_, Option.bind_eq_bind, Option.bind_some]
  change (Envelope.encode p.view.envelope.materialize).toOption = _
  rw [wire.encode_original]
  simp [Envelope.View.span, Span.extract, wire.1, wire.2.1, last, Except.toOption]

/-- The non-dependent inspection route executes the same field-only replay. -/
theorem decodeWithBudget_original {b c p} (h : decodeWithBudget b c = .ok p) :
    p.reassemble = some (c.bytes.extract c.position c.limit) :=
  Checked.reconstruct_original (c := c) ⟨p, ((decodeWithBudget_iff ..).mp h).1⟩

end Zcash.Transaction.V7.Shielded

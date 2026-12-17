module

public import Zcash.Transaction.V7.Transparent.ProjectionProofs
public import Zcash.Transaction.V7.Transparent.ReconstructionProofs
public import Zcash.Transaction.V7.Envelope.WriterProofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields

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

def Checked.reconstruct {c} (p : Checked c) := p.view.reassemble

open Assembly

private theorem restore {c p} (s : Source c p) (known : (p.envelope.join 0).variant = some 0) :
    ∃ e a, (p.envelope.join 0).effect = some e ∧ (p.envelope.join 0).auth = a ∧
      written p = some ⟨e.2.item.body.extract p.envelope.cursor.bytes,
        a.map (fun x => x.2.item.body.extract p.envelope.cursor.bytes)⟩ := by
  cases sel : p.selection with
  | absent =>
    have h := s.selection
    rw [sel] at h
    simp [SelectionSpec, known] at h
  | «opaque» k =>
    have h := s.selection
    rw [sel] at h
    simp [SelectionSpec, known] at h
    exact (h.2 h.1.symm).elim
  | projected x =>
    have spec := s.selection
    rw [sel, SelectionSpec] at spec
    obtain ⟨⟨_, eq, he, ha, _⟩, body⟩ := spec
    refine ⟨x.owner.effect, x.owner.auth, he, ha, ?_⟩
    simp only [written, sel, BodySpec.reconstruct body, Except.toOption]
    simp only [Owner.effectCursor, Owner.authCursor, Envelope.payloadCursor, eq, Span.extract]
    cases x.owner.auth <;> rfl

private theorem map_rebuild (w : Option Payloads) (bytes : ByteArray)
    (pick : Payloads → Option ByteArray) (xs : List (Envelope.Located Span))
    (ok : ∀ x ∈ xs, Understood x.item.key →
      ∃ b, w = some b ∧ pick b = some (x.item.body.extract bytes)) :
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
  have es := map_rebuild (written p.view) p.view.envelope.cursor.bytes (fun b => some b.effect)
    p.view.envelope.effects (by
      intro x mem known
      have variant := wire.join_variant (k := x.item.key) (by
        simp only [List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨x,mem,rfl⟩)))
      rw [known.1, known.2] at variant
      obtain ⟨e, _, he, _, out⟩ := restore p.source variant
      change Envelope.lookup p.view.envelope.effects 0 = some e at he
      have lookup : Envelope.lookup p.view.envelope.effects x.item.key.typeId = some (e.1,e.2) := by simpa [known.1] using he
      have found := Envelope.lookup_mem lookup
      have eq := Envelope.ordered_located_unique wire.2.2.2.2.effects found.1 mem found.2
      exact ⟨_,out,by simp [eq]⟩)
  have as_ := map_rebuild (written p.view) p.view.envelope.cursor.bytes Payloads.auth
    p.view.envelope.auths (by
      intro x mem known
      have variant := wire.join_variant (k := x.item.key) (by
        simp only [List.mem_append]; exact .inr (List.mem_map.mpr ⟨x,mem,rfl⟩))
      rw [known.1, known.2] at variant
      obtain ⟨_, a, _, ha, out⟩ := restore p.source variant
      change Envelope.lookup p.view.envelope.auths 0 = a at ha
      cases a with
      | none =>
        have lookup : Envelope.lookup p.view.envelope.auths x.item.key.typeId = none := by simpa [known.1] using ha
        obtain ⟨i,found⟩ := Envelope.lookup_complete wire.2.2.2.2.auths mem
        rw [lookup] at found
        contradiction
      | some a =>
        have lookup : Envelope.lookup p.view.envelope.auths x.item.key.typeId = some (a.1,a.2) := by simpa [known.1] using ha
        have found := Envelope.lookup_mem lookup
        have eq := Envelope.ordered_located_unique wire.2.2.2.2.auths found.1 mem found.2
        exact ⟨_,out,by simp [eq]⟩)
  simp only [Checked.reconstruct, Projection.reassemble, es, as_, Option.bind_eq_bind, Option.bind_some]
  change (Envelope.encode p.view.envelope.materialize).toOption = _
  rw [wire.encode_original]
  simp [Envelope.View.span, Span.extract, wire.1, wire.2.1, last, Except.toOption]

theorem decodeWithBudget_original {b c p} (h : decodeWithBudget b c = .ok p) :
    p.reassemble = some (c.bytes.extract c.position c.limit) :=
  Checked.reconstruct_original (c := c) ⟨p, ((decodeWithBudget_iff ..).mp h).1⟩

end Zcash.Transaction.V7.Transparent

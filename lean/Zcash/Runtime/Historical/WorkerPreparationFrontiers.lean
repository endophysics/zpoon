module

public import Zcash.Runtime.Historical.WorkerPreparationEnvelope
public import Zcash.Runtime.Historical.BlakeEnvelopeCapacity

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5 (message)
open Zcash.Transaction.Digest.V5.Staged

abbrev InputBytes (qs : List Batch.Request) : Nat := (qs.map (·.input.size)).sum

def ScopeABI (s : Scope) : Prop :=
  s.job < 2 ^ 64 ∧ s.occurrence < 2 ^ 64 ∧ s.index < 2 ^ 64 ∧ s.signingRequest = none ∧
    (s.version = none ∨ s.version = some 6)

theorem ScopeABI.request {scope : Scope} (abi : ScopeABI scope) (stage person input) :
    SignatureDigest.requestInRange (scope.request stage person input) = true := by
  obtain ⟨j,o,i,s,v | v⟩ := abi <;>
    exact (SignatureDigest.requestInRange_iff _).mpr ⟨j,o,i,by simp [Scope.request, s],
      by simp [Scope.request, SignatureDigest.versionInScope, v, s]⟩

private theorem completed_length {cs : List Work} {ds} (h : completed cs = some ds) : ds.length = cs.length := by
  induction cs generalizing ds with
  | nil => simp [completed] at h; simp [← h]
  | cons c cs ih =>
    cases c with
    | hash => simp [completed] at h
    | done s d =>
      cases hs : completed cs with
      | none => simp [completed, hs] at h
      | some found =>
        simp [completed, hs] at h
        simp [← h, ih hs]

private theorem message_width (a b : ByteArray) (ds : List RawDigest) :
    (message a ds b).size = a.size + 32 * ds.length + b.size :=
  message_size a ds b

/-- The selected frontier cannot duplicate its dependency work. A checked
fill preserves every future input's independent bound and the remaining
payload, even when the primitive digest values change. -/
structure LayerExtent {α : Type} (layer : Layer α) (fits : α → Prop)
    (payload weight limit : Nat) : Prop where
  bytes : InputBytes layer.requests ≤ payload
  width : layer.requests.length ≤ weight
  requests : ∀ q ∈ layer.requests, q.input.size ≤ limit ∧ SignatureDigest.requestInRange q = true ∧
    q.signingRequest = none
  fill : ∀ ds out rest, layer.fill ds = some (out, rest) → fits out

private theorem extent_empty {w : Work} {limit} (valid : w.Fits limit) :
    LayerExtent (Layer.pure w) (fun out => out.Fits limit ∧ Work.payload out ≤ Work.payload w ∧
      out.weight ≤ w.weight) (Work.payload w) w.weight limit := by
  constructor
  · simp [Layer.pure, InputBytes]
  · simp [Layer.pure]
  · simp [Layer.pure]
  · intro ds out rest filled
    simp only [Layer.pure, Option.some.injEq, Prod.mk.injEq] at filled
    rw [← filled.1]
    exact ⟨valid, Nat.le_refl _, Nat.le_refl _⟩

mutual
  theorem work_layer_extent (scope : Scope) (abi : ScopeABI scope) (w : Work) {limit}
      (valid : w.Fits limit) : LayerExtent (w.layer scope)
        (fun out => out.Fits limit ∧ Work.payload out ≤ Work.payload w ∧ out.weight ≤ w.weight)
        (Work.payload w) w.weight limit := by
    cases w with
    | done st d => simpa only [Work.layer] using extent_empty valid
    | hash st person a cs b =>
      obtain ⟨nodeBound, tailBound⟩ := valid
      cases child : completed cs with
      | none =>
        have inner := works_layer_extent scope abi cs tailBound
        simp only [Work.layer, child, Layer.map, Work.payload, Work.weight]
        refine ⟨Nat.le_trans inner.bytes (by omega), Nat.le_trans inner.width (by omega), inner.requests, ?_⟩
        intro ds out rest h
        cases result : (Work.layerChildren scope cs).fill ds with
        | none => simp [result] at h
        | some pair =>
          obtain ⟨nodes, remaining⟩ := pair
          simp only [result, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨fits,len,bytes,weight⟩ := inner.fill _ _ _ result
          exact ⟨⟨by rwa [len], fits⟩, by simp only [Work.payload, len]; omega,
            by simp only [Work.weight]; omega⟩
      | some ds =>
        have same := completed_length child
        have len := message_width a b ds
        simp only [Work.layer, child, Layer.map, Layer.ask, Work.payload, Work.weight]
        refine ⟨by simp [InputBytes,Scope.request,len,same], by simp, ?_, ?_⟩
        · intro q h
          simp at h
          subst q
          exact ⟨by simpa [Scope.request, len, same] using nodeBound, abi.request .., abi.2.2.2.1⟩
        · intro replies out rest h
          cases replies with
          | nil => simp at h
          | cons d more =>
            simp at h
            obtain ⟨rfl,rfl⟩ := h
            simp [Work.Fits, Work.payload, Work.weight]
  termination_by structural w

  theorem works_layer_extent (scope : Scope) (abi : ScopeABI scope) (ws : List Work) {limit}
      (valid : Work.FitsChildren limit ws) : LayerExtent (Work.layerChildren scope ws)
        (fun out => Work.FitsChildren limit out ∧ out.length = ws.length ∧
          Work.payloads out ≤ Work.payloads ws ∧ Work.weightChildren out ≤ Work.weightChildren ws)
        (Work.payloads ws) (Work.weightChildren ws) limit := by
    cases ws with
    | nil =>
      simp only [Work.layerChildren, Layer.pure, Work.payloads, Work.weightChildren]
      constructor
      · simp [InputBytes]
      · simp
      · simp
      · intro ds out rest filled
        simp at filled
        obtain ⟨rfl,rfl⟩ := filled
        simp [Work.FitsChildren, Work.payloads, Work.weightChildren]
    | cons w ws =>
      have head := work_layer_extent scope abi w valid.1
      have tail := works_layer_extent scope abi ws valid.2
      simp only [Work.layerChildren, Layer.cons, Work.payloads, Work.weightChildren]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [InputBytes, List.map_append, List.sum_append]
        exact Nat.add_le_add head.bytes tail.bytes
      · rw [List.length_append]
        exact Nat.add_le_add head.width tail.width
      · intro r found
        rcases List.mem_append.mp found with h | h
        · exact head.requests r h
        · exact tail.requests r h
      · intro ds out rest filled
        cases h : (w.layer scope).fill ds with
        | none => simp [h, bind, Option.bind] at filled
        | some pair =>
          obtain ⟨first,left⟩ := pair
          cases t : (Work.layerChildren scope ws).fill left with
          | none => simp [h,t,bind,Option.bind] at filled
          | some pair =>
            obtain ⟨others,after⟩ := pair
            simp [h,t,bind,Option.bind] at filled
            obtain ⟨rfl,rfl⟩ := filled
            obtain ⟨hf,hb,hw⟩ := head.fill _ _ _ h
            obtain ⟨tf,tl,tb,tw⟩ := tail.fill _ _ _ t
            exact ⟨⟨hf,tf⟩, by simp [tl], Nat.add_le_add hb tb, Nat.add_le_add hw tw⟩
  termination_by structural ws
end

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

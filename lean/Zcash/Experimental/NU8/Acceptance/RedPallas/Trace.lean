module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Check
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
public import Zcash.Primitives.RedPallas.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas
open MixedShielded (Job association jobs)
open Authorization.Shielded (Call Receipt)
open Zcash.Validation.Historical.Pallas (realization)

abbrev Operation.Valid (op : Operation) :=
  Zcash.Primitives.RedPallas.Valid op.role op.key.toWireBytes op.message.val op.signature

theorem Operation.verify_iff (op : Operation) : op.verify = true ↔ op.Valid :=
  Zcash.Primitives.RedPallas.verify_iff ..

theorem Operation.reject_iff (op : Operation) : op.verify = false ↔ ¬ op.Valid :=
  Zcash.Primitives.RedPallas.verify_false_iff ..

theorem Operation.protocol_iff (op : Operation) {p : Zcash.Pools.Orchard.Statement.Primitives}
    (bases : Zcash.Primitives.Pallas.FixedBaseAgreement p) :
    op.verify = true ↔ Zcash.Primitives.RedPallas.ProtocolValid p op.role
      op.key.toWireBytes op.message.val op.signature :=
  Zcash.Primitives.RedPallas.verify_iff_protocolValid _ _ _ _ _
    (Zcash.Primitives.RedPallas.roleBaseAgreement_of_fixed bases _)

/-- Even on rejection, the actual invocations form a prefix of the immutable
source demand. No aggregate, completion count or speculative tail fills it in. -/
theorem calls_prefix (i j cs rs) :
    (checkCalls i j cs rs).observations.map Observation.op <+: operations i j cs ∧
    ∀ row ∈ (checkCalls i j cs rs).observations, row.accepted = row.op.verify := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [checkCalls, mismatch, stop, operations]
  | cons c cs ih =>
    cases rs with
    | nil => simp [checkCalls, mismatch, stop]
    | cons r rs =>
      obtain ⟨prefixOf, actual⟩ := ih rs
      cases h : operation i j c with
      | none =>
        cases hr : r.accepted
        · simp [checkCalls, h, hr, stop]
        · simpa [checkCalls, h, hr, operations] using And.intro prefixOf actual
      | some op =>
        cases hv : op.verify <;> cases hr : r.accepted <;>
          simp [checkCalls, h, hr, hv, operations]
        simpa [operations] using And.intro prefixOf actual

/-- A negative local decision can never be hidden by a provider success.
With a matching negative bit, rejection is semantic rather than operational. -/
theorem local_negative {i j c op} (atCall : operation i j c = some op) (invalid : ¬op.Valid)
    (cs : List Call) (r : Receipt) (rs : List Receipt) :
    checkCalls i j (c :: cs) (r :: rs) =
      ⟨if r.accepted then .error (.provider "RedPallas disagreement")
        else .error (.rejected (.comparedRedPallas j.occurrence)), [⟨op,false,r.accepted⟩]⟩ := by
  cases hr : r.accepted <;> simp [checkCalls,atCall,op.reject_iff.mpr invalid,hr]

def positive (op : Operation) : Observation := ⟨op,true,true⟩

private theorem calls_ok {i j cs rs} (ok : (checkCalls i j cs rs).result = .ok ()) :
    rs.all Receipt.accepted = true ∧
    (checkCalls i j cs rs).observations = (operations i j cs).map positive ∧
    ∀ op ∈ operations i j cs, op.Valid := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp_all [checkCalls,operations,mismatch,stop]
  | cons c cs ih =>
    cases rs with
    | nil => simp [checkCalls,mismatch,stop] at ok
    | cons r rs =>
      cases h : operation i j c with
      | none =>
        cases hr : r.accepted with
        | false => simp [checkCalls,h,hr,stop] at ok
        | true =>
          simp [checkCalls,h,hr] at ok
          simpa [checkCalls,h,hr,operations] using ih ok
      | some op =>
        cases hv : op.verify <;> cases hr : r.accepted <;> simp [checkCalls,h,hv,hr] at ok
        obtain ⟨yes,trace,valid⟩ := ih ok
        simp [checkCalls,h,hv,hr,yes,operations,positive] at trace valid ⊢
        exact ⟨trace,op.verify_iff.mp hv,valid⟩

/-- The selected Pallas plan is retained here, not just a post-hoc equality
between a provider and some unrelated sequence of locally valid bytes. -/
structure Checked (i : Nat) (j : Job) (e : MixedShielded.Evidence) : Prop where
  supported : RedPallas.supported j = true
  associated : association j e = true
  accepted : e.receipts.all Receipt.accepted = true
  prepared : ∃ a : Pallas.PreparedJob realization j, Pallas.prepareJob realization j = .ok a ∧
    a.check e = true ∧ (j.pool ≠ .sapling → ∃ x, a.expected = some x)
  trace : (checkJob i j e).observations = (operations i j (e.receipts.map Receipt.call)).map positive
  valid : ∀ op ∈ operations i j (e.receipts.map Receipt.call), op.Valid

theorem Checked.expected {i j e} (h : Checked i j e) (action : j.pool ≠ .sapling) :
    ∃ a : Pallas.PreparedJob realization j, Pallas.prepareJob realization j = .ok a ∧
      ∃ x, a.expected = some x ∧ e.derived = x.derived ∧ e.receipts.map Receipt.call = x.calls ∧
        (checkJob i j e).observations = (operations i j x.calls).map positive ∧
        ∀ op ∈ operations i j x.calls, op.Valid := by
  obtain ⟨a,ran,checked,present⟩ := h.prepared
  obtain ⟨x,found⟩ := present action
  obtain ⟨key,calls⟩ := Pallas.PreparedJob.calls checked found
  exact ⟨a,ran,x,found,key,calls,by rw [← calls]; exact h.trace,by rw [← calls]; exact h.valid⟩

theorem Checked.fold {i j e} (h : Checked i j e) : j.BindingFold Zcash.Primitives.Pallas.group e := by
  obtain ⟨a,_,checked,_⟩ := h.prepared
  exact a.bindingFold checked

theorem Checked.encoding {i j e} (h : Checked i j e) : j.EphemeralMeaning := by
  obtain ⟨a,_⟩ := h.prepared
  exact a.ephemerals

theorem checkJob_sound {i j e} (ok : (checkJob i j e).result = .ok ()) : Checked i j e := by
  unfold checkJob at ok
  split at ok <;> try contradiction
  rename_i supportedAt
  cases hp : Pallas.prepareJob realization j with
  | error f => simp [hp,stop] at ok
  | ok a =>
    simp only [hp] at ok
    split at ok <;> try contradiction
    rename_i aligned
    simp only [Bool.and_eq_true] at aligned
    obtain ⟨checked,assoc⟩ := aligned
    cases hx : a.expected with
    | none =>
      simp only [hx] at ok
      split at ok <;> try contradiction
      rename_i sapling
      split at ok <;> try contradiction
      rename_i accepted
      refine ⟨supportedAt,assoc,accepted,⟨a,hp,checked,fun h => False.elim (h sapling)⟩,?_,?_⟩
      · simp [checkJob,supportedAt,hp,checked,assoc,hx,sapling,accepted,operations,operation]
      · simp [operations,operation,sapling]
    | some x =>
      simp only [hx] at ok
      have calls := (a.calls checked hx).2
      obtain ⟨accepted,trace,valid⟩ := calls_ok ok
      refine ⟨supportedAt,assoc,accepted,⟨a,hp,checked,fun _ => ⟨x,hx⟩⟩,?_,by rw [calls]; exact valid⟩
      simp only [checkJob,supportedAt,hp,checked,assoc,hx,Bool.and_self,↓reduceIte,calls,trace]

private theorem before_ok {a : Report} {tail : Unit → Report}
    (ok : (a.before tail).result = .ok ()) : a.result = .ok () ∧ (tail ()).result = .ok () := by
  cases h : a.result with
  | error f => simp [Report.before,h] at ok
  | ok u => cases u; exact ⟨rfl,by simpa [Report.before,h] using ok⟩

theorem first_failure {i j js e es f} (atJob : (checkJob i j e).result = .error f) :
    scan i (j :: js) (e :: es) = checkJob i j e := by simp [scan,Report.before,atJob]

/-- Source-ordered, positional concatenation, including duplicate jobs. -/
def inventory (start : Nat) : List Job → List MixedShielded.Evidence → List Operation
  | j :: js, e :: es => operations start j (e.receipts.map Receipt.call) ++ inventory (start+1) js es
  | _, _ => []

theorem scan_sound {start js es} (ok : (scan start js es).result = .ok ()) :
    js.length = es.length ∧ (scan start js es).observations = (inventory start js es).map positive ∧
    ∀ (i : Nat) j e, js[i]? = some j → es[i]? = some e → Checked (start+i) j e := by
  induction js generalizing es start with
  | nil => cases es <;> simp_all [scan,inventory,mismatch,stop]
  | cons j js ih =>
    cases es with
    | nil => simp [scan,mismatch,stop] at ok
    | cons e es =>
      rw [scan] at ok
      obtain ⟨first,rest⟩ := before_ok ok
      have head := checkJob_sound first
      obtain ⟨length,trace,later⟩ := ih rest
      refine ⟨by simp [length],?_,?_⟩
      · simp only [scan,Report.before,first,head.trace,trace,inventory,List.map_append]
      intro i j' e' hj he
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj he
        subst j' e'; exact head
      | succ i =>
        rw [show start+i.succ = start+1+i by omega]
        exact later i j' e' hj he

theorem checked_at {plan es} (ok : (inspect plan es).result = .ok ()) {i : Nat} {j : Job}
    (selected : (jobs plan)[i]? = some j) :
    ∃ e, es[i]? = some e ∧ Checked i j e := by
  obtain ⟨length,_,each⟩ := scan_sound ok
  have lt := List.getElem?_eq_some_iff.mp selected |>.choose
  have bound : i < es.length := length ▸ lt
  refine ⟨es[i],List.getElem?_eq_getElem bound,?_⟩
  simpa using each i j _ selected (List.getElem?_eq_getElem bound)

end Zcash.Experimental.NU8.Acceptance.RedPallas

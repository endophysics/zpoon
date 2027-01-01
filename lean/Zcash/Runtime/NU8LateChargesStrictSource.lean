module

public import Zcash.Runtime.NU8LateChargesStrict
public import Zcash.Experimental.NU8.Acceptance.LateAction

public section
namespace Zcash.Runtime.NU8LocalBatch
open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Authorization.Shielded (Call)

private theorem spendCall_valid {m : Member} {a : LocalActionCheck.ActionSite}
    (call : m.call = a.spendCall i) : m.individual = true ↔ LocalActionCheck.Signed a := by
  have eq := congrArg LocalActionCheck.ValidSpend call
  change (m.individual = true) = (Zcash.Primitives.RedPallas.verify .spendAuth a.effect.rk.toWireBytes
    a.message.val (a.signature.extract a.raw) = true) at eq
  rw [eq, Zcash.Primitives.RedPallas.verify_iff]

/-- Preserve the first invalid source Action and its successful signing
prefix when transferring the original calls into the selected group. -/
theorem FirstInvalid.of_unspent {actions : List LocalActionCheck.ActionSite} {members : List Member}
    (failure : LocalActionCheck.Unspent start actions site)
    (calls : members.map Member.call = (actions.zipIdx start).map (fun (a,i) => a.spendCall i)) :
    FirstInvalid members site := by
  induction failure generalizing members with
  | @here a i rest invalid =>
    cases members with
    | nil => simp [List.zipIdx_cons] at calls
    | cons head tail =>
      have first := (List.cons.inj (by simpa only [List.map_cons,List.zipIdx_cons] using calls)).1
      have idx : head.index = i := by
        have eq := congrArg Call.role first
        simpa [Member.call,LocalActionCheck.ActionSite.spendCall] using eq
      exact idx ▸ FirstInvalid.here (Bool.eq_false_iff.mpr (fun yes => invalid ((spendCall_valid first).mp yes)))
  | later good _ ih =>
    cases members with
    | nil => simp [List.zipIdx_cons] at calls
    | cons head tail =>
      simp only [List.map_cons, List.zipIdx_cons, List.cons.injEq] at calls
      exact .later ((spendCall_valid calls.1).mpr good) (ih calls.2)

/-- Connect the successful semantic proof and Binding prerequisites to the
actual selected primitive. No verifier result for the whole slot is an input. -/
def StrictResidualSlot.ofSemantic {check bp} {g : Batch.Group bp}
    {accepts : Zcash.Primitives.Ironwood.Input → Prop}
    (decision : LocalActionCheck.Decision check accepts)
    (prepared : LocalActionCheck.Prepared (.v7 g.modern))
    (selected : LocalActionCheck.select (.modern g.modern) = .ok (some (.v7 g.modern)))
    (opened : LocalActionCheck.prepare (.v7 g.modern) = .ok prepared)
    (proved : LocalActionCheck.AcceptedProof accepts prepared.input)
    (binding : prepared.wire.Bound prepared.bindingPoint)
    (calls : prepared.wire.spendCalls = g.members.map Member.call) (admitted : g.WorkerAdmitted) :
    StrictResidualSlot check g :=
  ⟨prepared,selected,opened,decision.accepted _ (by rw [prepared.inputAt]) proved,
    (Zcash.Primitives.RedPallas.verify_iff _ _ _ _).mpr binding,calls,admitted⟩

theorem StrictResidualSlot.firstInvalid {check bp} {g : Batch.Group bp} (source : StrictResidualSlot check g)
    (invalid : LocalActionCheck.Unspent 0 source.prepared.wire.actions i) :
    FirstInvalid g.members i :=
  FirstInvalid.of_unspent invalid source.calls.symm

end Zcash.Runtime.NU8LocalBatch

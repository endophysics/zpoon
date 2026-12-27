module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open MixedShielded (Job Evidence)
open Authorization.Shielded (Receipt)
open Zcash.Pools.Sapling.Statement

/-- The list of observations is exactly the ordered signature subsequence,
not the native proof inventory and not a count supplied by a provider. -/
def observations (i : Nat) (j : Job) (steps : List Step) : List Observation :=
  steps.filterMap fun step => match step with
  | .proof .. => none
  | .signature site use => some ⟨i,j,site,use,true,true⟩

def Step.Valid : Step → Prop
  | .proof .. => True
  | .signature site use => use.Valid site

theorem checkCalls_sound {i j steps rs} (ok : (checkCalls i j steps rs).result = .ok ()) :
    rs.all Receipt.accepted = true ∧ (∀ s ∈ steps, s.Valid) ∧
    (checkCalls i j steps rs).observations = observations i j steps := by
  induction steps generalizing rs with
  | nil => cases rs <;> simp_all [checkCalls, mismatch, stop, observations]
  | cons step steps ih =>
    cases rs with
    | nil => simp [checkCalls,mismatch,stop] at ok
    | cons receipt rs =>
      cases step with
      | proof role row bytes =>
        cases natv : receipt.accepted
        · simp [checkCalls,natv,stop] at ok
        · obtain ⟨rest, valid, observed⟩ := ih (by simpa [checkCalls,natv] using ok)
          refine ⟨by simp [natv,rest],?_,by simpa [checkCalls,natv,observations] using observed⟩
          intro s member
          rcases List.mem_cons.mp member with rfl | mem
          · trivial
          · exact valid _ mem
      | signature site use =>
        cases actual : use.verify site <;> cases native : receipt.accepted <;>
          simp only [checkCalls,actual,native,bne_self_eq_false, Bool.false_eq_true, ite_false] at ok
        · contradiction
        · contradiction
        · contradiction
        · obtain ⟨rest,valid,observed⟩ := ih ok
          refine ⟨by simp [native,rest], ?_, by
            simp only [checkCalls, actual, native, observations] at observed ⊢
            simp [observed]⟩
          intro s member
          rcases List.mem_cons.mp member with rfl | mem
          · exact (Use.verify_iff _ _).mp actual
          · exact valid _ mem

structure CheckedInputs (i : Nat) (j : Job) (e : Evidence) {w : Wire} (x : Inputs w) : Prop where
  calls : e.receipts.map Receipt.call = x.steps.map Step.call
  binding : e.derived = x.bindingPoint.representation
  native : e.receipts.all Receipt.accepted = true
  valid : ∀ s ∈ x.steps, s.Valid
  observed : (checkInputs i j e x).observations = observations i j x.steps

theorem checkInputs_sound {i j e w} {x : Inputs w}
    (ok : (checkInputs i j e x).result = .ok ()) : CheckedInputs i j e x := by
  unfold checkInputs at ok
  dsimp only at ok
  split at ok
  · rename_i associated
    obtain ⟨native,valid,seen⟩ := checkCalls_sound ok
    refine ⟨associated.2.symm,associated.1.symm,native,valid,?_⟩
    simp only [checkInputs, ite_eq_left associated]
    exact seen
  · contradiction

theorem CheckedInputs.spend {i j e w} {p : Inputs w} (h : CheckedInputs i j e p)
    {n : Nat} {s : SpendWire} {x : DecodedSpend}
    (source : w.spends[n]? = some s) (decoded : p.spends[n]? = some x) :
    Zcash.Pools.Sapling.Statement.RedJubjub.SpendValid group Zcash.Primitives.RedJubjub.profile
      x.val.rk s.message (s.signature.extract w.raw) :=
  h.valid _ (List.mem_of_getElem? (p.spendAt source decoded).2.1)

theorem CheckedInputs.bindingValid {i j e w} {p : Inputs w} (h : CheckedInputs i j e p) :
    Zcash.Pools.Sapling.Statement.RedJubjub.BindingValid group Zcash.Primitives.RedJubjub.profile
      p.bindingPoint w.bindingMessage (w.binding.extract w.raw) :=
  h.valid _ (List.mem_of_getElem? p.bindingAt)

theorem CheckedInputs.receiptCount {i j e w} {p : Inputs w} (h : CheckedInputs i j e p) :
    e.receipts.length = 2 * w.spends.length + w.outputs.length + 1 := by
  simpa only [List.length_map,p.cardinality.2.2] using congrArg List.length h.calls

private theorem prepare_none {j : Job} (none : prepare j = .ok none) : j.pool ≠ .sapling := by
  unfold prepare at none
  cases hw : wire j with
  | error f => simp [hw, bind, Except.bind] at none
  | ok o =>
    cases o with
    | none =>
      cases j with
      | old r pool =>
        cases pool <;> simp [Job.pool, wire] at hw ⊢
        split at hw <;> cases hw
      | modern j =>
        cases owned : j.bundle with
        | sapling p => simp [wire,owned] at hw; split at hw <;> cases hw
        | protocol a => cases hp : a.pool <;> simp [Job.pool,owned,hp]
    | some w =>
      cases hd : w.decode <;> simp [hw, hd, bind, pure, Except.bind, Except.pure] at none

structure Checked (i : Nat) (j : Job) (e : Evidence) : Prop where
  native : e.receipts.all Receipt.accepted = true
  sapling : j.pool = .sapling → ∃ (w : Wire) (x : Inputs w),
    prepare j = .ok (some ⟨w,x⟩) ∧ CheckedInputs i j e x

theorem checkJob_sound {i j e} (ok : (checkJob i j e).result = .ok ()) : Checked i j e := by
  cases hp : prepare j with
  | error f => simp [checkJob,hp,stop] at ok
  | ok p =>
    cases p with
    | none =>
      simp only [checkJob,hp] at ok
      unfold unrelated at ok
      split at ok
      · contradiction
      · split at ok
        · exact ⟨by assumption,fun h => (prepare_none hp h).elim⟩
        · contradiction
    | some z =>
      obtain ⟨w,x⟩ := z
      have passed := checkInputs_sound (i := i) (j := j) (e := e) (x := x) (by simpa [checkJob,hp] using ok)
      exact ⟨passed.native,fun _ => ⟨w,x,hp,passed⟩⟩

private theorem scan_at {i js es} (ok : (scan i js es).result = .ok ()) {n : Nat} {j : Job} {e : Evidence}
    (atJob : js[n]? = some j) (atReply : es[n]? = some e) : Checked (i+n) j e := by
  induction js generalizing es n i with
  | nil => simp at atJob
  | cons job js ih =>
    cases es with
    | nil => simp at atReply
    | cons reply es =>
      cases gate : (checkJob i job reply).result with
      | error f => simp [scan,Report.before,gate] at ok
      | ok u =>
        cases u
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at atJob atReply
          cases atJob; cases atReply
          exact checkJob_sound gate
        | succ n =>
          have tail := ih (i := i+1) (by simpa [scan,Report.before,gate] using ok)
            (by simpa using atJob) (by simpa using atReply)
          simpa only [Nat.add_comm 1 n,Nat.add_assoc] using tail

theorem inspect_at {p es} (ok : (inspect p es).result = .ok ()) {i : Nat} {j : Job} {e : Evidence}
    (atJob : (MixedShielded.jobs p)[i]? = some j) (atReply : es[i]? = some e) : Checked i j e := by
  simpa only [Nat.zero_add] using scan_at ok atJob atReply

end Zcash.Experimental.NU8.Acceptance.RedJubjub

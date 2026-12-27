module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Coverage
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open MixedShielded (Job Primitives)
open Authorization.Shielded (Call Receipt)
open Zcash.Primitives.RedJubjub (verify)

/-- The non-Sapling interpretation, including the Pallas group, is unchanged. -/
def primitives (p : Primitives) : Primitives :=
  {p with saplingSpendSignature := fun k m s => verify .spendAuth k.toWireBytes m.val s = true,
          saplingBinding := fun k m s => verify .binding k.toWireBytes m.val s = true}

def meaning (m : Meaning) : Meaning := {m with shielded := primitives m.shielded}

/-- The only remaining native Sapling meaning is Groth16, independently at
its Spend and Output proof call sites. Action operations are unrelated. -/
def remaining (p : Primitives) : Primitives :=
  {p with saplingSpendSignature := fun _ _ _ => True, saplingBinding := fun _ _ _ => True}

structure Residual (m : Meaning) (build : Authorization.PQ.Build) (p : MixedShielded.Plan)
    (a : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build a.scripts a.old
  shielded : MixedShielded.NativeMeaning (remaining m.shielded).meaning (MixedShielded.jobs p) a.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs p) a.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs p) a.shielded
  recovery : Economics.truthful m.recovery a.recovery

theorem replacement {m : Meaning}
    (s b : Zcash.Types.Hash32 → Zcash.Primitives.Blake2b256.Digest → ByteArray → Prop) :
    let changed := {m with shielded := {m.shielded with saplingSpendSignature := s, saplingBinding := b}}
    meaning changed = meaning m ∧ ∀ build p a, Residual changed build p a ↔ Residual m build p a :=
  ⟨rfl,by
    intro build p a
    constructor <;> rintro ⟨t,s,f,e,r⟩ <;> exact ⟨t,s,f,e,r⟩⟩

private theorem restoreSapling {p : Primitives} {j : Job} (pool : j.pool = .sapling)
    {step : Step} (verified : step.Valid) (residual : (remaining p).meaning j step.call) :
    (primitives p).meaning j step.call := by
  cases step with
  | proof role row bytes =>
    cases role <;> simp [Primitives.meaning,Step.call,pool,remaining,primitives] at residual ⊢ <;> assumption
  | signature site use =>
    have checked := (Use.verify_raw use site).trans ((Use.verify_iff _ _).mpr verified)
    cases site <;> simpa [Primitives.meaning,Step.call,Use.call,Site.callRole,Site.crypto,pool,primitives] using checked

private theorem restoreOther {p : Primitives} {j : Job} {c : Call} (nonSapling : j.pool ≠ .sapling)
    (h : (remaining p).meaning j c) : (primitives p).meaning j c := by
  obtain ⟨role,args⟩ := c
  cases pool : j.pool with
  | sapling => exact (nonSapling pool).elim
  | orchard | ironwood => cases role <;> cases args <;>
      simp [Primitives.meaning,pool,remaining,primitives] at h ⊢ <;> assumption

theorem Checked.meaning {p : Primitives} {i j e} (checked : Checked i j e)
    {r : Receipt} (member : r ∈ e.receipts) (residual : (remaining p).meaning j r.call) :
    (primitives p).meaning j r.call := by
  by_cases pool : j.pool = .sapling
  · obtain ⟨_,x,_,localFacts⟩ := checked.sapling pool
    have onSchedule := List.mem_map_of_mem (f := Receipt.call) member
    rw [localFacts.calls] at onSchedule
    obtain ⟨s,inPlan,callEq⟩ := List.mem_map.mp onSchedule
    rw [← callEq] at residual ⊢
    exact restoreSapling pool (localFacts.valid s inPlan) residual
  · exact restoreOther pool residual

/-- Rebuild the existing verification interface from only the uncovered
meanings. Neither the accepted signatures nor their coordinates or key folds
are supplied by a native predicate. -/
theorem Residual.checked {m build plan a} (obs : Residual m build plan a)
    (passed : (inspect plan a.shielded).result = .ok ()) : Acceptance.Evidence (meaning m) build plan a := by
  refine ⟨obs.transparent,?_,obs.binding,obs.encoding,obs.recovery⟩
  intro i j e atJob atReply r member accepted
  exact (inspect_at passed atJob atReply).meaning member (obs.shielded i j e atJob atReply r member accepted)

end Zcash.Experimental.NU8.Acceptance.RedJubjub

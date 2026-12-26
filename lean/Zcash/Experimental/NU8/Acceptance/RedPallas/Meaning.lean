module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Trace
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Primitives.RedPallas (Valid)
open Authorization.Shielded (ActionAlgorithms ActionSemanticAlgorithms ActionSource ActionVerifierMeaning
  ActionVerified ActionReceiptMeaning actionVerified_of_receipts Receipt Call)
open MixedShielded (Job OldPool)

/-- The selected spender and binder use different bases. No provider predicate
is used for either determination, including in the V5/V6 rows. -/
def primitives (p : MixedShielded.Primitives) : MixedShielded.Primitives :=
  { p with
    actionSignature := fun _ k m s => Valid .spendAuth k.toWireBytes m.val s
    actionBinding := fun _ k m s => Valid .binding k.toWireBytes m.val s }

def meaning (m : Meaning) : Meaning :=
  { m with group := Zcash.Primitives.Pallas.group, shielded := primitives m.shielded }

/-- Only the four Sapling operations and Action aggregate proofs are interpreted
externally. The two Action signature fields impose no obligations, even if a
native backend reports positive results for every signature. -/
def remaining (p : MixedShielded.Primitives) : MixedShielded.Primitives :=
  { p with actionSignature := fun _ _ _ _ => True, actionBinding := fun _ _ _ _ => True }

structure Residual (m : Meaning) (build : Authorization.PQ.Build) (p : MixedShielded.Plan)
    (a : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build a.scripts a.old
  shielded : MixedShielded.NativeMeaning (remaining m.shielded).meaning (MixedShielded.jobs p) a.shielded
  recovery : Economics.truthful m.recovery a.recovery

private theorem restore {p : MixedShielded.Primitives} {i : Nat} {j : Job} {c : Call}
    (unrelated : (remaining p).meaning j c)
    (verified : ∀ op, operation i j c = some op → op.Valid) : (primitives p).meaning j c := by
  obtain ⟨role,args⟩ := c
  cases pool : j.pool <;> cases role <;> cases args <;>
    simp [MixedShielded.Primitives.meaning,remaining,primitives,operation,pool,Operation.Valid,
      Operation.role] at unrelated verified ⊢ <;> assumption

theorem Checked.meaning {p : MixedShielded.Primitives} {i j e} (h : Checked i j e)
    {r : Receipt} (member : r ∈ e.receipts) (unrelated : (remaining p).meaning j r.call) :
    (primitives p).meaning j r.call := by
  apply restore (i := i) unrelated
  intro op selected
  exact h.valid op (List.mem_filterMap.mpr ⟨r.call,List.mem_map_of_mem member,selected⟩)

/-- Reconstruct the unmodified installed-state interface. In particular neither
a native signature-truth nor a native Pallas point/fold premise is required. -/
theorem Residual.checked {m build plan a} (obs : Residual m build plan a)
    (ok : (inspect plan a.shielded).result = .ok ()) : Evidence (meaning m) build plan a := by
  have atJob := (scan_sound ok).2.2
  refine ⟨obs.transparent,?_,?_,?_,obs.recovery⟩
  · intro i j e hj he receipt member accepted
    exact (atJob i j e hj he).meaning member (obs.shielded i j e hj he receipt member accepted)
  · intro i j e hj he; exact (atJob i j e hj he).fold
  · intro i j e hj he _ _; exact (atJob i j e hj he).encoding

def pool : Zcash.Transaction.V7.Shielded.Pool → OldPool
  | .orchard => .orchard
  | .ironwood => .ironwood

def raw (p : MixedShielded.Primitives) : ActionAlgorithms where
  proof o _ := p.actionProof (pool o)
  spendSignature _ k m s := Valid .spendAuth k.toWireBytes m.val s
  bindingSignature _ k m s := Valid .binding k.toWireBytes m.val s

def semantic (p : MixedShielded.Primitives) : ActionSemanticAlgorithms where
  proof o _ rows := p.actionProof (pool o) (rows.map (fun x => x.instanceValues.map encodeBase))
  spendSignature _ k m s := Valid .spendAuth k.representation.toWireBytes m.val s
  bindingSignature _ k m s := Valid .binding k.representation.toWireBytes m.val s

/-- Representation only: the source supplies canonical rk and the entire
post-NU6.3 matrix. No signature validity or proof success is assumed here. -/
theorem verifierMeaning (p : MixedShielded.Primitives) {adapter b inputs anchor flags}
    (src : ActionSource Zcash.Primitives.Pallas.group adapter b inputs anchor flags) :
    ActionVerifierMeaning (raw p) (semantic p) adapter b inputs := by
  constructor
  · have matrix : b.actions.zipIdx.map (fun pair => adapter.row b pair.2 pair.1) =
        (b.actions.map inputs).map (fun x => x.instanceValues.map encodeBase) := by
      calc
        _ = b.actions.zipIdx.map (fun pair => (inputs pair.1).instanceValues.map encodeBase) := by
          apply List.map_congr_left
          exact fun pair mem => src.row pair mem
        _ = _ := by
          simpa only [List.map_map,Function.comp_def] using congrArg
            (List.map (fun a => (inputs a).instanceValues.map encodeBase)) (List.zipIdx_map_fst 0 b.actions)
    intro agg
    simp only [raw,semantic,matrix] at agg ⊢
    exact agg
  · intro a mem valid
    have key : (inputs a).rk.representation = a.effect.rk := (src.sourceInputs a mem).2.2.2.1
    simpa only [raw,semantic,key] using valid
  · intro key atKey valid
    simpa only [raw,semantic,atKey] using valid

private theorem action_call {p : MixedShielded.Primitives} {j : Authorization.Shielded.Job} {b c}
    (owned : j.bundle = .protocol b) (h : (primitives p).meaning (.modern j) c) :
    (raw p).callMeaning b.pool c := by
  obtain ⟨role,args⟩ := c
  cases atPool : b.pool <;> cases role <;> cases args <;>
    simp [Job.pool,owned,atPool,MixedShielded.Primitives.meaning,primitives,raw,pool,
      ActionAlgorithms.callMeaning] at h ⊢ <;> assumption

/-- The original Action algorithm consumer receives the concrete meanings
from this invocation, not an arbitrary `ActionVerifierMeaning` hypothesis. -/
theorem checked_actions {p : MixedShielded.Primitives} {i j e adapter b inputs anchor flags}
    (checked : Checked i (.modern j) e) (owned : j.bundle = .protocol b)
    (src : ActionSource Zcash.Primitives.Pallas.group adapter b inputs anchor flags)
    (calls : e.receipts.map Receipt.call = b.calls adapter)
    (other : ∀ r ∈ e.receipts, r.accepted = true → (remaining p).meaning (.modern j) r.call) :
    ActionVerified Zcash.Primitives.Pallas.group adapter (semantic p) b inputs anchor flags := by
  apply actionVerified_of_receipts src calls (List.all_eq_true.mp checked.accepted) _ (verifierMeaning p src)
  intro r member accepted
  exact action_call owned (checked.meaning member (other r member accepted))

end Zcash.Experimental.NU8.Acceptance.RedPallas

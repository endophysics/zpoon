module

public import Zcash.Experimental.NU8.Acceptance.Progress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SourceArguments
open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization
open MixedShielded (OldRow OldPool)

/-- Only the accepted primitive calls are rendered here. There are no supplied
verdicts. The converse below requires the meaning of *each* of the arguments. -/
def render (cs : List Call) : List Receipt := cs.map fun c => ⟨c,true⟩

@[simp] theorem rendered (cs : List Call) : (render cs).map Receipt.call = cs := by
  simp [render, Function.comp_def]

/-- An old spend consumes one original proof and one authorization interval.
The roundtrip condition is only point/field representation, not verification. -/
inductive Spends (raw : ByteArray) (msg : Zcash.Primitives.Blake2b256.Digest)
    (anchor : Option Hash32) : Nat → List Zcash.Pools.Sapling.WireV5.Spend.View →
      List Span → List Span → List SpendInputs → List Call → Prop where
  | nil : Spends raw msg anchor i [] [] [] [] []
  | cons {i s ss proof proofs sig sigs ins cs}
      (x : {v : SpendInputs // SpendSource Coordinates.group anchor s v})
      (point : spend Coordinates.group anchor s ((x.val.instanceValues.map encodeBase).map
        (·.value)) = .ok x)
      (tail : Spends raw msg anchor (i+1) ss proofs sigs ins cs) :
      Spends raw msg anchor i (s :: ss) (proof :: proofs) (sig :: sigs) (x.val :: ins)
        (⟨.spendProof i, .proof [x.val.instanceValues.map encodeBase] (proof.extract raw)⟩ ::
         ⟨.spendSignature i, .signature x.val.rk.representation msg (sig.extract raw)⟩ :: cs)

inductive Outputs (raw : ByteArray) : Nat → List Zcash.Pools.Sapling.WireV5.Output.View →
    List Span → List OutputInputs → List Call → Prop where
  | nil : Outputs raw i [] [] [] []
  | cons {i o os proof proofs ins cs}
      (x : {v : OutputInputs // OutputSource Coordinates.group o v})
      (point : output Coordinates.group o ((x.val.instanceValues.map encodeBase).map
        (·.value)) = .ok x)
      (tail : Outputs raw (i+1) os proofs ins cs) :
      Outputs raw i (o :: os) (proof :: proofs) (x.val :: ins)
        (⟨.outputProof i, .proof [x.val.instanceValues.map encodeBase] (proof.extract raw)⟩ :: cs)

theorem Spends.readback {raw msg anchor i ss ps sigs ins cs}
    (s : Spends raw msg anchor i ss ps sigs ins cs) (rest : List Receipt) :
    MixedShielded.oldSpendCalls raw msg anchor i ss ps sigs (render cs ++ rest) =
      some (ins,cs,rest) := by
  induction s with
  | nil => rfl
  | cons x point tail ih =>
    simp only [render, List.map_cons, List.cons_append, MixedShielded.oldSpendCalls,
      point, bind, Option.bind] at ih ⊢
    simp [ih]

theorem Outputs.readback {raw i os ps ins cs} (s : Outputs raw i os ps ins cs)
    (rest : List Receipt) :
    MixedShielded.oldOutputCalls raw i os ps (render cs ++ rest) = some (ins,cs,rest) := by
  induction s with
  | nil => rfl
  | cons x point tail ih =>
    simp only [render, List.map_cons, List.cons_append, MixedShielded.oldOutputCalls,
      point, bind, Option.bind] at ih ⊢
    simp [ih]

def oldSapling (r : OldRow) (k : Hash32) (cs : List Call) : Prop :=
  let s := componentOf r.view
  ∃ balance span binding spends outputs sc oc,
    s.balance = some (balance,span) ∧ s.bindingSig = some binding ∧
    Spends r.view.bytes r.message (s.anchor.map Prod.fst) 0 s.spends s.spendProofs s.spendAuthSigs spends sc ∧
    Outputs r.view.bytes 0 s.outputs s.outputProofs outputs oc ∧
    (Coordinates.group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance).representation = k ∧
    cs = sc ++ oc ++ [⟨.binding,.signature k r.message (binding.extract r.view.bytes)⟩]

private theorem render_append (a b) : render (a ++ b) = render a ++ render b := List.map_append

theorem oldSapling_readback {r k cs} (s : oldSapling r k cs) :
    MixedShielded.checkOldSapling r k (render cs) = true := by
  obtain ⟨b, span, binding, si, oi, sc, oc, bal, sig, spends, outputs, key, rfl⟩ := s
  simp only [MixedShielded.checkOldSapling, bal, sig, render_append, List.append_assoc,
    spends.readback, outputs.readback, key, List.map_append, rendered]
  simp

def oldAction (r : OldRow) (iron : Bool) (k : Hash32) (cs : List Call) : Prop :=
  ∃ c t rows, r.view.region (if iron then .ironwood else .orchard) = some c ∧
    c.tail = some t ∧ c.actions.length = t.actionSigs.length ∧
    0 < c.actions.length ∧ c.actions.length < 65536 ∧ t.flags.toNat < (if iron then 8 else 4) ∧
    MixedShielded.oldActionRows iron t c.actions rows = true ∧
    cs = ⟨.aggregateProof, .proof rows (t.proof.extract r.view.bytes)⟩ ::
      (((c.actions.zip t.actionSigs).zipIdx.map fun ((a, sig), i) =>
        Call.mk (.actionSignature i) (.signature a.rk r.message (sig.extract r.view.bytes))) ++
      [⟨.binding, .signature k r.message (t.bindingSig.extract r.view.bytes)⟩])

theorem oldAction_readback {r iron k cs} (s : oldAction r iron k cs) :
    MixedShielded.checkOldAction r iron k (render cs) = true := by
  obtain ⟨c,t,rows,region,tail,count,pos,bound,flags,points,rfl⟩ := s
  rw [count] at pos bound
  simp [MixedShielded.checkOldAction, region, tail, count, pos, bound, flags, points,
    render, Function.comp_def]

/-- Only source coordinate hints indexed by proof spans are supplied. Their
round trip through the local positional packing must preserve those hints.
The key and all proof/signature arguments come from the original owners. -/
def modernSapling (p : SaplingPlan) (k : Hash32) (cs : List Call) : Prop :=
  ∃ hints : SaplingHints × SaplingHints,
    (∀ s ∈ p.spends, (saplingSpendHint p hints.1 s).isSome = true) ∧
    (∀ o ∈ p.outputs, (saplingOutputHint hints.2 o).isSome = true) ∧
    saplingHints p (render (saplingCalls Coordinates.group p (saplingRepresentation p hints))) = hints ∧
    k = (saplingBindingKey Coordinates.group p (saplingRepresentation p hints)).representation ∧
    cs = saplingCalls Coordinates.group p (saplingRepresentation p hints)

theorem modernSapling_readback {p k cs} (s : modernSapling p k cs) :
    checkSapling k p (render cs) = true := by
  obtain ⟨hints,spends,outputs,roundtrip,rfl,rfl⟩ := s
  simp only [checkSapling, roundtrip, rendered, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨List.all_eq_true.mpr spends,List.all_eq_true.mpr outputs⟩,trivial⟩,rfl⟩

/-- A matrix of source coordinates, in physical Action order. -/
def modernAction (p : ActionPlan) (k : Hash32) (cs : List Call) : Prop :=
  ∃ flags rows, p.source.body.effects.flags = some flags ∧
    Zcash.Transaction.V7.Shielded.Protocol.FlagsShape p.pool flags ∧
    actionRowsValid p flags p.actions rows = true ∧
    p.actions.zipIdx.map (fun (a,i) => (actionAdapterFromRows rows k).row p i a) = rows ∧
    cs = p.callsWith rows k

theorem modernAction_readback {p k cs} (s : modernAction p k cs) :
    checkAction k p (render cs) = true := by
  obtain ⟨flags, rows, atFlags, shape, points, indexed, rfl⟩ := s
  exact checkAction_iff.mpr ⟨flags,rows,atFlags,rfl,shape,points,
    by rw [rendered, ActionPlan.calls, indexed]; rfl⟩

def Layout (j : MixedShielded.Job) (k : Hash32) (cs : List Call) : Prop :=
  match j with
  | .old r .sapling => oldSapling r k cs
  | .old r .orchard => oldAction r false k cs
  | .old r .ironwood => oldAction r true k cs
  | .modern job => match job.bundle with
    | .sapling p => modernSapling p k cs
    | .protocol p => modernAction p k cs

theorem Layout.readback {j k cs} (s : Layout j k cs) :
    MixedShielded.association j (.mk k (render cs)) = true := by
  cases j with
  | old r pool =>
    cases pool with
    | sapling => exact oldSapling_readback s
    | orchard => exact oldAction_readback s
    | ironwood => exact oldAction_readback s
  | modern j =>
    cases h : j.bundle with
    | sapling p =>
      simp only [Layout, MixedShielded.association, Answer.checked, h] at s ⊢
      exact modernSapling_readback s
    | protocol p =>
      simp only [Layout, MixedShielded.association, Answer.checked, h] at s ⊢
      exact modernAction_readback s

end Zcash.Experimental.NU8.Acceptance.SourceArguments

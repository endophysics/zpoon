module

public import Zcash.Runtime.NU8SourceSaplingEquations
public import Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization (Rows SpendSource OutputSource componentOf)

/-- The selected V7 circuit and signature encoding domain. These conditions
are about original owner metadata and exact signature-info spans. -/
structure VariantZero (p : SaplingPlan) : Prop where
  typeId : p.source.owner.key.typeId = 2
  variant : p.source.owner.key.variant = 0
  spend : ∀ s ∈ p.spends, s.auth.site.record.info.extract s.auth.site.owner.authCursor.bytes = ByteArray.mk #[0]
  binding : p.binding.site.record.info.extract p.binding.site.owner.authCursor.bytes = ByteArray.mk #[0]

theorem VariantZero.supported {p} (h : VariantZero p) : RedJubjub.supported p = true := by
  simpa [RedJubjub.supported, RedJubjub.variant0, h.typeId, h.variant, h.binding] using h.spend

private def oldSpends (msg : Zcash.Primitives.Blake2b256.Digest) (ss : List Zcash.Pools.Sapling.WireV5.Spend.View)
    (ps sigs : List Zcash.Encoding.Fields.Span) : List RedJubjub.SpendWire :=
  ss.zipWith (fun s (proof, signature) => ⟨s,proof,signature,msg⟩) (ps.zip sigs)

private theorem oldSpendRows {raw msg anchor i ss ps sigs ins cs}
    (rows : SourceArguments.Spends raw msg anchor i ss ps sigs ins cs) :
    ss.length = ps.length ∧ ss.length = sigs.length ∧
    ∃ xs : List RedJubjub.DecodedSpend,
      Rows (fun s x => SpendSource Coordinates.group anchor s.effect x.val) (oldSpends msg ss ps sigs) xs ∧
      xs.map Subtype.val = ins ∧
      (RedJubjub.spendSteps raw i (oldSpends msg ss ps sigs) xs).map RedJubjub.Step.call = cs := by
  induction rows with
  | nil => exact ⟨rfl,rfl,[],.nil,rfl,rfl⟩
  | cons x _ _ ih =>
    obtain ⟨pl,sl,ys,src,values,calls⟩ := ih
    refine ⟨congrArg (·+1) pl, congrArg (·+1) sl, ⟨x.val,x.property.rk.valid⟩ :: ys,
      .cons x.property src, congrArg (x.val :: ·) values, ?_⟩
    exact congrArg (_ :: _ :: ·) calls

private theorem oldOutputRows {raw i os ps ins cs} (rows : SourceArguments.Outputs raw i os ps ins cs) :
    os.length = ps.length ∧
    Rows (fun o x => OutputSource Coordinates.group o.effect x) (os.zipWith RedJubjub.OutputWire.mk ps) ins ∧
    (RedJubjub.outputSteps raw i (os.zipWith RedJubjub.OutputWire.mk ps) ins).map RedJubjub.Step.call = cs := by
  induction rows with
  | nil => exact ⟨rfl,.nil,rfl⟩
  | cons x _ _ ih => exact ⟨congrArg (·+1) ih.1,.cons x.property ih.2.1,congrArg (_ :: ·) ih.2.2⟩

/-- The old source layout generates the actual selected historical site and
its complete wire vectors, retaining the V5/V6 common message. -/
theorem old_layout {r key calls} (h : SourceArguments.oldSapling r key calls) :
    ∃ site : LocalSaplingCheck.Site, ∃ inputs : RedJubjub.Inputs site.wire,
      LocalSaplingCheck.select (.old r .sapling) = .ok (some site) ∧
      inputs.bindingPoint.representation = key ∧ inputs.steps.map RedJubjub.Step.call = calls := by
  obtain ⟨balance,span,binding,ss,os,sc,oc,hb,hs,sw,ow,keyAt,rfl⟩ := h
  obtain ⟨spLen,sgLen,spends,spSource,spValues,spCalls⟩ := oldSpendRows sw
  obtain ⟨outLen,outSource,outCalls⟩ := oldOutputRows ow
  let s := componentOf r.view
  let w : RedJubjub.Wire := ⟨r.view.bytes,s.anchor.map Prod.fst,balance,
    oldSpends r.message s.spends s.spendProofs s.spendAuthSigs,
    s.outputs.zipWith RedJubjub.OutputWire.mk s.outputProofs,binding,r.message⟩
  let input : RedJubjub.Inputs w := ⟨spends,os,spSource,outSource⟩
  have wire : RedJubjub.oldWire r = some w := by
    simp [RedJubjub.oldWire, hb, hs, spLen, spLen.symm.trans sgLen, outLen, oldSpends, w, s, bind,
      Option.bind, pure, guard]
  have fold : input.bindingPoint.representation = key := by
    simpa [RedJubjub.Inputs.bindingPoint, input, w, ← spValues, List.map_map, Function.comp_def] using keyAt
  refine ⟨.old r.ordinal r.previousOutputs w,input,by simp [LocalSaplingCheck.select,wire],fold,?_⟩
  change input.steps.map RedJubjub.Step.call = _
  simp only [RedJubjub.Inputs.steps, RedJubjub.Inputs.stepsWithBinding, List.map_append,
    List.map_singleton, input, w, s]
  rw [spCalls, outCalls]
  change sc ++ oc ++ [⟨.binding,.signature input.bindingPoint.representation r.message (binding.extract r.view.bytes)⟩] = _
  rw [fold]

private def modernSpend (s : Spend) : RedJubjub.SpendWire :=
  ⟨s.effect,s.proof,s.auth.site.record.signature,s.auth.message⟩

private theorem modernSpendRows {p : SaplingPlan} {rep : SaplingRepresentation} (ss : List Spend) (i : Nat)
    (repr : ∀ s ∈ ss, SpendSource Coordinates.group (saplingSharedAnchor p) s.effect (rep.spend s))
    (owner : ∀ s ∈ ss, s.auth.site.owner = p.source.owner) :
    ∃ xs : List RedJubjub.DecodedSpend,
      Rows (fun s x => SpendSource Coordinates.group (saplingSharedAnchor p) s.effect x.val)
        (ss.map modernSpend) xs ∧ xs.map Subtype.val = ss.map rep.spend ∧
      (RedJubjub.spendSteps p.source.owner.authCursor.bytes i (ss.map modernSpend) xs).map RedJubjub.Step.call =
        (ss.zipIdx i).flatMap (fun (s,j) => [saplingSpendProof p rep j s, saplingSpendSignature rep j s]) := by
  induction ss generalizing i with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons s ss ih =>
    have h := repr s List.mem_cons_self
    obtain ⟨xs,rows,values,calls⟩ := ih (i+1)
      (fun t ht => repr t (List.mem_cons_of_mem _ ht)) (fun t ht => owner t (List.mem_cons_of_mem _ ht))
    refine ⟨⟨rep.spend s,h.rk.valid⟩ :: xs,.cons h rows,congrArg (rep.spend s :: ·) values,?_⟩
    simp [RedJubjub.spendSteps, RedJubjub.spendProof, RedJubjub.spendAuth, modernSpend,
      RedJubjub.Step.call, RedJubjub.Use.call, RedJubjub.Site.callRole, saplingSpendProof,
      saplingSpendSignature, SignedSite.signature, owner s List.mem_cons_self, List.zipIdx_cons, calls]

private def modernOutput (o : Output) : RedJubjub.OutputWire := ⟨o.effect,o.proof⟩

private theorem modernOutputRows {p : SaplingPlan} {rep : SaplingRepresentation} (os : List Output) (i : Nat)
    (repr : ∀ o ∈ os, OutputSource Coordinates.group o.effect (rep.output o)) :
    Rows (fun o x => OutputSource Coordinates.group o.effect x) (os.map modernOutput) (os.map rep.output) ∧
      (RedJubjub.outputSteps p.source.owner.authCursor.bytes i (os.map modernOutput) (os.map rep.output)).map
        RedJubjub.Step.call = (os.zipIdx i).map (fun (o,j) => saplingOutputProof p rep j o) := by
  induction os generalizing i with
  | nil => exact ⟨.nil,rfl⟩
  | cons o os ih =>
    obtain ⟨rows,calls⟩ := ih (i+1) (fun t ht => repr t (List.mem_cons_of_mem _ ht))
    refine ⟨.cons (repr o List.mem_cons_self) rows,?_⟩
    simp [RedJubjub.outputSteps, RedJubjub.outputProof, modernOutput, RedJubjub.Step.call,
      saplingOutputProof, List.zipIdx_cons, calls]

/-- A V7 site uses the per-site messages, proof spans and signature bytes of
its own bundle, not a common transaction digest or a provider's rows. -/
theorem modern_layout {j p key calls} (bundle : j.bundle = .sapling p) (variant : VariantZero p)
    (owners : ∀ s ∈ p.spends, s.auth.site.owner = p.source.owner)
    (bindingOwner : p.binding.site.owner = p.source.owner)
    (h : SourceArguments.modernSapling p key calls) :
    ∃ site : LocalSaplingCheck.Site, ∃ inputs : RedJubjub.Inputs site.wire,
      LocalSaplingCheck.select (.modern j) = .ok (some site) ∧
      inputs.bindingPoint.representation = key ∧ inputs.steps.map RedJubjub.Step.call = calls := by
  obtain ⟨rows,ss,os,_,rfl,rfl⟩ := h
  let rep := saplingRepresentation p rows
  have sRep (s) (member : s ∈ p.spends) :
      SpendSource Coordinates.group (saplingSharedAnchor p) s.effect (rep.spend s) := by
    have present := ss s member
    cases hit : saplingSpendHint p rows.1 s with
    | none => simp [hit] at present
    | some x => simpa [rep,saplingRepresentation,hit] using x.property
  have oRep (o) (member : o ∈ p.outputs) : OutputSource Coordinates.group o.effect (rep.output o) := by
    have present := os o member
    cases hit : saplingOutputHint rows.2 o with
    | none => simp [hit] at present
    | some x => simpa [rep,saplingRepresentation,hit] using x.property
  obtain ⟨spends,spSource,spValues,spCalls⟩ := modernSpendRows (rep := rep) p.spends 0 sRep owners
  obtain ⟨outSource,outCalls⟩ := modernOutputRows (p := p) (rep := rep) p.outputs 0 oRep
  let w := RedJubjub.modernWire p
  let input : RedJubjub.Inputs w := ⟨spends,p.outputs.map rep.output,spSource,outSource⟩
  have fold : input.bindingPoint = saplingBindingKey Coordinates.group p rep := by
    have mapped := congrArg (List.map SpendInputs.cv) spValues
    change Coordinates.group.bindingKey (spends.map (fun x => x.val.cv))
      ((p.outputs.map rep.output).map (·.cv)) p.source.owner.balance = _
    rw [show spends.map (fun x => x.val.cv) = (p.spends.map rep.spend).map (·.cv) from by
      simpa only [List.map_map, Function.comp_def] using mapped]
    simp only [saplingBindingKey, List.map_map, Function.comp_def]
  refine ⟨.v7 j w,input,by simp [LocalSaplingCheck.select,bundle,variant.supported,w],
    congrArg Point.representation fold,?_⟩
  change input.steps.map RedJubjub.Step.call = _
  simp only [RedJubjub.Inputs.steps, RedJubjub.Inputs.stepsWithBinding, List.map_append,
    List.map_singleton, input, w, RedJubjub.modernWire]
  change (RedJubjub.spendSteps _ 0 (p.spends.map modernSpend) spends).map _ ++
    (RedJubjub.outputSteps _ 0 (p.outputs.map modernOutput) (p.outputs.map rep.output)).map _ ++ [_] = _
  rw [spCalls,outCalls]
  change _ ++ _ ++ [Call.mk .binding (.signature input.bindingPoint.representation p.binding.message
    (p.binding.site.record.signature.extract p.source.owner.authCursor.bytes))] = _
  simp [fold, saplingCalls, saplingCallsWithKey, saplingBindingCallWithKey, SignedSite.signature, bindingOwner, rep]

end Zcash.Runtime.NU8SourceSapling

module

public import Zcash.Runtime.NU8SourceSaplingLayout
import all Zcash.Validation.Historical.SaplingOwnership

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded (Call)
open Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Encoding.Fields (Span)

def historicalSpendCalls (raw : ByteArray) (msg : Digest) (i : Nat) (xs : List SpendInputs)
    (proofs sigs : List Span) : List Call :=
  ((xs.zip (proofs.zip sigs)).zipIdx i).flatMap (fun ((x,p,s), n) =>
    [⟨.spendProof n,.proof [x.instanceValues.map encodeBase] (p.extract raw)⟩,
     ⟨.spendSignature n,.signature x.rk.representation msg (s.extract raw)⟩])

def historicalOutputCalls (raw : ByteArray) (i : Nat) (xs : List OutputInputs)
    (proofs : List Span) : List Call :=
  ((xs.zip proofs).zipIdx i).map (fun ((x,p),n) => ⟨.outputProof n,.proof [x.instanceValues.map encodeBase]
    (p.extract raw)⟩)

/-- The historical key folds exactly the selected commitments and the
original signed value balance. This is the Jubjub fold, not the Action one. -/
def historicalKey (spends : List SpendInputs) (outputs : List OutputInputs) (balance : Int) : Hash32 :=
  (Coordinates.group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance).representation

/-- Historical source call schedule. It uses only ordered original proof
and signature spans and the one independently computed V5/V6 digest. -/
def historicalCalls (r : MixedShielded.OldRow) (spends : List SpendInputs) (outputs : List OutputInputs)
    (balance : Int) (binding : Span) : List Call :=
  let s := componentOf r.view
  historicalSpendCalls r.view.bytes r.message 0 spends s.spendProofs s.spendAuthSigs ++
    historicalOutputCalls r.view.bytes 0 outputs s.outputProofs ++
    [⟨.binding,.signature (historicalKey spends outputs balance) r.message (binding.extract r.view.bytes)⟩]

private theorem spend_source {raw msg anchor ss xs} (source : Rows (SpendSource Coordinates.group anchor) ss xs)
    (i : Nat) {proofs signatures} (hp : proofs.length = ss.length) (hs : signatures.length = ss.length) :
    SourceArguments.Spends raw msg anchor i ss proofs signatures xs
      (historicalSpendCalls raw msg i xs proofs signatures) := by
  induction source generalizing i proofs signatures with
  | nil =>
    cases proofs <;> cases signatures <;> simp_all [historicalSpendCalls,SourceArguments.Spends.nil]
  | @cons s x ss xs h tail ih =>
    cases proofs with
    | nil => simp at hp
    | cons proof proofs =>
      cases signatures with
      | nil => simp at hs
      | cons signature signatures =>
        have read := spend_exact h
        have point : spend Coordinates.group anchor s ((x.instanceValues.map encodeBase).map (·.value)) = .ok ⟨x,h⟩ := by
          simpa only [List.map_map,Function.comp_def,encodeBase_value] using read
        exact .cons ⟨x,h⟩ point (ih (i+1) (by simpa using hp) (by simpa using hs))

private theorem output_source {raw os xs} (source : Rows (OutputSource Coordinates.group) os xs)
    (i : Nat) {proofs} (hp : proofs.length = os.length) :
    SourceArguments.Outputs raw i os proofs xs (historicalOutputCalls raw i xs proofs) := by
  induction source generalizing i proofs with
  | nil => cases proofs <;> simp_all [historicalOutputCalls,SourceArguments.Outputs.nil]
  | @cons o x os xs h tail ih =>
    cases proofs with
    | nil => simp at hp
    | cons proof proofs =>
      have point : output Coordinates.group o ((x.instanceValues.map encodeBase).map (·.value)) = .ok ⟨x,h⟩ := by
        simpa only [List.map_map,Function.comp_def,encodeBase_value] using output_exact h
      exact .cons ⟨x,h⟩ point (ih (i+1) (by simpa using hp))

/-- Original V5 and V6 wire grammar provides exact coverage of historical
proof and signature arrays, so the represented rows determine the layout. -/
theorem old_layout_of_source {r spends outputs balance span binding} (wire : r.view.Wire)
    (balanceAt : (componentOf r.view).balance = some (balance,span))
    (bindingAt : (componentOf r.view).bindingSig = some binding)
    (ss : Rows (SpendSource Coordinates.group ((componentOf r.view).anchor.map Prod.fst)) (componentOf r.view).spends spends)
    (os : Rows (OutputSource Coordinates.group) (componentOf r.view).outputs outputs) :
    SourceArguments.oldSapling r (historicalKey spends outputs balance) (historicalCalls r spends outputs balance binding) := by
  obtain ⟨first,_,bundle,_⟩ := transaction_component_wire r.view wire
  have encoded := bundle.materialize_wellFormed
  change (Zcash.Pools.Sapling.WireV5.View.materialize first.bytes (componentOf r.view)).WellFormed at encoded
  have lens : (componentOf r.view).spendProofs.length = (componentOf r.view).spends.length ∧
      (componentOf r.view).spendAuthSigs.length = (componentOf r.view).spends.length ∧
      (componentOf r.view).outputProofs.length = (componentOf r.view).outputs.length := by
    obtain ⟨_,_,_,_,sp,sg,op,_,_,_,_,_⟩ := encoded
    simpa only [Zcash.Pools.Sapling.WireV5.View.materialize,List.length_map] using And.intro sp (And.intro sg op)
  exact ⟨balance,span,binding,spends,outputs,_,_,balanceAt,bindingAt,
    spend_source ss 0 lens.1 lens.2.1,output_source os 0 lens.2.2,rfl,rfl⟩

end Zcash.Runtime.NU8SourceSapling

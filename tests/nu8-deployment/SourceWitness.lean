module
import Tests.NU8Witness.Witness
meta import Tests.NU8Witness.Bytes

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Tests.NU8Witness

-- No input source admission, checker result, answer, parent fidelity or
-- successor hypothesis. Even the starting cache representation is derived.
example {m : Meaning} {build : Authorization.PQ.Build} (calls : Calls m)
    (sap : SaplingTreeValidation.InitialRootAgreement m.pedersen profile)
    (modern : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (refines : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha) :
    ∃ x plan r, ∃ worker : Backend Id,
      Admitted m (scope (state ∅ true) 1 (raw true)) x plan build r ∧ r.old.records ≠ [] ∧
      worker.build = build ∧ ScopedProgress m (scope (state ∅ true) 1 (raw true)) x worker r ∧
      ValidatedSuffix m build (prior ∅) [raw true,raw false] (x.after (state ∅ true)) ∧
      (state ∅ true).height = 499 ∧ (job ∅ true).input.job = 1 ∧
      (x.after (state ∅ true)).height = 500 := by
  obtain ⟨_,_,_,x,p,r,b,_,_,_,_,a,nonempty,same,ran,_,suffix,_⟩ :=
    supplied ∅ calls sap modern refines
  exact ⟨x,p,r,b,a,nonempty,same,ran,suffix,rfl,rfl,rfl⟩

-- Preserve the separate historical consumer with precisely the same inputs.
example {m pr path build} (o : Origin m pr path) (book : Book)
    (cut : embed path.state = prior book) (calls : Calls m)
    (refines : Authorization.PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha) :
    ∃ tip, ValidatedSuffix m build (embed path.state) [raw true,raw false] tip ∧
      Fidelity m tip ∧ tip.height = path.state.height + 2 := by
  obtain ⟨_,tip,_,_,_,_,_,_,_,ran,represented,_,height⟩ := fromOrigin o book cut calls refines
  exact ⟨tip,ran,represented,height⟩

set_option pp.all true
-- Diagnostic cross-check only. These values never participate in a proof.
#eval IO.println ("WITNESS_BYTES " ++ toString ([bytes499,bytes500,rawHash499.val,rawHash500.val,
  firstHash499.val,secondHash499.val,firstHash500.val,secondHash500.val,
  coinId500.val,spendId.val,pairHash.val,pairRoot.val].map (·.data.toList)))
#check @Calls.mk
#check @Authorization.PQ.Refines.mk
#print SaplingTreeValidation.InitialRootAgreement
#print NoteTreeValidation.InitialRootAgreement
#check @Admitted.mk
#check @SourceHistory.Facts.mk
#check @SourceReplies.Quiet.mk
#check @SourceReplies.Base.mk
#check @SourceReplies.Active.mk
#check @Tests.NU8Witness.facts
#check @Tests.NU8Witness.base
#check @Tests.NU8Witness.active
#check @Tests.NU8Witness.supplied
#check @Tests.NU8Witness.fromOrigin
#check @SourceReplies.Source.admitted
#check @SourceReplies.Active.transcript
#check @SourceHistory.Facts.admitted
#check @SourceHistory.active_admitted
#check @Admitted.successor
#check @Admitted.prescription_unique
#check @scoped_complete
#check @admitted_progress
#check @SourceHistory.activation_and_spend
#print axioms Tests.NU8Witness.supplied
#print axioms Tests.NU8Witness.fromOrigin

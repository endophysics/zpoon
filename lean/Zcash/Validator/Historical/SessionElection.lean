import Zcash.Validator.Historical.SessionAlternativesPublish

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Runtime Zcash.Runtime.Historical

/-- The outstanding election belongs to the current session, not to the
caller presenting an installation ticket. -/
def Owner.Elected : Owner → Prop
  | .live _ _ i | .cut _ _ i => ElectionDomain i
  | _ => True

private theorem electionDomain_of_unchanged_run {i j : Index} (domain : ElectionDomain i)
    (run : j.run = i.run) : ElectionDomain j :=
  electionDomain_of_unchanged_book domain (congrArg SelectionProbe.Session.book run)
    (congrArg SelectionProbe.Session.saved run)

private theorem electionDomain_after_check {i j : Index} (domain : ElectionDomain i)
    (saved : j.run.saved = i.run.saved) (generation : j.generation = i.generation + 1)
    (revision : j.revision = i.revision + 1) : ElectionDomain j :=
  electionDomain_of_retired_slot domain saved
    (generation.symm ▸ Nat.le_succ _) (revision.symm ▸ Nat.le_succ _)
    (.inl (generation.symm ▸ Nat.lt_succ_self _))

private theorem electionDomain_after_refusal {i j : Index} {x budget f}
    (domain : ElectionDomain i) (refused : RefusedAt i j x budget f) : ElectionDomain j :=
  electionDomain_after_check domain refused.outstanding refused.generation refused.revision

/-- Every public outcome carries, consumes, or certifies the outstanding
slot. A book change that retains the slot strictly advances a coordinate,
so neither an obsolete nor a current ticket can become a new election. -/
theorem Supply.elected {memory sdk s owner α} {act : IO (Except Error α)} {effect out next t}
    (step : Supply memory sdk s owner act effect) (initial : owner.Elected)
    (result : effect out next t) : next.Elected := by
  cases step with
  | openGenesis_complete =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,empty⟩ := result
    exact electionDomain_of_empty empty
  | receive_earlier =>
    obtain ⟨_,_,_,_,_,_,rfl,reported,_⟩ := result
    exact electionDomain_of_unchanged_run initial reported.run
  | receive_existing | validate_checkAt_guard | validate_duplicate =>
    obtain ⟨_,rfl,reported,_⟩ := result
    exact electionDomain_of_unchanged_run initial reported.run
  | receive_again =>
    obtain ⟨_,_,_,_,_,_,book,rfl,_,_,_,saved,_⟩ := result
    exact electionDomain_of_unchanged_book initial book saved
  | receive_framed =>
    obtain ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,registered⟩ := result
    exact electionDomain_of_retired_slot initial registered.saved
      (registered.generation.symm ▸ Nat.le_refl _) (registered.revision.symm ▸ Nat.le_succ _)
      (.inr (registered.revision.symm ▸ Nat.lt_succ_self _))
  | receive_spool_denied | nominate_spool_denied =>
    obtain ⟨_,rfl,_,denied,_⟩ := result
    exact electionDomain_of_empty denied.saved
  | validate_positive_budget =>
    obtain ⟨_,_,_,rfl,checked⟩ := result
    exact electionDomain_after_check initial checked.saved checked.generation checked.revision
  | validate_tree_job_stop_budget =>
    obtain ⟨_,_,_,rfl,refused⟩ := result
    exact electionDomain_after_refusal initial refused
  | validate_unsupported_deployment | validate_reached_header_budget | validate_refused_source_budget
  | validate_refused_source | validate_reached_header | validate_joinsplit_signature | validate_zero_budget =>
    obtain ⟨_,_,rfl,refused⟩ := result
    exact electionDomain_after_refusal initial refused
  | validate_empty_admission =>
    obtain ⟨_,_,_,rfl,refused⟩ := result
    exact electionDomain_after_refusal initial refused
  | validate_empty_admission_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | validate_reached_header_spool_denied | validate_tree_job_spool_denied
  | validate_unsupported_deployment_spool_denied | validate_zero_budget_spool_denied
  | validate_invalid_budget_spool_denied | validate_late_invalid_spool_denied =>
    obtain ⟨_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | validate_positive_budget_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | validate_no_allowed_spool_denied =>
    obtain ⟨_,_,_,rfl,_,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | validate_joinsplit_proof_budget | validate_no_allowed_budget | validate_no_allowed =>
    obtain ⟨_,_,_,_,rfl,refused⟩ := result
    exact electionDomain_after_refusal initial refused
  | validate_prepared_no_allowed_semantic =>
    obtain ⟨_,_,_,_,rfl,refused,_,_⟩ := result
    exact electionDomain_after_refusal initial refused
  | validate_decision_partition =>
    obtain ⟨_,rfl,⟨_,_,_,_,checked⟩ | ⟨_,_,_,refused,_⟩⟩ := result
    · exact electionDomain_after_check initial checked.saved checked.generation checked.revision
    · exact electionDomain_after_refusal initial refused
  | @validate_reached _ _ _ _ _ _ stage _ _ _ _ _ =>
    obtain ⟨_,rfl,dispatch⟩ := result
    cases stage with
    | none =>
      obtain ⟨_,_,checked⟩ | ⟨_,_,refused,_⟩ := dispatch
      · exact electionDomain_after_check initial checked.saved checked.generation checked.revision
      · exact electionDomain_after_refusal initial refused
    | some _ =>
      obtain ⟨_,_,denied⟩ := dispatch
      exact electionDomain_of_empty denied.noTicket
  | validate_complete =>
    obtain ⟨_,_,_,rfl,validated,_⟩ := result
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,saved,generation,revision,_⟩ := validated
    exact electionDomain_after_check initial saved generation revision
  | validate_spool_denied | validate_invalid_spool_denied =>
    obtain ⟨_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | validate_joinsplit_proof =>
    obtain ⟨_,_,_,_,_,_,rfl,refused⟩ := result
    exact electionDomain_after_refusal initial refused
  | nominate_complete =>
    obtain ⟨_,_,_,_,_,rfl,issued,_⟩ := result
    exact electionDomain_of_nomination issued
  | nominate_refused =>
    obtain ⟨_,_,rfl,_,empty,_⟩ := result
    exact electionDomain_of_empty empty
  | install_required | install_sufficient_allowance | install_complete =>
    obtain ⟨_,_,_,rfl,installed,_⟩ := result
    exact electionDomain_of_empty installed.noTicket
  | install_torn =>
    obtain ⟨_,_,_,rfl,torn,_⟩ := result
    exact electionDomain_of_empty torn.installed.noTicket
  | install_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.noTicket
  | install_decision_denied_with_allowance =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact electionDomain_of_empty denied.withheld.noTicket
  | install_quota_row_denied | install_quota_decision_denied | install_tree_job_interrupted
  | install_reached_interruption | install_interrupted =>
    obtain ⟨_,_,_,rfl,stopped⟩ := result
    exact electionDomain_of_empty stopped.noTicket
  | rewind_complete =>
    obtain ⟨_,_,rfl,_,rewound⟩ := result
    exact electionDomain_of_retired_slot initial rewound.saved
      (rewound.generation.symm ▸ Nat.le_succ _) (rewound.revision.symm ▸ Nat.le_refl _)
      (.inl (rewound.generation.symm ▸ Nat.lt_succ_self _))
  | rewind_refused =>
    obtain ⟨_,_,_,rfl,run,_⟩ := result
    exact electionDomain_of_unchanged_run initial run
  | rewind_spool_denied =>
    obtain ⟨_,_,rfl,_,denied,_⟩ := result
    exact electionDomain_of_empty denied.saved
  | @configure_complete _ _ i _ _ _ =>
    obtain ⟨j,rfl,_,configured⟩ := result
    have generation : j.generation = i.generation := congrArg (·.current.generation) configured.book
    have revision : j.revision = i.revision + 1 := congrArg Selection.Book.revision configured.book
    exact electionDomain_of_retired_slot initial configured.saved
      (generation.symm ▸ Nat.le_refl _) (revision.symm ▸ Nat.le_succ _)
      (.inr (revision.symm ▸ Nat.lt_succ_self _))
  | configure_spool_denied =>
    obtain ⟨_,rfl,_,denied⟩ := result
    exact electionDomain_of_empty denied.saved
  | checkpoint_complete =>
    obtain ⟨_,_,_,_,_,_,rfl,_,_,_,_,empty⟩ := result
    exact electionDomain_of_empty empty
  | _ =>
    -- Unchanged owners, reopening the same index, and spent owners.
    repeat' first | (subst next; first | exact initial | exact True.intro)
                  | obtain ⟨_,result⟩ := result

theorem FramedSupply.elected {memory sdk laws owner inventory s α} {act : IO (Except Error α)}
    {effect out next after t} (step : FramedSupply memory sdk laws inventory s owner act effect)
    (initial : owner.Elected) (result : effect out next after t) : next.Elected := by
  cases step with
  | command _ supply => exact supply.elected initial result.1
  | probe => exact result.2.1.symm ▸ initial

end Zcash.Validator.Historical.Proofs.Session

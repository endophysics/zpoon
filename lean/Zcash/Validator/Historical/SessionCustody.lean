import Zcash.Validator.Historical.SessionElection

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId)
local macro "facade%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)

/-- The active and prefix ranks survive even while the handle is suspended.
Existing tip bounds come from the live or cut registry in `Owns`. -/
def Owner.Custody : Owner → Prop
  | .live _ _ i | .cut _ _ i => RankCoordinates i
  | _ => True

/-- A retired coordinate cannot become current again. Generation is the
major coordinate; registration and configuration advance the minor one. -/
def IssuedBy (generation revision : Nat) (i : Index) : Prop :=
  generation < i.generation ∨ generation = i.generation ∧ revision ≤ i.revision

private theorem IssuedBy.advance {generation revision : Nat} {i j : Index}
    (issued : IssuedBy generation revision i)
    (later : i.generation < j.generation ∨ j.generation = i.generation ∧ i.revision < j.revision) :
    generation < j.generation ∨ generation = j.generation ∧ revision < j.revision := by
  rcases later with h | ⟨eq, h⟩
  · exact .inl (Nat.lt_of_le_of_lt (issued.elim Nat.le_of_lt (fun p => Nat.le_of_eq p.1)) h)
  · rw [eq]
    exact issued.elim Or.inl (fun p => .inr ⟨p.1, p.2.trans_lt h⟩)

/-- A prior token is known not to have been issued at a future coordinate.
The domain alone is an implication and is vacuous for arbitrary stale tokens. -/
structure SubmissionCustody (h : Handle) (i : Index) (x : Submission) : Prop where
  domain : SubmissionDomain h i x
  issued : (historical% Submission.key) x = (historical% Handle.key) h →
    IssuedBy ((historical% Submission.generation) x) ((historical% Submission.revision) x) i

theorem SubmissionCustody.ofDomain {h i x} (issued : SubmissionFresh h i x)
    (domain : SubmissionDomain h i x) : SubmissionCustody h i x :=
  ⟨domain, fun _ => .inr ⟨issued.generation, Nat.le_of_eq issued.revision⟩⟩

theorem SubmissionCustody.ofReceived {h i x path} (received : ReceivedAt h i x path) :
    SubmissionCustody h i x :=
  .ofDomain received.fresh (submissionDomain_of_received received)

theorem SubmissionCustody.ofFirst {memory sdk root h i s x} (issued : SubmissionFresh h i x)
    (first : Selection.first i.book ⟨x.parent,x.source⟩ = some x.rank)
    (live : LiveAt memory sdk root h i s) : SubmissionCustody h i x := by
  refine .ofDomain issued (fun _ _ notice found _ => ?_)
  have choice := first
  unfold Selection.first at choice
  obtain ⟨⟨rank, original⟩, seen, rankEq⟩ := Option.map_eq_some_iff.mp choice
  change rank = x.rank at rankEq
  subst rank
  have ⟨bound, lookup⟩ := live.registry.noticeRanks _ (List.mem_of_find?_eq_some seen)
  have keyBool := List.find?_some seen
  change decide (original.key = (⟨x.parent,x.source⟩ : Selection.Notice).key) = true at keyBool
  have key := of_decide_eq_true keyBool
  have same := Option.some.inj (found.symm.trans lookup)
  cases same
  exact ⟨congrArg Prod.fst key, first, bound⟩

/-- Every delivered receipt, even a duplicate or backdated repeat, has
custody. This is not a claim that the next check passes its raw guards. -/
theorem SubmissionCustody.ofOrigin {memory sdk root h i s x} (origin : ReceiptOrigin h i x)
    (live : LiveAt memory sdk root h i s) : SubmissionCustody h i x := by
  rcases origin with ⟨_, received⟩ | ⟨fresh, first⟩
  · exact .ofReceived received
  · exact .ofFirst fresh first live

/-- A ticket keeps its measurements at the issued book coordinates, even
if another invocation nominates the same book. The slot check remains separate. -/
structure TicketCustody (h : Handle) (i : Index) (token : Ticket) : Prop where
  issued : (historical% Ticket.key) token = (historical% Handle.key) h →
    IssuedBy ((historical% Ticket.generation) token) ((historical% Ticket.revision) token) i
  measured : (historical% Ticket.key) token = (historical% Handle.key) h →
    (historical% Ticket.generation) token = i.generation →
    (historical% Ticket.revision) token = i.revision →
    ∀ winner, Selection.nominate i.book = .ok winner → token.rank = winner.rank →
      token.commonHeight = Selection.cut i.book.current.active winner.path ∧
        token.required = (Selection.replacement i.book winner).length

theorem TicketCustody.domain {h i token} (custody : TicketCustody h i token) : TicketDomain h i token :=
  fun key _ => custody.measured key

theorem TicketCustody.ofNomination {h i token winner} (issued : NominatedAt h i token winner) :
    TicketCustody h i token := by
  refine ⟨fun _ => .inr ⟨issued.generation, Nat.le_of_eq issued.revision⟩, ?_⟩
  intro _ _ _ other chosen _
  cases Except.ok.inj (issued.chosen.symm.trans chosen)
  exact ⟨issued.cut, issued.suffix⟩

theorem SubmissionCustody.foreign {h old i j x} (issued : SubmissionFresh old i x)
    (apart : SeparateOwners h old) : SubmissionCustody h j x :=
  ⟨fun now => (apart (now.owner.symm.trans issued.owner)).elim,
    fun key => (apart (key.symm.trans issued.owner)).elim⟩

theorem TicketCustody.foreign {h old i j token winner} (issued : NominatedAt old i token winner)
    (apart : SeparateOwners h old) : TicketCustody h j token :=
  ⟨fun key => (apart (key.symm.trans issued.owner)).elim,
    fun key => (apart (key.symm.trans issued.owner)).elim⟩

/-- A same-handle step preserves the interpretation of previously issued
capabilities, including the stale interpretation of retired coordinates. -/
structure Preserves (h : Handle) (i j : Index) : Prop where
  retained : ∀ {token}, RetainedDomain h i token → RetainedDomain h j token
  submission : ∀ {x}, SubmissionCustody h i x → SubmissionCustody h j x
  ticket : ∀ {token}, TicketCustody h i token → TicketCustody h j token

theorem Preserves.refl (h : Handle) (i : Index) : Preserves h i i := ⟨id, id, id⟩

def Owner.Preserves : Owner → Owner → Prop
  | .live _ h i, .live _ h' j => h = h' → Session.Preserves h i j
  | _, _ => True

theorem Owner.Preserves.refl (owner : Owner) : owner.Preserves owner := by
  cases owner with
  | live _ h i => exact fun _ => Session.Preserves.refl h i
  | _ => trivial

private theorem Preserves.ofBook {h i j} (book : j.book = i.book) : Preserves h i j := by
  refine ⟨?_, ?_, ?_⟩
  · intro token prior own
    obtain ⟨path, atPath⟩ := prior own
    exact retainedDomain_of_registry atPath (congrArg Selection.Book.tips book) (congrArg Selection.Book.notices book) own
  · intro x prior
    refine ⟨fun fresh => ?_, fun key => ?_⟩
    · have old : SubmissionFresh h i x := ⟨fresh.owner,
        fresh.generation.trans (congrArg (·.current.generation) book),
        fresh.revision.trans (congrArg Selection.Book.revision book)⟩
      simpa only [book] using prior.domain old
    · simpa only [IssuedBy, Index.generation, Index.revision, book] using prior.issued key
  · intro ticket prior
    refine ⟨fun key => ?_, fun key generation revision => ?_⟩
    · simpa only [IssuedBy, Index.generation, Index.revision, book] using prior.issued key
    · simpa only [book] using prior.measured key
        (generation.trans (congrArg (·.current.generation) book))
        (revision.trans (congrArg Selection.Book.revision book))

private theorem Preserves.advanced {h i j}
    (later : i.generation < j.generation ∨ j.generation = i.generation ∧ i.revision < j.revision)
    (retained : ∀ {token path}, RetainedAt h i token path → RetainedAt h j token path) :
    Preserves h i j := by
  refine ⟨fun prior key => ?_, ?_, ?_⟩
  · obtain ⟨path, atPath⟩ := prior key
    exact ⟨path, retained atPath⟩
  · intro x prior
    refine ⟨fun fresh => ?_, fun key => (prior.issued key).advance later |>.imp id (fun p => ⟨p.1, p.2.le⟩)⟩
    rcases (prior.issued fresh.owner).advance later with h | ⟨_, h⟩
    · exact (Nat.ne_of_lt h fresh.generation).elim
    · exact (Nat.ne_of_lt h fresh.revision).elim
  · intro token prior
    refine ⟨fun key => (prior.issued key).advance later |>.imp id (fun p => ⟨p.1, p.2.le⟩),
      fun key generation revision => ?_⟩
    rcases (prior.issued key).advance later with h | ⟨_, h⟩
    · exact (Nat.ne_of_lt h generation).elim
    · exact (Nat.ne_of_lt h revision).elim

private theorem transportRetained {h i j token path} (prior : RetainedAt h i token path)
    (hit : Selection.findTip j.book token.rank = some ⟨token.rank,path⟩)
    (notice : j.book.notices.lookup token.rank = i.book.notices.lookup token.rank) :
    RetainedAt h j token path :=
  (facade% RetainedAt.mk) prior.key hit prior.child prior.source (prior.parent.trans (congrArg _ notice.symm))

private theorem Preserves.unchangedTables {h i j}
    (later : i.generation < j.generation ∨ j.generation = i.generation ∧ i.revision < j.revision)
    (tips : j.book.tips = i.book.tips) (notices : j.book.notices = i.book.notices) : Preserves h i j :=
  .advanced later (fun prior => transportRetained prior (by simpa only [Selection.findTip, tips] using prior.hit)
    (by rw [notices]))

private theorem Preserves.afterRetains {h i j} (kept : Retains i j)
    (generation : i.generation < j.generation) : Preserves h i j :=
  .unchangedTables (.inl generation) kept.tips kept.notices

private theorem Preserves.afterReceive {sdk root h i j parent input x}
    (registry : Registry sdk root i) (received : RegisteredAt i j parent input x)
    (tips : j.book.tips = i.book.tips) : Preserves h i j := by
  apply Preserves.advanced (.inr ⟨received.generation, received.revision.symm ▸ Nat.lt_succ_self _⟩)
  intro token path prior
  refine transportRetained prior (by simpa only [Selection.findTip, tips] using prior.hit) ?_
  have bound := registry.bounded _ (findTip_member prior.hit)
  have old : (token.rank == x.rank) = false := Bool.eq_false_of_not_eq_true fun eq =>
    (Nat.ne_of_lt (Nat.lt_succ_of_le bound)) ((Nat.beq_eq.mp eq).trans received.rank)
  simp only [received.notices, List.lookup_cons, old]

private theorem afterCheck {sdk root h i j x path checkedPath edge}
    (coordinates : RankCoordinates i) (registry : Registry sdk root j)
    (received : ReceivedAt h i x path)
    (tips : j.book.tips = ⟨x.rank,checkedPath⟩ :: i.book.tips)
    (records : checkedPath.records = edge :: path.records)
    (rank : j.rank = i.rank) (active : j.book.current.active = i.book.current.active)
    (notices : j.book.notices = i.book.notices) (generation : j.generation = i.generation + 1) :
    RankCoordinates j ∧ Preserves h i j := by
  have keep (tip : Selection.Tip) (mem : tip ∈ i.book.tips) : tip ∈ j.book.tips :=
    tips.symm ▸ List.mem_cons_of_mem _ mem
  constructor
  · refine ⟨?_, coordinates.prefixes.add registry received.parent tips records⟩
    obtain ⟨oldPath, hit, matched⟩ := coordinates.active
    exact ⟨oldPath, by simpa only [rank] using registry.tipByRank (keep _ (findTip_member hit)), active.symm ▸ matched⟩
  · refine Preserves.advanced (.inl (generation.symm ▸ Nat.lt_succ_self _)) (fun prior => ?_)
    exact transportRetained prior (registry.tipByRank (keep _ (findTip_member prior.hit))) (by rw [notices])

private theorem afterInstall {sdk root h i j winner result}
    (coordinates : RankCoordinates i) (registry : Registry sdk root i)
    (installed : InstalledAt i j winner result)
    (tips : j.book.tips = i.book.tips) (notices : j.book.notices = i.book.notices) :
    RankCoordinates j ∧ Preserves h i j :=
  ⟨coordinates.ofInstalled installed registry tips, .unchangedTables (.inl installed.generation) tips notices⟩

private theorem heldBook {h i j} (coordinates : RankCoordinates i) (book : j.book = i.book)
    (rank : j.rank = i.rank) : RankCoordinates j ∧ Owner.Preserves (.live root h i) (.live root h j) :=
  ⟨coordinates.ofBook book rank, fun _ => Preserves.ofBook book⟩

private theorem heldTables {h i j} (coordinates : RankCoordinates i) (kept : Retains i j)
    (generation : i.generation < j.generation) :
    RankCoordinates j ∧ Owner.Preserves (.live root h i) (.live root h j) :=
  ⟨coordinates.ofRetains kept, fun _ => Preserves.afterRetains kept generation⟩

private theorem heldTablesAfterStep {h i j} (coordinates : RankCoordinates i) (kept : Retains i j)
    (generation : j.generation = i.generation + 1) :
    RankCoordinates j ∧ Owner.Preserves (.live root h i) (.live root h j) :=
  heldTables coordinates kept (generation.symm ▸ Nat.lt_succ_self _)

private theorem sameHandle {h i j root} (kept : RankCoordinates j ∧ Preserves h i j) :
    RankCoordinates j ∧ Owner.Preserves (.live root h i) (.live root h j) :=
  ⟨kept.1, fun _ => kept.2⟩

set_option maxHeartbeats 800000 in
/-- Each actual command effect carries rank interpretation to the resulting
owner. On a surviving handle it also transports all earlier issued tokens.
A fresh handle does not inherit the original handle's key. -/
theorem Supply.custody {memory afterMemory sdk s owner α} {act : IO (Except Error α)} {effect out next t}
    (step : Supply memory sdk s owner act effect) (initial : owner.Custody)
    (before : Owns memory sdk owner s) (result : effect out next t)
    (after : Owns afterMemory sdk next t) : next.Custody ∧ Owner.Preserves owner next := by
  cases step with
  | openGenesis_complete =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,ranks,_⟩ := result
    exact ⟨ranks, trivial⟩
  | receive_earlier =>
    obtain ⟨_,_,_,_,_,_,rfl,reported,_⟩ := result
    exact heldBook initial (congrArg SelectionProbe.Session.book reported.run) reported.rank
  | receive_existing | validate_checkAt_guard | validate_duplicate =>
    obtain ⟨_,rfl,reported,_⟩ := result
    exact heldBook initial (congrArg SelectionProbe.Session.book reported.run) reported.rank
  | receive_again =>
    obtain ⟨_,_,_,_,_,_,book,rfl,_,_,rank,_,_⟩ := result
    exact heldBook initial book rank
  | receive_framed =>
    obtain ⟨_,_,_,_,_,_,rfl,_,_,tips,active,rank,registered⟩ := result
    exact ⟨RankCoordinates.of_same initial tips rank (congrArg Branch.Controller.active active),
      fun _ => Preserves.afterReceive (LiveAt.registry before) registered tips⟩
  | receive_spool_denied | nominate_spool_denied =>
    obtain ⟨_,rfl,_,denied,_⟩ := result
    exact heldTablesAfterStep initial denied.kept denied.generation
  | validate_positive_budget received =>
    obtain ⟨_,_,_,rfl,checked⟩ := result
    obtain ⟨_,_,_,records,_,_,_,_,_,tips,_⟩ := checked.retained
    exact sameHandle (afterCheck initial (LiveAt.registry after) received tips records
      checked.activeRank checked.active checked.notices checked.generation)
  | validate_tree_job_stop_budget =>
    obtain ⟨_,_,_,rfl,refused⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | validate_unsupported_deployment | validate_reached_header_budget | validate_refused_source_budget
  | validate_refused_source | validate_reached_header | validate_joinsplit_signature | validate_zero_budget =>
    obtain ⟨_,_,rfl,refused⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | validate_empty_admission =>
    obtain ⟨_,_,_,rfl,refused⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | validate_empty_admission_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_reached_header_spool_denied | validate_tree_job_spool_denied
  | validate_unsupported_deployment_spool_denied | validate_zero_budget_spool_denied
  | validate_invalid_budget_spool_denied | validate_late_invalid_spool_denied =>
    obtain ⟨_,_,rfl,denied⟩ := result
    exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_positive_budget_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_no_allowed_spool_denied =>
    obtain ⟨_,_,_,rfl,_,denied⟩ := result
    exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_joinsplit_proof_budget | validate_no_allowed_budget | validate_no_allowed =>
    obtain ⟨_,_,_,_,rfl,refused⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | validate_prepared_no_allowed_semantic =>
    obtain ⟨_,_,_,_,rfl,refused,_,_⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | validate_decision_partition received =>
    obtain ⟨_,rfl,⟨_,_,_,_,checked⟩ | ⟨_,_,_,refused,_⟩⟩ := result
    · obtain ⟨_,_,_,records,_,_,_,_,_,tips,_⟩ := checked.retained
      exact sameHandle (afterCheck initial (LiveAt.registry after) received tips records
        checked.activeRank checked.active checked.notices checked.generation)
    · exact heldTablesAfterStep initial refused.retained refused.generation
  | @validate_reached _ _ _ _ _ _ stage received _ _ _ _ =>
    obtain ⟨_,rfl,dispatch⟩ := result
    cases stage with
    | none =>
      obtain ⟨_,_,checked⟩ | ⟨_,_,refused⟩ := dispatch
      · obtain ⟨_,_,_,_,records,tips,_,_,_,_⟩ := checked.original
        exact sameHandle (afterCheck initial (LiveAt.registry after) received tips records
          checked.rank checked.active checked.notices checked.generation)
      · exact heldTablesAfterStep initial refused.1.retained refused.1.generation
    | some _ =>
      obtain ⟨_,_,denied⟩ := dispatch
      exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_complete received =>
    obtain ⟨_,_,_,rfl,validated,rank⟩ := result
    obtain ⟨_,_,_,_,_,_,_,_,_,records,_,_,_,_,_,active,tips,notices,_,_,generation,_,_⟩ := validated
    exact sameHandle (afterCheck initial (LiveAt.registry after) received tips records rank active notices generation)
  | validate_spool_denied | validate_invalid_spool_denied =>
    obtain ⟨_,_,rfl,denied⟩ := result
    exact heldTablesAfterStep initial denied.retained denied.generation
  | validate_joinsplit_proof =>
    obtain ⟨_,_,_,_,_,_,rfl,refused⟩ := result
    exact heldTablesAfterStep initial refused.retained refused.generation
  | nominate_complete =>
    obtain ⟨_,_,_,_,book,rfl,_,_,rank,_,_⟩ := result
    exact heldBook initial book rank
  | nominate_refused =>
    obtain ⟨_,_,rfl,book,_,kept,_⟩ := result
    exact heldBook initial book kept.rank
  | install_required | install_sufficient_allowance | install_complete =>
    obtain ⟨_,_,_,rfl,installed,tips,notices⟩ := result
    exact sameHandle (afterInstall initial (LiveAt.registry before) installed tips notices)
  | install_torn =>
    obtain ⟨_,_,_,rfl,torn,tips,notices⟩ := result
    exact sameHandle (afterInstall initial (LiveAt.registry before) torn.installed tips notices)
  | install_spool_denied =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact heldTables initial denied.retained denied.retired
  | install_decision_denied_with_allowance =>
    obtain ⟨_,_,_,rfl,denied⟩ := result
    exact heldTables initial denied.withheld.retained denied.withheld.retired
  | install_quota_row_denied | install_quota_decision_denied | install_tree_job_interrupted
  | install_reached_interruption =>
    obtain ⟨_,_,_,rfl,stopped⟩ := result
    exact heldTables initial stopped.retained (by rw [stopped.retired]; omega)
  | install_interrupted =>
    obtain ⟨_,_,_,rfl,stopped⟩ := result
    exact heldTables initial stopped.retained stopped.retiredGeneration
  | rewind_complete target =>
    obtain ⟨_,_,rfl,_,rewound⟩ := result
    refine ⟨RankCoordinates.ofRewound initial rewound target (LiveAt.registry before), fun _ => ?_⟩
    exact Preserves.unchangedTables (.inl (rewound.generation.symm ▸ Nat.lt_succ_self _)) rewound.tips rewound.notices
  | rewind_refused =>
    obtain ⟨_,_,_,rfl,run,rank,_⟩ := result
    exact heldBook initial (congrArg SelectionProbe.Session.book run) rank
  | rewind_spool_denied =>
    obtain ⟨_,_,rfl,_,denied,_⟩ := result
    exact heldTablesAfterStep initial denied.kept denied.generation
  | @configure_complete _ _ i _ _ _ =>
    obtain ⟨j,rfl,_,configured⟩ := result
    refine ⟨RankCoordinates.ofConfigured initial configured, fun _ => ?_⟩
    have generation : j.generation = i.generation := congrArg (·.current.generation) configured.book
    exact Preserves.unchangedTables (.inr ⟨generation, configured.revision.symm ▸ Nat.lt_succ_self _⟩)
      (by rw [configured.book,Selection.configure]) (by rw [configured.book,Selection.configure])
  | configure_spool_denied =>
    obtain ⟨_,rfl,_,denied⟩ := result
    exact heldTablesAfterStep initial denied.kept denied.generation
  | checkpoint_complete =>
    obtain ⟨_,_,_,book,rank,_,rfl,_⟩ := result
    exact ⟨RankCoordinates.ofBook initial book rank, trivial⟩
  | openCut_complete =>
    obtain ⟨_,_,rfl,_⟩ := result
    exact ⟨initial, trivial⟩
  | _ =>
    -- Early guards and probes leave the owner unchanged; closing spends it.
    repeat' first | (subst next; first | exact ⟨initial, Owner.Preserves.refl _⟩ | exact ⟨trivial,trivial⟩)
                  | obtain ⟨_,result⟩ := result

/-- Spent probes leave custody untouched. The scoped command case uses the
same registries before and after the physical frame is removed. -/
theorem FramedSupply.custody {memory sdk laws owner inventory s α} {act : IO (Except Error α)}
    {effect out next after t} (step : FramedSupply memory sdk laws inventory s owner act effect)
    (initial : owner.Custody) (before : Owns memory sdk owner s) (framed : inventory.Holds memory s)
    (result : effect out next after t) (owned : Owns memory sdk next t) (_kept : after.Holds memory t) :
    next.Custody ∧ Owner.Preserves owner next := by
  cases step with
  | command working supply =>
    have localOwned : Owns (inventory.scope memory laws) sdk owner s := by
      cases working with
      | start => trivial
      | live => exact LiveAt.inInventory before framed
      | cut => exact CutAt.inInventory before framed
    exact supply.custody initial localOwned result.1 owned
  | probe =>
    obtain ⟨_,rfl,_⟩ := result
    exact ⟨initial, Owner.Preserves.refl _⟩

end Zcash.Validator.Historical.Proofs.Session

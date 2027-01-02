import Zcash.Validator.Historical.OriginalOutcomes

namespace Downstream.HistoricalOutcomes

open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open Zcash.Runtime.Historical.BranchProbe.WorkerReplay
open Session

/-- Use only the handle actually issued. A refused opening ends the program
without a read. No command branch is chosen by a proof argument. -/
def openAndRead (cfg : Config) (raw : ByteArray) : Program (Except Error Retained) :=
  .step (.openGenesis cfg raw) fun
    | .error problem => .done (.error problem)
    | .ok h => .step (.handle h .current) .done

theorem openAndRead_checked {memory sdk laws cfg raw s}
    (host : Environment memory sdk laws s .start [] (.openGenesis cfg raw)) :
    At (openAndRead cfg raw).runIO s (fun a t => ∃ owner ledger,
      owner.Interpreted ∧ Owns memory sdk owner t ∧ ledger.Holds memory t ∧
      FramedTrace memory sdk laws .start [] s (openAndRead cfg raw).runIO a owner ledger t) := by
  have ready : Program.Ready memory sdk laws (fun _ _ _ _ => True) .start [] s (openAndRead cfg raw) := by
    refine .step host ?_
    intro effect derived out owner ledger t _ result _ _ _ _ _
    cases out with
    | error => exact .done True.intro
    | ok h =>
      obtain ⟨root,i,eq,_⟩ := derived.opened result
      exact .step ⟨.inl ⟨root,i,eq⟩,fun _ _ _ => True.intro⟩
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .done True.intro)
  refine (Program.fromGenesis ready).weaken ?_
  rintro _ _ ⟨owner,ledger,_,_,_,_,read,live,kept,trace⟩
  exact ⟨owner,ledger,read,live,kept,trace⟩

open Zcash.Chain.Historical Zcash.Runtime.Historical

/-- Issue one parent and use it twice. Even a failed first receive is
followed by the second call, with neither return selected in advance. -/
def twoReceives (cfg : Config) (raw : ByteArray) (a b : Input) :
    Program (Except Error (Except Error Submission × Except Error Submission)) :=
  .step (.openGenesis cfg raw) fun
    | .error e => .done (.error e)
    | .ok h => .step (.handle h .current) fun
      | .error e => .done (.error e)
      | .ok parent => .step (.handle h (.receive parent a)) fun first =>
        .step (.handle h (.receive parent b)) fun second => .done (.ok (first,second))

def BothIssued : Except Error (Except Error Submission × Except Error Submission) → Owner → Prop
  | .error _, _ => True
  | .ok (first,second), owner =>
    ∃ root h j, owner = .live root h j ∧
      (∀ x, first = .ok x → SubmissionCustody h j x) ∧
      (∀ y, second = .ok y → SubmissionCustody h j y)

theorem twoReceives_checked {memory sdk laws cfg raw s a b}
    (openHost : Environment memory sdk laws s .start [] (.openGenesis cfg raw))
    (media : ∀ (ledger : SpentInventory) t root h i parent input,
      LiveAt memory sdk root h i t → ledger.Holds memory t → RetainedDomain h i parent →
      (input = a ∨ input = b) → ReceiveServices (ledger.scope memory laws) t h i parent input) :
    At (twoReceives cfg raw a b).runIO s (fun out t => ∃ owner ledger,
      BothIssued out owner ∧ owner.Interpreted ∧
      FramedTrace memory sdk laws .start [] s (twoReceives cfg raw a b).runIO out owner ledger t) := by
  have ready : Program.Ready memory sdk laws (fun out owner _ _ => BothIssued out owner)
      .start [] s (twoReceives cfg raw a b) := by
    refine .step openHost ?_
    intro effect derived out owner ledger t _ result _ _ _ _ _
    cases out with
    | error => exact .done True.intro
    | ok h =>
      obtain ⟨root,i,rfl,_⟩ := derived.opened result
      refine .step ⟨.inl ⟨root,i,rfl⟩,fun _ _ _ => True.intro⟩ ?_
      intro _ _ value _ frame u _ _ owned held _ _ currentResult
      obtain ⟨⟨j,rfl,issued⟩,_⟩ := currentResult root i rfl
      cases value with
      | error => exact .done True.intro
      | ok parent =>
        have token := issued parent rfl
        refine .step ⟨.inl ⟨root,j,rfl⟩,?_⟩ ?_
        · intro _ _ eq
          cases eq
          exact ⟨token,media frame u root h j parent a owned held token (.inl rfl)⟩
        intro _ _ first _ frameA v _ _ afterA heldA _ keptA receiptA
        obtain ⟨⟨k,rfl,issuedA⟩,_⟩ := receiptA root j rfl
        have retained := (keptA rfl).retained token
        refine .step ⟨.inl ⟨root,k,rfl⟩,?_⟩ ?_
        · intro _ _ eq
          cases eq
          exact ⟨retained,media frameA v root h k parent b afterA heldA retained (.inr rfl)⟩
        intro _ _ second _ _ _ _ _ afterB _ _ keptB receiptB
        obtain ⟨⟨l,rfl,issuedB⟩,_⟩ := receiptB root k rfl
        exact .done ⟨root,h,l,rfl,
          fun x ok => (keptB rfl).submission (.ofOrigin (issuedA x ok) afterA),
          fun y ok => .ofOrigin (issuedB y ok) afterB⟩
  refine (Program.fromGenesis ready).weaken ?_
  rintro _ _ ⟨owner,ledger,issued,_,_,_,read,_,_,trace⟩
  exact ⟨owner,ledger,issued,read,trace⟩

def retryCommitted (h : Handle) :
    Program (Except Error (Publication × Except Error Publication × Except Error Ticket)) :=
  .step (.handle h .nominate) fun
    | .error e => .done (.error e)
    | .ok ticket => .step (.handle h (.install ticket none)) fun
      | .error e => .done (.error e)
      | .ok publication => .step (.handle h (.install ticket none)) fun retry =>
        .step (.handle h .nominate) fun next => .done (.ok (publication,retry,next))

/-- The caller services two nominations and one publication, not the
same-ticket retry. The new contender is derived from the installed tip.
No assumption supplies the election slot before or after publication. -/
theorem retryCommitted_checked {memory sdk root h i s}
    (live : LiveAt memory sdk root h i s) (ready : SelectionReady i)
    (store : DecisionStorage memory s h i .plan (nominationDecision i))
    (finish : Finalize memory s h i .plan)
    (publish : ∀ j t ticket winner, LiveAt memory sdk root h j t → ∀ chosen : NominatedAt h j ticket winner,
      (∀ registry : Registry sdk root j, PublishHost memory t sdk root h j winner registry chosen.chosen) ∧
        Finalize memory t h j (publicationCommand j winner))
    (again : ∀ j k t winner result, LiveAt memory sdk root h k t → InstalledAt j k winner result →
      Selection.Permitted k.book.limits k.book.current.active k.book.current.active ∧
      DecisionStorage memory t h k .plan (nominationDecision k) ∧ Finalize memory t h k .plan) :
    At (retryCommitted h).runIO s (fun a t => ∃ owner,
      (∃ publication ticket j k winner next tip,
        a = .ok (publication,.error .stale,.ok ticket) ∧ owner = .live root h next ∧
        InstalledAt j k winner publication ∧ NominatedAt h next ticket tip ∧ owner.Elected ∧
        ∀ prior, HandleCall.Environment memory sdk t root h k (.install prior none)) ∧
      Owns memory sdk owner t ∧ Trace memory sdk (.live root h i) s (retryCommitted h).runIO a owner t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  simp only [retryCommitted,Program.runIO,Command.run,HandleCall.run]
  refine .step (.nominate_complete ready store finish) ?_
  rintro _ _ v _ ⟨prior,j,winner,rfl,_,rfl,chosen,_⟩ atJ
  obtain ⟨services,cleanup⟩ := publish j v prior winner atJ chosen
  refine .step (.install_complete chosen services cleanup) ?_
  rintro _ _ _ _ ⟨publication,k,rfl,rfl,installed,tips,_⟩ _
  refine .step (.install_stale_without_nomination installed.noTicket prior none) ?_
  rintro _ _ u _ ⟨rfl,rfl⟩ atK
  obtain ⟨permitted,record,finalize⟩ := again j k u winner publication atK installed
  have candidate := (installed.activeRank (LiveAt.registry atJ) tips).ready permitted
  refine .step (.nominate_complete candidate record finalize) ?_
  rintro _ _ _ _ ⟨ticket,next,tip,rfl,_,rfl,issued,_⟩ _
  exact .done ⟨publication,ticket,j,k,winner,next,tip,rfl,rfl,installed,issued,
    electionDomain_of_nomination issued,fun _ => InstallServices.no_saved_ticket installed.noTicket⟩

def retryReceive (h : Handle) (parent : Retained) (large normal : Input) :
    Program (Except Error Submission × Except Error Submission) :=
  .step (.handle h (.receive parent large)) fun first =>
    .step (.handle h (.receive parent normal)) fun second => .done (first,second)

/-- Only the later, framed command needs a row or finalization service. -/
theorem retryReceive_checked {memory sdk root h i s parent path large normal}
    (live : LiveAt memory sdk root h i s) (issued : RetainedAt h i parent path)
    (size : Zcash.Types.maxBlockBytes < large.raw.size) (framed : Framed normal)
    (clock : normal.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank normal)
    (service : ∀ t, LiveAt memory sdk root h i t →
      DecisionStorage memory t h i (.receive ⟨parent.rank,normal⟩ wireRefusal)
        (receiveDecision i parent.rank normal) ∧
      Finalize memory t h i (.receive ⟨parent.rank,normal⟩ wireRefusal)) :
    HandleCall.Environment memory sdk s root h i (.receive parent large) ∧
    At (retryReceive h parent large normal).runIO s (fun a t => ∃ owner,
      (∃ submitted j, a = (.error (.malformed .caller "block bytes"),.ok submitted) ∧
        owner = .live root h j ∧ submitted.source = normal ∧ ReceivedAt h j submitted path) ∧
      Owns memory sdk owner t ∧
        Trace memory sdk (.live root h i) s (retryReceive h parent large normal).runIO a owner t) := by
  refine ⟨⟨retainedDomain_of_issued issued,ReceiveServices.oversize size⟩,?_⟩
  refine Session.Ready.run (owner := .live root h i) ?_ live
  simp only [retryReceive,Program.runIO,Command.run,HandleCall.run]
  refine .step (.receive_oversize issued size) ?_
  rintro _ _ t _ ⟨rfl,rfl⟩ current
  obtain ⟨storage,finish⟩ := service t current
  refine .step (.receive_framed issued framed clock fresh storage finish) ?_
  rintro _ _ _ _ ⟨submitted,j,rfl,source,_,_,rfl,received,_⟩ _
  exact .done ⟨submitted,j,rfl,rfl,source,received⟩

/-- An accepted side branch supplies the next parent without changing the
input to the interpretation proof to match a later candidate. -/
theorem checkedSideParent {memory sdk root h i s x path era commitments r t}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (host : OriginalDecisionHost memory s h i x path) (finish : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.ok r) t) :
    r.parent = some x.parent ∧ r.source = some x.source ∧ Valid sdk path.state x.source r.state ∧
      ∀ next, ParentRead r.state next := by
  obtain ⟨_,_,ran,_,_,_,_,result⟩ := validate_reachable_decision live received origin original host finish
  rw [actual] at ran
  cases ran
  obtain ⟨token,valid,read⟩ := result r rfl
  exact ⟨token.parent,token.source,valid,read⟩

/-- The caller does not pick a failed component or supply an execution of
Script. The exact reported cause and retained registry are read from IO. -/
theorem invalid_keeps_parents {memory sdk root h i s x path era commitments}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (support : OriginalSupport path.state x.source) (service : OriginalServices memory s h i x path)
    (finish : Finalize memory s h i (checkCommand x))
    (invalid : ¬ ∃ child, Valid sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f, out = .error (.rejected f) ∧
      LiveAt memory sdk root h j t ∧ RegistryRead j ∧ j.book.tips = i.book.tips ∧
      j.state = i.state ∧ j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) := by
  refine (validate_original_no_allowed live received origin original support service finish invalid).weaken ?_
  rintro _ _ ⟨j,f,rejected,stillLive,read,refused,_⟩
  exact ⟨j,f,rejected,stillLive,read,refused.retained.tips,
    congrArg Zcash.Chain.Historical.Branch.Path.state refused.retained.active,refused.generation,refused.revision⟩

/-- An observed rejection needs neither a successful worker nor a service
promise for other branches. A late failure is attached to one original
prepared occurrence and its actual stage, not to an arbitrary bad site. -/
theorem refusedCause {memory sdk root h i s x path era commitments f t}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (fields : OriginalActionFields path.state x.source) (host : OriginalDecisionHost memory s h i x path)
    (finish : Finalize memory s h i (checkCommand x)) (actual : validate h x 1 s = .ok (.error (.rejected f)) t) :
    (∃ reason, f = .prepare reason ∧
      Zcash.Runtime.Historical.BranchProbe.LocalSource.PreparationFault path.state x.source commitments reason) ∨
    ∃ scope stage,
      Zcash.Runtime.Historical.BranchProbe.LocalSource.Preparation path.state x.source scope ∧
      PreparedIndexedFailure sdk i.provider path.state x.source scope stage f := by
  obtain ⟨_,_,_,_,_,_,_,cause⟩ :=
    validate_original_observed_rejection live received origin original fields host finish actual
  rcases cause with ⟨reason,eq,_,fault,_⟩ | ⟨scope,stage,prep,_,failed⟩
  · exact .inl ⟨reason,eq,fault⟩
  · exact .inr ⟨scope,stage,prep,failed⟩

open Zcash.Validation.Historical Zcash.Runtime.Historical.BranchProbe.LocalSource

/-- The public tag is shared. A duplicate in the transaction violates its
own pool uniqueness rule. Otherwise that rule passed, and the original
occurrence conflicts with the fold reached from the earlier transactions.
No authorization or later receipt is needed to tell the two cases apart. -/
theorem duplicateOrigin {parent era time reached tx}
    (failure : OrdinaryPreparationFault parent era time reached tx .duplicateNullifier) :
    ¬SourceNullifierDomain era tx ∨
      SourceNullifierDomain era tx ∧
        ∀ after, ¬SourceOrdinaryStep parent (parent.height + 1) tx reached after := by
  cases failure with
  | transaction localFailure =>
    exact .inl (TransactionNullifierFault.not_source localFailure.duplicateNullifier)
  | contextual admitted conflict =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,unique,_⟩ := admitted
    refine .inr ⟨unique,?_⟩
    intro after step
    cases conflict with
    | spend issue => obtain ⟨_,_,_,_,_,_,_,why⟩ := issue; cases why
    | sproutNullifier repeated => exact repeated.notFresh step.sproutFresh
    | saplingNullifier repeated => exact repeated.notFresh step.saplingFresh
    | orchardNullifier repeated => cases repeated with
      | duplicate hit => exact hit.notFresh step.orchardFresh
    | ironwoodNullifier repeated => cases repeated with
      | duplicate hit => exact hit.notFresh step.ironwoodFresh

end Downstream.HistoricalOutcomes

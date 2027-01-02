import Zcash.Validator.Historical.Canonical

namespace Downstream.HistoricalValidator

open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open Zcash.Chain.Historical
open Zcash.Chain.Historical.Branch (Path)
open Zcash.Validation.Historical
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe.WorkerReplay

/-- The caller supplies only the deployment policy and original bytes. A
publication can report an installed decision even if output was interrupted. -/
private def advance (h : Handle) (raw : ByteArray) (receivedAt : Nat) : ExceptT Error IO Publication := do
  let parent ← ExceptT.mk (current h)
  let occurrence ← ExceptT.mk (receive h parent ⟨raw, receivedAt⟩)
  let _ ← ExceptT.mk (validate h occurrence)
  let choice ← ExceptT.mk (nominate h)
  ExceptT.mk (install h choice)

def fromGenesis (config : Config) (genesis raw : ByteArray) (receivedAt : Nat) : IO (Except Error Publication) := do
  match ← openGenesis config genesis with
  | .error e => return .error e
  | .ok h =>
    try (advance h raw receivedAt).run
    finally discard (close h)

private def checkOriginal (h : Handle) (parent : Retained) (input : Input) : IO (Except Error Retained) := do
  match ← receive h parent input with
  | .error e => return .error e
  | .ok submitted => validate h submitted

/-- Only services for the actual received submission are needed: the typed
bridge constructs all private checker and retained-selection evidence. -/
def CheckSupply (memory : Memory) (sdk : Deployment) (root : State) (h : Handle)
    (path : Path) (input : Input) (child : State) : Prop :=
  ∀ (x : Submission) j u, x.source = input → LiveAt memory sdk root h j u → ReceivedAt h j x path →
    ∀ source : Valid sdk path.state x.source child,
      CheckHost memory u sdk h j x path child source ∧ Finalize memory u h j (checkCommand x)

/-- A nonempty original Sprout occurrence is checked on the actual public
submission, and the returned contender carries its checked source successor. -/
theorem checkOriginal_complete {memory sdk root h i s parent path input child}
    (live : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (edge : Valid sdk path.state input child) (original : HasOriginalPhgr path.state input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank input)
    (receiveStorage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (cleanup : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (validation : CheckSupply memory sdk root h path input child) :
    At (checkOriginal h parent input) s (fun out t => ∃ r j,
      out = .ok r ∧ r.state = child ∧ r.source = some input ∧
      LiveAt memory sdk root h j t ∧ CheckedOriginalPhgr j path.state input) := by
  unfold checkOriginal
  apply (receive_complete live parentAt edge clock fresh receiveStorage cleanup).bind
  rintro _ u ⟨submitted,j,rfl,bytes,_,_,ready,received⟩
  have source : Valid sdk path.state submitted.source child := bytes.symm ▸ edge
  have occurrence : HasOriginalPhgr path.state submitted.source := bytes.symm ▸ original
  obtain ⟨host,finish⟩ := validation submitted j u bytes ready received source
  refine (validate_phgr ready received source occurrence host finish).weaken ?_
  rintro _ _ ⟨r,k,returned,⟨_,_,_,_,raw,state,_,after,_⟩,verified⟩
  exact ⟨r,k,returned,state,raw.trans (congrArg some bytes),after,bytes ▸ verified⟩

private def atRank (h : Handle) (rank : Nat) (input : Input) : IO (Except Error Retained) := do
  match ← retained h rank with
  | .error e => return .error e
  | .ok parent => checkOriginal h parent input

/-- Works on a newly opened handle or a reopened cut: reacquire the parent
by rank instead of smuggling the old handle's retained capability across. -/
theorem atRank_complete {memory sdk root h i s rank path input child}
    (live : LiveAt memory sdk root h i s)
    (represented : Selection.findTip i.book rank = some ⟨rank,path⟩)
    (edge : Valid sdk path.state input child) (original : HasOriginalPhgr path.state input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh rank input)
    (receiveStorage : ∀ u, LiveAt memory sdk root h i u → DecisionStorage memory u h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input))
    (cleanup : ∀ u, LiveAt memory sdk root h i u → Finalize memory u h i (.receive ⟨rank,input⟩ wireRefusal))
    (validation : CheckSupply memory sdk root h path input child) :
    At (atRank h rank input) s (fun out t => ∃ r j,
      out = .ok r ∧ r.state = child ∧ r.source = some input ∧
      LiveAt memory sdk root h j t ∧ CheckedOriginalPhgr j path.state input) := by
  unfold atRank
  apply (retained_complete live represented).bind
  rintro _ u ⟨parent,rfl,parentRank,parentAt,ready⟩
  exact checkOriginal_complete ready parentAt edge original clock (parentRank.symm ▸ fresh)
    (parentRank.symm ▸ receiveStorage u ready) (parentRank.symm ▸ cleanup u ready) validation

/-- Even without assumptions about later reads, valid startup returns a
handle, never a deployment refusal or a caught IO exception. -/
example {sdk} {cfg : Config} {raw : ByteArray} (original : Opening sdk cfg.profile raw)
    (localMode : cfg.execution = .local sdk) (s : World) :
    ∃ h t, openGenesis cfg raw s = .ok (.ok h) t := by
  obtain ⟨_,t,ran,h,rfl⟩ := openGenesis_returns original localMode s
  exact ⟨h,t,ran⟩

private def firstOriginal (cfg : Config) (genesis : ByteArray) (input : Input) : IO (Except Error (Handle × Retained)) := do
  match ← openGenesis cfg genesis with
  | .error e => return .error e
  | .ok h => return (← atRank h 0 input).map (h, ·)

/-- Open from original genesis and check a first successor. Nonempty PHGR
work is covered separately at the parent where it occurs. -/
theorem firstOriginal_complete {memory : Memory} {sdk} {cfg : Config} {genesis} {input : Input} {child s}
    (genesisSource : Opening sdk cfg.profile genesis) (execution : cfg.execution = .local sdk)
    (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, BranchProbe.RawLocalOpening.Opened refs BranchProbe.RawLocalOpening.canonicalKeys sdk cfg.profile genesis p root t →
      ReadyToOpen memory cfg p root t)
    (source : ∀ root, LocalHeader.GenesisSource cfg.profile genesis root → Valid sdk root input child)
    (clock : input.receivedAt < 2 ^ 64)
    (services : ∀ h i root t, LiveAt memory sdk root h i t →
      (∀ u, LiveAt memory sdk root h i u → DecisionStorage memory u h i (.receive ⟨0,input⟩ wireRefusal) (receiveDecision i 0 input)) ∧
      (∀ u, LiveAt memory sdk root h i u → Finalize memory u h i (.receive ⟨0,input⟩ wireRefusal)) ∧ CheckSupply memory sdk root h ⟨root,[]⟩ input child) :
    At (firstOriginal cfg genesis input) s (fun out t => ∃ h r j root,
      out = .ok (h,r) ∧ LocalHeader.GenesisSource cfg.profile genesis root ∧
      r.state = child ∧ r.source = some input ∧ LiveAt memory sdk root h j t) := by
  unfold firstOriginal
  apply (openGenesis_canonical genesisSource execution refs physical allocation).bind
  rintro _ u ⟨h,i,root,rfl,_,_,_,opened,_,represented,fresh,_,_,live⟩
  obtain ⟨wire,cleanup,spool⟩ := services h i root u live
  have edge := source root opened
  have checked : At (atRank h 0 input) u (fun out t => ∃ r k,
      out = .ok r ∧ r.state = child ∧ r.source = some input ∧ LiveAt memory sdk root h k t) := by
    unfold atRank
    apply (retained_complete live represented).bind
    rintro _ v ⟨parent,rfl,parentRank,parentAt,ready⟩
    unfold checkOriginal
    apply (receive_complete ready parentAt edge clock (parentRank.symm ▸ fresh input)
      (parentRank.symm ▸ wire v ready) (parentRank.symm ▸ cleanup v ready)).bind
    rintro _ w ⟨submitted,j,rfl,bytes,_,_,before,received⟩
    have valid : Valid sdk root submitted.source child := bytes.symm ▸ edge
    obtain ⟨host,finish⟩ := spool submitted j w bytes before received valid
    refine (validate_complete before received valid host finish).weaken ?_
    rintro _ _ ⟨r,k,rfl,_,_,_,_,raw,state,_,after,_⟩
    exact ⟨r,k,rfl,state,raw.trans (congrArg some bytes),after⟩
  apply checked.bind
  rintro _ _ ⟨r,k,rfl,state,raw,after⟩
  exact At.pure ⟨h,r,k,root,rfl,opened,state,raw,after⟩

private def openThenNominate (cfg : Config) (genesis : ByteArray) : IO (Except Error (Handle × Ticket)) := do
  match ← openGenesis cfg genesis with
  | .error e => return .error e
  | .ok h => return (← nominate h).map (h, ·)

/-- With the same genesis and no prefix pruned, research mode can nominate
the incumbent; a missing required anchor rejects nomination with no winner.
The only service after opening is the ordinary nomination row and cleanup. -/
theorem openingPolicy_then_nominate {memory : Memory} {sdk cfg genesis s}
    (genesisSource : Opening sdk cfg.profile genesis) (execution : cfg.execution = .local sdk)
    (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, BranchProbe.RawLocalOpening.Opened refs BranchProbe.RawLocalOpening.canonicalKeys
      sdk cfg.profile genesis p root t → ReadyToOpen memory cfg p root t)
    (anchor : cfg.limits.anchor = .research ∨ cfg.limits.anchor = .missing)
    (floor : cfg.limits.retainedFrom = 0)
    (services : ∀ h i root t, LiveAt memory sdk root h i t →
      DecisionStorage memory t h i .plan (nominationDecision i) ∧ Finalize memory t h i .plan) :
    At (openThenNominate cfg genesis) s (fun out t => ∃ final,
      (∃ h j root, final = Session.Owner.live root h j ∧ j.book.limits = cfg.limits ∧
        LocalHeader.GenesisSource cfg.profile genesis root ∧
        ((cfg.limits.anchor = .research ∧ ∃ ticket winner, out = .ok (h,ticket) ∧ NominatedAt h j ticket winner) ∨
         (cfg.limits.anchor = .missing ∧ out = .error (.selection .noWinner) ∧ j.run.saved = none))) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk .start s (openThenNominate cfg genesis) out final t) := by
  refine Session.Ready.run (owner := .start) ?_ trivial
  unfold openThenNominate
  refine .step (Session.Supply.openGenesis_canonical genesisSource execution refs physical allocation) ?_
  rintro _ _ u _ ⟨h,i,root,rfl,_,_,_,opened,_,_,_,_,limits,rfl,ranks,_⟩ live
  obtain ⟨storage,finish⟩ := services h i root u live
  rcases anchor with research | missing
  · have ready := ranks.active.researchReady (limits.symm ▸ research)
      (by rw [limits, floor]; exact Nat.zero_le _)
    refine .step (.nominate_complete ready storage finish) ?_
    rintro _ _ _ _ ⟨ticket,j,winner,rfl,book,rfl,picked,_,_,_,_⟩ _
    exact .done ⟨h,j,root,rfl,(congrArg Selection.Book.limits book).trans limits,
      opened,.inl ⟨research,ticket,winner,rfl,picked⟩⟩
  · have refused := nominationPlan_missing (i := i) (limits.symm ▸ missing)
    refine .step (.nominate_refused refused storage finish) ?_
    rintro _ _ _ _ ⟨j,rfl,rfl,book,none,_,_⟩ _
    exact .done ⟨h,j,root,rfl,(congrArg Selection.Book.limits book).trans limits,
      opened,.inr ⟨missing,rfl,none⟩⟩

private def validateThenCurrent (h : Handle) (x : Submission) : IO (Except Error (Retained × Retained)) := do
  match ← validate h x with
  | .error e => return .error e
  | .ok candidate => return (← current h).map (candidate, ·)

/-- A successful decision retains the candidate without installing it. The
actual `current` return is still a usable parent, without a second lookup
or a caller-supplied equality about the active rank. -/
theorem decisionPartition_then_current {memory sdk root h i s x path era commitments}
    (live : LiveAt memory sdk root h i s) (ranks : RankCoordinates i)
    (received : ReceivedAt h i x path)
    (domain : BranchProbe.LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : Valid sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validateThenCurrent h x) s (fun out t => ∃ final,
      (∃ j, final = Session.Owner.live root h j ∧
        ((∃ child candidate incumbent activePath, out = .ok (candidate,incumbent) ∧
           BudgetValidatedAt sdk h i j x path child 1 candidate ∧ incumbent.rank = i.rank ∧
           RetainedAt h j incumbent activePath ∧ Selection.Matches j.book.current.active activePath) ∨
         (¬ ∃ child, Valid sdk path.state x.source child) ∧
           ∃ f, out = .error (checkError 1 f) ∧ RefusedAt i j x 1 f ∧
             ReachedDecisionFailure sdk i.provider path.state x.source commitments f)) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (validateThenCurrent h x) out final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold validateThenCurrent
  refine .step (.validate_decision_partition received domain parent host positive finalize) ?_
  rintro _ _ _ _ ⟨j,rfl,⟨child,candidate,rfl,checked,budget⟩ | ⟨no,f,rfl,refused,reached⟩⟩ _
  · have nextRanks := ranks.ofValidated received checked budget.activeRank
    refine .step .current_complete ?_
    rintro _ _ _ _ ⟨incumbent,rfl,here,rfl⟩ after
    obtain ⟨activePath,known,matched⟩ := here.atActiveRank after nextRanks.active
    exact .done ⟨j,rfl,.inl ⟨child,candidate,incumbent,activePath,rfl,budget,
      here.rank.trans budget.activeRank,known,matched⟩⟩
  · exact .done ⟨j,rfl,.inr ⟨no,f,rfl,refused,reached⟩⟩

private def publishAndResume (h : Handle) : IO (Except Error (Publication × Handle)) := do
  match ← nominate h with
  | .error e => return .error e
  | .ok ticket =>
    match ← install h ticket with
    | .error e => return .error e
    | .ok installed =>
      match installed.refusal with
      | some e => return .error e
      | none =>
        match ← checkpoint h with
        | .error e => return .error e
        | .ok cut => return (← openCut cut).map (installed, ·)

/-- The proof follows public nomination and installation, then transports
all ranks and evidence into the new handle. The next `atRank_complete`
uses this returned index without supplying any reconstructed cut or book. -/
theorem publishAndResume_complete {memory sdk root h i s}
    (live : LiveAt memory sdk root h i s) (policy : SelectionReady i)
    (nominationStorage : DecisionStorage memory s h i .plan (nominationDecision i))
    (nominationCleanup : Finalize memory s h i .plan)
    (service : ∀ ticket j winner t (ready : LiveAt memory sdk root h j t) (picked : NominatedAt h j ticket winner),
      PublishHost memory t sdk root h j winner ready.registry picked.chosen ∧
      Finalize memory t h j (publicationCommand j winner)) :
    At (publishAndResume h) s (fun out t =>
      ∃ (pub : Publication) (reopened : Handle) (j installed nominated : Index) (winner : Selection.Tip),
      out = .ok (pub,reopened) ∧ LiveAt memory sdk root reopened j t ∧
      j.book = installed.book ∧ j.rank = pub.installed.rank ∧ InstalledAt nominated installed winner pub) := by
  unfold publishAndResume
  apply (nominate_complete live policy nominationStorage nominationCleanup).bind
  rintro _ u ⟨ticket,j,winner,rfl,_,ready,picked,_⟩
  obtain ⟨host,cleanup⟩ := service ticket j winner u ready picked
  apply (install_complete ready picked host cleanup).bind
  rintro _ v ⟨result,k,rfl,after,installed,_,_⟩
  simp only [installed.refusal]
  apply (checkpoint_complete after).bind
  rintro _ w ⟨cut,l,rfl,book,rank,_,cutAt,_,_,_,_⟩
  apply (openCut_complete cutAt).bind
  rintro _ _ ⟨h',rfl,resumed,_,_⟩
  exact At.pure ⟨result,h',l,k,j,winner,rfl,resumed,book,
    rank.trans (installed.indexRank.trans installed.installedRank.symm),installed⟩

private def resumeOriginal (cut : CheckedCut) (rank : Nat) (input : Input) : IO (Except Error (Handle × Retained)) := do
  match ← openCut cut with
  | .error e => return .error e
  | .ok h => return (← atRank h rank input).map (h, ·)

/-- A later original block can be checked against any still-represented
rank after reopening, including a retained side tip or an ancestor. -/
theorem resumeOriginal_complete {memory sdk root cut i s rank path input child}
    (cutAt : CutAt memory sdk root cut i s)
    (represented : Selection.findTip i.book rank = some ⟨rank,path⟩)
    (edge : Valid sdk path.state input child) (original : HasOriginalPhgr path.state input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh rank input)
    (services : ∀ h t, LiveAt memory sdk root h i t →
      (∀ u, LiveAt memory sdk root h i u → DecisionStorage memory u h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input)) ∧
      (∀ u, LiveAt memory sdk root h i u → Finalize memory u h i (.receive ⟨rank,input⟩ wireRefusal)) ∧ CheckSupply memory sdk root h path input child) :
    At (resumeOriginal cut rank input) s (fun out t => ∃ h r j,
      out = .ok (h,r) ∧ r.state = child ∧ r.source = some input ∧
      LiveAt memory sdk root h j t ∧ CheckedOriginalPhgr j path.state input) := by
  unfold resumeOriginal
  apply (openCut_complete cutAt).bind
  rintro _ u ⟨h,rfl,live,_,_⟩
  obtain ⟨wire,cleanup,spool⟩ := services h u live
  apply (atRank_complete live represented edge original clock fresh wire cleanup spool).bind
  rintro _ _ ⟨r,j,rfl,state,bytes,after,proof⟩
  exact At.pure ⟨h,r,j,rfl,state,bytes,after,proof⟩

/-- The invalid original has its own source judgment under the currently
selected provider. The source certificate need not supply a valid child. -/
structure RejectSupply (memory : Memory) (sdk : Deployment) (root : State) (h : Handle)
    (i : Index) (rank : Nat) (input : Input) (path : Path)
    (cause : Zcash.Chain.Historical.Branch.Failure) : Prop where
  represented : Selection.findTip i.book rank = some ⟨rank,path⟩
  framed : Framed input
  clock : input.receivedAt < 2 ^ 64
  source : RefusedSource sdk i.provider path.state input cause
  fresh : i.fresh rank input
  receiveStorage : ∀ u, LiveAt memory sdk root h i u → DecisionStorage memory u h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input)
  receiveCleanup : ∀ u, LiveAt memory sdk root h i u → Finalize memory u h i (.receive ⟨rank,input⟩ wireRefusal)
  physical : ∀ x j u, x.source = input → LiveAt memory sdk root h j u → ReceivedAt h j x path →
    RefusedSource.Support memory u h j x path sdk cause ∧ Finalize memory u h j (checkCommand x)

theorem checkRetained_invalid {memory sdk root h i s rank input path cause}
    (live : LiveAt memory sdk root h i s) (supply : RejectSupply memory sdk root h i rank input path cause) :
    At (checkRetained h rank input) s (fun out t => ∃ j accepted x,
      out = .error (.rejected cause) ∧ x.parent = rank ∧ x.source = input ∧
      LiveAt memory sdk root h j t ∧ RefusedAt accepted j x 1 cause) := by
  unfold checkRetained
  apply (retained_complete live supply.represented).bind
  rintro _ u ⟨parent,rfl,parentRank,parentAt,ready⟩
  apply (receive_framed ready parentAt supply.framed supply.clock (parentRank.symm ▸ supply.fresh)
    (parentRank.symm ▸ supply.receiveStorage u ready) (parentRank.symm ▸ supply.receiveCleanup u ready)).bind
  rintro _ v ⟨x,accepted,rfl,original,fromParent,_,before,received,provider,_,_⟩
  have originalFailure : RefusedSource sdk accepted.provider path.state x.source cause :=
    provider.symm ▸ original.symm ▸ supply.source
  obtain ⟨host,cleanup⟩ := supply.physical x accepted v original before received
  refine (validate_refused_source before received originalFailure host cleanup).weaken ?_
  rintro _ _ ⟨j,result,after,refused⟩
  exact ⟨j,accepted,x,result,fromParent.trans parentRank,original,after,refused⟩

private def prefixRefuseContinue (h : Handle) (earlier : List (Nat × Input)) (bad good : Nat × Input) :
    IO (Except Error (List Retained × Except Error Retained × Retained)) := do
  match ← checkPrefix h earlier with
  | .error e => return .error e
  | .ok contenders =>
    let attempted ← checkRetained h bad.1 bad.2
    return (← checkRetained h good.1 good.2).map (fun r => (contenders,attempted,r))

/-- The eventual healthy check starts at the same handle and the exact
generation, retained book and world left by a source-derived late failure.
It reacquires its parent and submits fresh bytes rather than reusing a
spent submission. The prefix may include checked side contenders. -/
theorem prefixRefuseContinue_complete {memory sdk root h i s earlier bad good cause}
    (live : LiveAt memory sdk root h i s) (prefixSupply : PrefixSupply memory sdk root h earlier i s)
    (refusal : ∀ checked rs u, LiveAt memory sdk root h checked u →
      CheckedPrefix memory sdk root h i earlier rs checked →
      ∃ path, RejectSupply memory sdk root h checked bad.1 bad.2 path cause)
    (resume : ∀ accepted after x t, x.parent = bad.1 → x.source = bad.2 →
      LiveAt memory sdk root h after t → RefusedAt accepted after x 1 cause →
      ∃ path child, StepSupply memory sdk root h after good.1 good.2 path child) :
    At (prefixRefuseContinue h earlier bad good) s (fun out t => ∃ rs r checked accepted refused final x,
      out = .ok (rs,.error (.rejected cause),r) ∧ CheckedPrefix memory sdk root h i earlier rs checked ∧
      RefusedAt accepted refused x 1 cause ∧
      AcceptedStep memory sdk root h refused final good.1 good.2 r t) := by
  unfold prefixRefuseContinue
  apply (checkPrefix_complete live prefixSupply).bind
  rintro _ u ⟨rs,checked,rfl,after,proof⟩
  obtain ⟨_,badSupply⟩ := refusal checked rs u after proof
  apply (checkRetained_invalid after badSupply).bind
  rintro _ v ⟨j,accepted,x,rfl,parent,original,remaining,stopped⟩
  obtain ⟨_,_,healthy⟩ := resume accepted j x v parent original remaining stopped
  apply (checkRetained_complete remaining healthy).bind
  rintro _ _ ⟨r,k,rfl,continuation⟩
  exact At.pure ⟨rs,r,checked,accepted,j,k,x,rfl,proof,stopped,continuation⟩

/-- After a refusal such as time deferral or checker budget exhaustion, the
later eligible original uses the same notice but never the spent submission. -/
theorem checkAgain_complete {memory sdk root h i j s x path budget f parent input child}
    (after : LiveAt memory sdk root h j s) (received : ReceivedAt h i x path)
    (refused : RefusedAt i j x budget f) (parentAt : RetainedAt h j parent path)
    (rank : parent.rank = x.parent) (source : Valid sdk path.state input child)
    (bytes : input.raw = x.source.raw) (later : x.source.receivedAt ≤ input.receivedAt)
    (clock : input.receivedAt < 2 ^ 64)
    (flag : FlagRead memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finalize : Finalize memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal))
    (supply : CheckSupply memory sdk root h path input child) :
    At (checkOriginal h parent input) s (fun out t => ∃ r k,
      out = .ok r ∧ r.rank = x.rank ∧ r.source = some input ∧ r.state = child ∧
      LiveAt memory sdk root h k t) := by
  unfold checkOriginal
  apply (receive_retry_after_refusal after received refused parentAt rank (frameOfSource source)
    bytes later clock flag finalize).bind
  rintro _ u ⟨submitted,k,rfl,original,_,sameRank,_,ready,fresh,_,_⟩
  have valid : Valid sdk path.state submitted.source child := original.symm ▸ source
  obtain ⟨host,cleanup⟩ := supply submitted k u original ready fresh valid
  refine (validate_complete ready fresh valid host cleanup).weaken ?_
  rintro _ _ ⟨r,l,out,⟨_,_,ranked,_,sourceEq,state,_,live,_⟩⟩
  exact ⟨r,l,out,ranked.trans sameRank,sourceEq.trans (congrArg some original),state,live⟩

private def checkAfterDeferred (h : Handle) (first : Submission) (parent : Retained) (later : Input) :
    IO (Except Error Retained) := do
  match ← validate h first 2 with
  | .error (.deferred .time) => checkOriginal h parent later
  | other => return other

/-- A surplus budget does not bypass time deferral. Reception and validation
from the returned world check the same registered bytes at the later clock. -/
theorem checkAfterDeferred_complete {memory sdk root h i s x path parent input child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deferred : ReachedHeader sdk path.state x.source BranchProbe.LocalSource.headerClockCause)
    (host : RefusalHost memory s h i x path BranchProbe.LocalSource.headerClockCause 2)
    (finish : Finalize memory s h i (checkWith x 2)) (rank : parent.rank = x.parent)
    (source : Valid sdk path.state input child) (bytes : input.raw = x.source.raw)
    (later : x.source.receivedAt ≤ input.receivedAt) (clock : input.receivedAt < 2 ^ 64)
    (supply : CheckSupply memory sdk root h path input child)
    (retry : ∀ j t, LiveAt memory sdk root h j t →
      RefusedAt i j x 2 BranchProbe.LocalSource.headerClockCause →
      RetainedAt h j parent path ∧ FlagRead memory t h j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧
        Finalize memory t h j (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (checkAfterDeferred h x parent input) s (fun out t => ∃ r k,
      out = .ok r ∧ r.rank = x.rank ∧ r.source = some input ∧ r.state = child ∧
        LiveAt memory sdk root h k t) := by
  unfold checkAfterDeferred
  apply (validate_reached_header current received deferred host finish).bind
  rintro _ u ⟨j,rfl,ready,stopped⟩
  obtain ⟨parentAt,flag,finalize⟩ := retry j u ready stopped
  exact checkAgain_complete ready received stopped parentAt rank source bytes later clock flag finalize supply

private def rewindAndObserve (h : Handle) (target : Retained) : IO (Except Error (Publication × Observation)) := do
  match ← rewind h target with
  | .error e => return .error e
  | .ok result => return (← observe h).map (result, ·)

/-- A retained contender from this owner can be a checked candidate yet
not an ancestor; the refused rewind is observable without changing the
incumbent or treating the contender as invalid. -/
theorem rewindNonAncestor_observed {memory sdk root h i s target path}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (allowedIncumbent : Selection.assess i.book.limits i.book.current.active i.book.current.active = .checked)
    (allowedTarget : Selection.assess i.book.limits i.book.current.active path = .checked)
    (notAncestor : Selection.cut i.book.current.active path ≠ path.records.length)
    (flag : FlagRead memory s h i (.rewind target.rank))
    (finalize : Finalize memory s h i (.rewind target.rank)) :
    At (rewindAndObserve h target) s (fun out t => ∃ result j,
      out = .ok (result,j.observation) ∧ result.refusal = some (.selection .wrongContext) ∧
        result.committed = false ∧ j.book = i.book ∧ LiveAt memory sdk root h j t) := by
  unfold rewindAndObserve
  apply (rewind_refused current targetAt (.nonAncestor allowedIncumbent allowedTarget notAncestor) flag finalize).bind
  rintro _ u ⟨result,j,rfl,ready,run,_,_,commit,reason,_,_,_⟩
  apply (observe_complete ready).bind
  rintro _ _ ⟨rfl,after⟩
  exact At.pure ⟨result,j,rfl,reason,commit,congrArg SelectionProbe.Session.book run,after⟩

private def refuseAndInstall (h : Handle) (target : Retained) (ticket : Ticket) :
    IO (Except Error Publication × Except Error Publication) := do
  let refused ← rewind h target
  let installed ← install h ticket
  return (refused, installed)

/-- The outstanding public ticket survives a denied rewind. The second
command uses that ticket, not a reconstruction or a new nomination. -/
theorem rewindNonAncestor_then_install {memory sdk root h i s target path ticket winner}
    (live : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (picked : NominatedAt h i ticket winner)
    (incumbent : Selection.assess i.book.limits i.book.current.active i.book.current.active = .checked)
    (eligible : Selection.assess i.book.limits i.book.current.active path = .checked)
    (different : Selection.cut i.book.current.active path ≠ path.records.length)
    (flag : FlagRead memory s h i (.rewind target.rank))
    (finalize : Finalize memory s h i (.rewind target.rank))
    (service : ∀ j u (ready : LiveAt memory sdk root h j u) (same : NominatedAt h j ticket winner),
      PublishHost memory u sdk root h j winner ready.registry same.chosen ∧
      Finalize memory u h j (publicationCommand j winner)) :
    At (refuseAndInstall h target ticket) s (fun a t => ∃ denied result j k,
      a = (.ok denied,.ok result) ∧ denied.refusal = some (.selection .wrongContext) ∧
      denied.committed = false ∧ NominatedAt h j ticket winner ∧ InstalledAt j k winner result ∧
      LiveAt memory sdk root h k t) := by
  unfold refuseAndInstall
  apply (rewind_refused live targetAt (.nonAncestor incumbent eligible different) flag finalize).bind
  rintro _ u ⟨denied,j,rfl,ready,run,_,issued,notCommitted,reason,_⟩
  have same := picked.ofUnchangedSelection run issued
  obtain ⟨host,finish⟩ := service j u ready same
  apply (install_complete ready same host finish).bind
  rintro _ _ ⟨result,k,rfl,installed,proof,_⟩
  exact At.pure ⟨denied,result,j,k,rfl,reason,notCommitted,same,proof,installed⟩

private def deniedZeroAndObserve (h : Handle) (ticket : Ticket) :
    IO (Except Error Publication × Except Error Publication × Except Error Observation) := do
  let denied ← install h ticket (some 0)
  let stale ← install h ticket
  let seen ← observe h
  return (denied,stale,seen)

/-- The mandatory row records even a zero-budget stop. Denying it withholds
publication, retires the ticket and leaves an observable live incumbent. -/
theorem deniedZeroInstall_then_observe {memory sdk root h i s ticket winner}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (nonempty : 0 < (Selection.replacement i.book winner).length)
    (host : ∀ registry : Registry sdk root i,
      QuotaRowDeniedHost memory s sdk root h i winner 0 registry picked.chosen)
    (finish : Finalize memory s h i (quotaRowDeniedCommand i winner 0)) :
    At (deniedZeroAndObserve h ticket) s (fun a t => ∃ final,
      (∃ result j, final = Session.Owner.live root h j ∧
        a = (.ok result,.error .stale,.ok result.installed) ∧ QuotaRowDeniedAt i j winner 0 result) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (deniedZeroAndObserve h ticket) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold deniedZeroAndObserve
  refine .step (.install_quota_row_denied picked nonempty host finish) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,withheld⟩ _
  refine .step (.install_stale_without_nomination withheld.noTicket ticket none) ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨result,j,rfl,by rw [withheld.observation],withheld⟩

/-- The quota attempt row was acknowledged. Losing only the later decision
row still withholds the replacement, consumes this ticket and allows a read. -/
theorem deniedZeroDecision_then_observe {memory sdk root h i s ticket winner}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (nonempty : 0 < (Selection.replacement i.book winner).length)
    (host : ∀ registry : Registry sdk root i,
      QuotaDecisionDeniedHost memory s sdk root h i winner 0 registry picked.chosen)
    (finish : Finalize memory s h i (quotaDecisionDeniedCommand i winner 0)) :
    At (deniedZeroAndObserve h ticket) s (fun a t => ∃ final,
      (∃ result j, final = Session.Owner.live root h j ∧
        a = (.ok result,.error .stale,.ok result.installed) ∧ QuotaDecisionDeniedAt i j winner 0 result) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (deniedZeroAndObserve h ticket) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold deniedZeroAndObserve
  refine .step (.install_quota_decision_denied picked nonempty host finish) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,withheld⟩ _
  refine .step (.install_stale_without_nomination withheld.noTicket ticket none) ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨result,j,rfl,by rw [withheld.observation],withheld⟩

private def denyFirstAndObserve (h : Handle) (ticket : Ticket) :
    IO (Except Error Publication × Except Error Observation × Except Error Publication × Except Error Publication) := do
  let attempt ← install h ticket (some 1)
  let after ← observe h
  let stale ← install h ticket
  match ← nominate h with
  | .error e => return (attempt,after,stale,.error e)
  | .ok fresh =>
    let committed ← install h fresh
    return (attempt,after,stale,committed)

/-- The first private check ran with room to spare. A denied mandatory row
is not an exhausted quota, even if an explicit allowance was supplied.
The original ticket fails; a fresh election installs the same winner. -/
theorem denyFirstAndObserve_stale {memory sdk root h i s ticket winner}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : ∀ registry : Registry sdk root i,
      ReachedInterruptionHost memory s sdk root h i winner (.checkedRowDenied 0 (some 1)) registry picked.chosen)
    (finish : Finalize memory s h i (reachedInterruptionCommand i winner (.checkedRowDenied 0 (some 1))))
    (elect : ∀ j t result, LiveAt memory sdk root h j t →
      ReachedInterruptionAt i j winner (.checkedRowDenied 0 (some 1)) result →
      DecisionStorage memory t h j .plan (nominationDecision j) ∧ Finalize memory t h j .plan)
    (retry : ∀ j t fresh, LiveAt memory sdk root h j t → ∀ choice : NominatedAt h j fresh winner,
      (∀ registry : Registry sdk root j, PublishHost memory t sdk root h j winner registry choice.chosen) ∧
      Finalize memory t h j (publicationCommand j winner)) :
    At (denyFirstAndObserve h ticket) s (fun a t => ∃ final,
      (∃ result j fresh nominated committed k, final = Session.Owner.live root h k ∧
        a = (.ok result,.ok result.installed,.error .stale,.ok committed) ∧
        result.refusal = some (.operational .spool "mandatory spool") ∧ result.progress = 0 ∧
        ReachedInterruptionAt i j winner (.checkedRowDenied 0 (some 1)) result ∧
        NominatedAt h nominated fresh winner ∧ InstalledAt nominated k winner committed) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (denyFirstAndObserve h ticket) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold denyFirstAndObserve
  refine .step (.install_reached_interruption (mode := .checkedRowDenied 0 (some 1)) picked
    (by change 0 < _; rw [two]; decide) (by change 0 < 1; decide) host finish) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,stopped⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step (.install_stale_without_nomination stopped.noTicket ticket none) ?_
  rintro _ _ u _ ⟨rfl,rfl⟩ after
  obtain ⟨same,ready⟩ := stopped.retained.reelect picked.chosen
  obtain ⟨record,cleanup⟩ := elect j u result after stopped
  refine .step (.nominate_complete ready record cleanup) ?_
  rintro _ _ v _ ⟨fresh,nominated,tip,rfl,book,rfl,choice,_⟩ owner
  have agreed : tip = winner := Except.ok.inj (choice.chosen.symm.trans (book.symm ▸ same))
  subst tip
  obtain ⟨supply,report⟩ := retry nominated v fresh owner choice
  refine .step (.install_complete choice supply report) ?_
  rintro _ _ _ _ ⟨committed,k,rfl,rfl,installed,_⟩ _
  exact .done ⟨result,j,fresh,nominated,committed,k,rfl,by rw [stopped.observation],
    stopped.refusal,stopped.progress,stopped,choice,installed⟩

private def installStopAndObserve (h : Handle) (ticket : Ticket) (allowance : Nat) :
    IO (Except Error Publication × Except Error Observation) := do
  let attempt ← install h ticket (some allowance)
  let after ← observe h
  return (attempt,after)

/-- Finite storage for the actual first checked row, quota row and decision
suffices for positive private progress without changing the observation. -/
theorem oneAttemptQuota_then_observe {memory sdk root h i s ticket winner}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (two : (Selection.replacement i.book winner).length = 2)
    (host : TwoBlockQuotaHost memory s sdk root h i winner live.registry picked.chosen)
    (finish : Finalize memory s h i (interruptionCommand i winner (.quota 1))) :
    At (installStopAndObserve h ticket 1) s (fun a t => ∃ result j,
      a = (.ok result,.ok result.installed) ∧ result.progress = 1 ∧ result.committed = false ∧
      result.refusal = some (.quota ⟨.replacementBudget,some 2,some 1,some 1⟩) ∧
      Retains i j ∧ LiveAt memory sdk root h j t) := by
  unfold installStopAndObserve
  apply (install_two_block_quota_from_rows live picked two host finish).bind
  rintro _ _ ⟨result,j,rfl,progress,refusal,stopped,ready⟩
  apply (observe_complete ready).bind
  rintro _ _ ⟨rfl,after⟩
  exact At.pure ⟨result,j,by rw [stopped.observation],progress,stopped.committed,refusal,stopped.retained,after⟩

/-- The selected replacement has positive allowance at its reached tree job.
A checker stop and a storage refusal are different public dispositions. -/
theorem treeReplay_then_observe {memory sdk root h i s ticket winner n allowance writes}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (short : n < (Selection.replacement i.book winner).length) (room : n < allowance)
    (host : ∀ registry : Registry sdk root i,
      TreeJobInterruptedHost memory s sdk root h i winner n allowance writes registry picked.chosen)
    (finish : Finalize memory s h i (treeJobInterruptedCommand i winner allowance)) :
    At (installStopAndObserve h ticket allowance) s (fun a t => ∃ final,
      (∃ result j, final = Session.Owner.live root h j ∧ a = (.ok result,.ok result.installed) ∧
        TreeJobInterruptedAt i j winner n allowance writes result) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (installStopAndObserve h ticket allowance) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold installStopAndObserve
  refine .step (.install_tree_job_interrupted picked short room host finish) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,stopped⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨result,j,rfl,by rw [stopped.observation],stopped⟩

private def installAndRead (h : Handle) (ticket : Ticket) :
    IO (Except Error Publication × Except Error Observation × Except Error Retained) := do
  let posted ← install h ticket
  let seen ← observe h
  let active ← current h
  return (posted,seen,active)

/-- The modeled torn sink fixes the delivery flag and both diagnostics.
Neither read needs a fresh install or an assumed publication result. -/
theorem tornInstall_then_read {memory sdk root h i s ticket winner sink}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (host : ∀ registry : Registry sdk root i,
      PublishHost memory s sdk root h i winner registry picked.chosen)
    (configured : i.sink = some sink)
    (output : TornOutputHost memory s h i (publicationCommand i winner) sink) :
    At (installAndRead h ticket) s (fun a t => ∃ final,
      (∃ result j active, final = Session.Owner.live root h j ∧
        a = (.ok result,.ok result.installed,.ok active) ∧ TornInstalledAt i j winner result ∧
        CurrentAt h j active ∧ active.state = result.installed.state) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (installAndRead h ticket) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold installAndRead
  refine .step (.install_torn picked host configured output) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,torn,_⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step .current_complete ?_
  rintro _ _ _ _ ⟨active,rfl,here,rfl⟩ _
  exact .done ⟨result,j,active,rfl,by rw [torn.installed.observation],torn,here,
    here.state.trans torn.installed.installedState.symm⟩

private def installCurrentReceive (h : Handle) (ticket : Ticket) (input : Input) :
    IO (Except Error (Publication × Retained × Submission)) := do
  match ← install h ticket with
  | .error e => return .error e
  | .ok result =>
    match ← current h with
    | .error e => return .error e
    | .ok parent =>
      let registered ← receive h parent input
      return registered.map fun x => (result,parent,x)

/-- Use the value returned by `current` immediately after reissuing the
winning suffix. The next receipt belongs to the original nominated path;
there is no intervening `retained` operation or journal equality premise. -/
theorem installCurrentReceive_complete {memory sdk root h i s ticket winner input}
    (live : LiveAt memory sdk root h i s) (picked : NominatedAt h i ticket winner)
    (host : ∀ registry : Registry sdk root i,
      PublishHost memory s sdk root h i winner registry picked.chosen)
    (finish : Finalize memory s h i (publicationCommand i winner))
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh winner.rank input)
    (storage : ∀ j result t, InstalledAt i j winner result → LiveAt memory sdk root h j t →
      DecisionStorage memory t h j (.receive ⟨winner.rank,input⟩ wireRefusal) (receiveDecision j winner.rank input) ∧
      Finalize memory t h j (.receive ⟨winner.rank,input⟩ wireRefusal)) :
    At (installCurrentReceive h ticket input) s (fun out t => ∃ final,
      (∃ result parent x j k, final = Session.Owner.live root h k ∧ out = .ok (result,parent,x) ∧
        InstalledAt i j winner result ∧ CurrentAt h j parent ∧ RetainedAt h j parent winner.path ∧
        ReceivedAt h k x winner.path ∧ x.parent = winner.rank ∧ x.source = input ∧ k.state = j.state) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (installCurrentReceive h ticket input) out final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold installCurrentReceive
  refine .step (.install_complete picked host finish) ?_
  rintro _ _ _ _ ⟨result,j,rfl,rfl,installed,tips,notices⟩ _
  refine .step .current_complete ?_
  rintro _ _ t _ ⟨parent,rfl,here,rfl⟩ owner
  have ready : LiveAt memory sdk root h j t := owner
  obtain ⟨path,known,_⟩ := here.atActiveRank ready (installed.activeRank live.registry tips)
  have rank := here.rank.trans installed.indexRank
  have member : winner ∈ j.book.tips := tips.symm ▸ installed.greatest.1
  have same := ready.registry.unique _ (findTip_member known.hit) winner member rank
  have parentAt : RetainedAt h j parent winner.path := (congrArg Selection.Tip.path same) ▸ known
  have isNew : j.fresh parent.rank input := by simpa only [Index.fresh,notices,rank] using fresh
  obtain ⟨row,cleanup⟩ := storage j result t installed ready
  refine .step (.receive_framed parentAt framed clock isNew (rank.symm ▸ row) (rank.symm ▸ cleanup)) ?_
  rintro _ _ _ _ ⟨x,k,rfl,source,fromParent,state,rfl,accepted,_⟩ _
  exact .done ⟨result,parent,x,j,k,rfl,rfl,installed,here,parentAt,accepted,fromParent.trans rank,source,state⟩

private def moveAndTryOld (h : Handle) (previous : Retained) : IO (Except Error (Handle × Except Error Publication)) := do
  match ← checkpoint h with
  | .error e => return .error e
  | .ok cut =>
    match ← openCut cut with
    | .error e => return .error e
    | .ok next => return .ok (next, ← rewind next previous)

/-- The stale result comes from a distinct freshly allocated capability
key, not from changing the target's rank or its historical meaning. -/
theorem moveAndTryOld_refuses {memory sdk root h i s previous path}
    (current : LiveAt memory sdk root h i s) (prior : RetainedAt h i previous path)
    (allocator : ∀ cut u, checkpoint h s = .ok (.ok cut) u → ReopenKeySupply memory cut u h) :
    At (moveAndTryOld h previous) s (fun out t => ∃ h' j,
      out = .ok (h',.error .stale) ∧ SeparateOwners h' h ∧ j.book = i.book ∧ j.sink = i.sink ∧
      LiveAt memory sdk root h' j t) := by
  unfold moveAndTryOld
  obtain ⟨_,u,moved,cut,j,rfl,book,_,_,sealed,_,_,sameSink,_⟩ := checkpoint_complete current
  apply bind_at moved
  apply (openCut_complete sealed).bind
  rintro _ v ⟨h',rfl,live,_,fresh⟩
  have different := fresh h (allocator cut u moved)
  apply (rewind_foreign live (ForeignRetained.ofSeparateOwners different prior)).bind
  rintro _ _ ⟨rfl,same⟩
  exact At.pure ⟨h',j,rfl,different,book,sameSink,same⟩

/-- Reopen twice. The original submission is still held when the second
owner key is allocated. Neither the allocator nor the proof ranges over
any earlier opening world or an unrelated cut. -/
private def reopenTwice (h : Handle) (x : Submission) :
    IO (Except Error (Handle × Except Error Retained × Except Error Observation)) := do
  match ← checkpoint h with
  | .error e => return .error e
  | .ok first =>
    match ← openCut first with
    | .error e => return .error e
    | .ok middle =>
      match ← checkpoint middle with
      | .error e => return .error e
      | .ok second =>
        match ← openCut second with
        | .error e => return .error e
        | .ok next =>
          let answer ← validate next x
          let seen ← observe next
          return .ok (next,answer,seen)

theorem reopenTwice_refuses {memory sdk root h i s x path}
    (live : LiveAt memory sdk root h i s) (prior : ReceivedAt h i x path)
    (allocator : ∀ first u, checkpoint h s = .ok (.ok first) u →
      ∀ middle v, openCut first u = .ok (.ok middle) v →
      ∀ second w, checkpoint middle v = .ok (.ok second) w → ReopenKeySupply memory second w h) :
    At (reopenTwice h x) s (fun a t => ∃ final,
      (∃ next j, a = .ok (next,.error .stale,.ok i.observation) ∧
        final = Session.Owner.live root next j ∧ SeparateOwners next h ∧ j.book = i.book) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (reopenTwice h x) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold reopenTwice
  refine .step .checkpoint_complete ?_
  rintro _ _ u made ⟨first,j,rfl,book,_,_,rfl,_,observation,_,_⟩ _
  refine .step .openCut_complete ?_
  rintro _ _ v opened ⟨middle,rfl,rfl,_,_⟩ _
  refine .step .checkpoint_complete ?_
  rintro _ _ w moved ⟨second,k,rfl,book',_,_,rfl,_,seen,_,_⟩ _
  refine .step .openCut_complete ?_
  rintro _ _ _ _ ⟨next,rfl,rfl,_,distinct⟩ _
  have apart := distinct h (allocator first u made middle v opened second w moved)
  refine .step (.validate_stale (prior.notFresh_ofSeparateOwners apart) 1) ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨next,k,by rw [seen,observation],rfl,apart,book'.trans book⟩

theorem submitted_original_iff {memory sdk root h i s x path child}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : SourceJudgment sdk i.provider path.state x.source)
    (validSupply : ∀ child (source : Valid sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (invalidSupply : ∀ f, RefusedSource sdk i.provider path.state x.source f →
      RefusedSource.Support memory s h i x path sdk f)
    (finish : Finalize memory s h i (checkCommand x)) :
    Valid sdk path.state x.source child ↔
      ∃ (r : Retained) (t : World), validate h x 1 s = .ok (.ok r) t ∧ r.state = child :=
  (validate_iff_source live received domain validSupply invalidSupply finish).1 child

/-- Capacity refusal is not invalidity. Reacquire the *actual* retained
parent, receive the same bytes/time, then use an adequate check budget. -/
def retryAfterQuota (h : Handle) (x : Submission) : IO (Except Error Retained) := do
  match ← validate h x 0 with
  | .error (.quota _) =>
    match ← retained h x.parent with
    | .error reason => return .error reason
    | .ok parent => checkOriginal h parent x.source
  | other => return other

theorem retryAfterQuota_complete {memory sdk root h i s x path child}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child) (clock : x.source.receivedAt < 2 ^ 64)
    (storage : Session.ZeroStorage memory s h i x path) (finish : Finalize memory s h i (checkWith x 0))
    (retry : ∀ j t, LiveAt memory sdk root h j t → RefusedAt i j x 0 .attemptBudget →
      FlagRead memory t h j (.receive ⟨x.parent,x.source⟩ wireRefusal) ∧
      Finalize memory t h j (.receive ⟨x.parent,x.source⟩ wireRefusal))
    (supply : CheckSupply memory sdk root h path x.source child) :
    At (retryAfterQuota h x) s (fun out t => ∃ r k,
      out = .ok r ∧ r.rank = x.rank ∧ r.source = some x.source ∧ r.state = child ∧
      LiveAt memory sdk root h k t) := by
  unfold retryAfterQuota
  apply (validate_zero_budget live received storage finish).bind
  rintro _ u ⟨j,rfl,ready,stopped⟩
  have hit : Selection.findTip j.book x.parent = some ⟨x.parent,path⟩ := by
    simpa only [Selection.findTip,stopped.retained.tips] using received.parent
  apply (retained_complete ready hit).bind
  rintro _ w ⟨parent,rfl,rank,found,after⟩
  obtain ⟨flag,retryFinish⟩ := retry j w after stopped
  exact checkAgain_complete after received stopped found rank source rfl le_rfl clock
    (rank.symm ▸ flag) (rank.symm ▸ retryFinish) supply

/-- A fresh registration consumes a revision even before checking anything.
The earlier token is now stale; the second notice and checked parent survive. -/
theorem registerThenCheckOld {memory sdk root h i s x path parent input}
    (live : LiveAt memory sdk root h i s) (first : ReceivedAt h i x path)
    (known : RetainedAt h i parent path) (framed : Framed input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (do let second ← receive h parent input; let old ← validate h x; pure (second,old)) s
      (fun out t => ∃ j y, out = (.ok y,.error .stale) ∧ RegisteredAt i j parent.rank input y ∧
        ReceivedAt h j y path ∧ LiveAt memory sdk root h j t) := by
  apply (receive_framed_coordinates live known framed clock fresh storage finish).bind
  rintro _ u ⟨y,j,rfl,_,_,_,ready,accepted,_,_,_,_,registered⟩
  apply (validate_stale ready (registered.prior_stale first)).bind
  rintro _ _ ⟨rfl,after⟩
  exact At.pure ⟨j,y,rfl,registered,accepted,after⟩

/-- The first append succeeds, the next command's mandatory spool fails,
then the original submission is reissued for a healthy check. Each service
is supplied at its own lock/read prefix, including the intervening lookup. -/
def registerRetry (h : Handle) (parent : Retained) (input : Input) : IO (Except Error Retained) := do
  match ← receive h parent input with
  | .error e => return .error e
  | .ok x =>
    match ← validate h x 0 with
    | .error (.operational .spool _) =>
      match ← retained h x.parent with
      | .error e => return .error e
      | .ok again => checkOriginal h again x.source
    | other => return other

theorem registerRetry_complete {memory sdk root h i s parent path input child stage}
    (live : LiveAt memory sdk root h i s) (known : RetainedAt h i parent path)
    (valid : Valid sdk path.state input child) (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (deny : ∀ j x u, LiveAt memory sdk root h j u → ReceivedAt h j x path → RegisteredAt i j parent.rank input x →
      ZeroCheckDenialHost memory u h j x path stage ∧ Finalize memory u h j (checkWith x 0))
    (retry : ∀ j x k u, LiveAt memory sdk root h k u → RegisteredAt i j parent.rank input x →
      BudgetWithheldAt j k x path 0 stage (.error .attemptBudget) →
      FlagRead memory u h k (.receive ⟨x.parent,x.source⟩ wireRefusal) ∧
      Finalize memory u h k (.receive ⟨x.parent,x.source⟩ wireRefusal))
    (check : CheckSupply memory sdk root h path input child) :
    At (registerRetry h parent input) s (fun out t => ∃ r j,
      out = .ok r ∧ r.rank = i.book.notices.length + 1 ∧ r.source = some input ∧ r.state = child ∧
      LiveAt memory sdk root h j t) := by
  unfold registerRetry
  apply (receive_framed_coordinates live known (frameOfSource valid) clock fresh storage finish).bind
  rintro _ u ⟨x,j,rfl,original,_,_,ready,received,_,_,_,_,registered⟩
  obtain ⟨loss,cleanup⟩ := deny j x u ready received registered
  apply (validate_zero_budget_spool_denied ready received loss cleanup).bind
  rintro _ _ ⟨k,rfl,withheld,stopped⟩
  apply (retained_complete withheld stopped.parent).bind
  rintro _ w ⟨again,rfl,rank,found,after⟩
  obtain ⟨flag,retryFinish⟩ := retry j x k w after registered stopped
  obtain ⟨raw,stored,associated⟩ := received.registered
  have notice : k.book.notices.lookup x.rank = some ⟨again.rank,raw⟩ := by
    rw [stopped.retained.notices,rank,stored]
  have first : Selection.first k.book ⟨again.rank,x.source⟩ = some x.rank := by
    rw [rank,Selection.first,stopped.retained.notices]; exact received.identity
  have bound : x.rank ≤ k.book.notices.length := stopped.retained.notices.symm ▸ received.position
  unfold checkOriginal
  apply (receive_again after found (frameOfSource (original.symm ▸ valid : Valid sdk path.state x.source child))
    associated first notice stopped.pending bound (rank.symm ▸ flag) (rank.symm ▸ retryFinish)).bind
  rintro _ v ⟨y,l,rfl,source,_,same,_,active,issued,_⟩
  have bytes := source.trans original
  have edge : Valid sdk path.state y.source child := bytes.symm ▸ valid
  obtain ⟨host,finalize⟩ := check y l v bytes active issued edge
  refine (validate_complete active issued edge host finalize).weaken ?_
  rintro _ _ ⟨r,m,out,⟨_,_,ranked,_,sourceEq,state,_,cert,_⟩⟩
  exact ⟨r,m,out,ranked.trans (same.trans registered.rank),sourceEq.trans (congrArg some bytes),state,cert⟩

private def emptyThenHealthy (h : Handle) (x : Submission) (input : Input) :
    IO (Except Error Retained × Except Error Retained) := do
  let first ← validate h x 2
  match ← retained h x.parent with
  | .error e => return (first, .error e)
  | .ok parent =>
    match ← receive h parent input with
    | .error e => return (first, .error e)
    | .ok next =>
      let answer ← validate h next
      return (first, answer)

/-- Neither the parent nor freshness of the distinct healthy bytes needs
recertifying after the mandatory attempt or decision row was denied. -/
theorem emptyDenied_then_healthy {memory sdk root h i s x path stage input child}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (empty : BranchProbe.LocalSource.EmptyAdmission sdk path.state x.source)
    (deny : NegativeCheckDenialHost memory s h i x path 2 BranchProbe.LocalSource.emptyAdmissionCause stage
      (BranchProbe.LocalSource.IssueAt i.provider)) (finish : Finalize memory s h i (checkWith x 2))
    (valid : Valid sdk path.state input child) (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh x.parent input)
    (recovered : ∀ j u, LiveAt memory sdk root h j u →
      BudgetWithheldAt i j x path 2 stage (.error BranchProbe.LocalSource.emptyAdmissionCause) →
      DecisionStorage memory u h j (.receive ⟨x.parent,input⟩ wireRefusal) (receiveDecision j x.parent input) ∧
      Finalize memory u h j (.receive ⟨x.parent,input⟩ wireRefusal))
    (supply : CheckSupply memory sdk root h path input child) :
    At (emptyThenHealthy h x input) s (fun a t => ∃ final,
      (∃ j r k, final = Session.Owner.live root h k ∧
        a = (.error (.operational .spool "mandatory spool"), .ok r) ∧
        BudgetWithheldAt i j x path 2 stage (.error BranchProbe.LocalSource.emptyAdmissionCause) ∧
        r.parent = some x.parent ∧ r.source = some input ∧ r.state = child ∧ k.state = i.state) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (emptyThenHealthy h x input) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold emptyThenHealthy
  refine .step (.validate_empty_admission_spool_denied received (by decide : 0 < 2) empty deny finish) ?_
  rintro _ _ _ _ ⟨j,rfl,_,rfl,stopped⟩ _
  refine .step (.retained_complete stopped.parent) ?_
  rintro _ _ u _ ⟨parent,rfl,rank,found,rfl⟩ after
  have pending : j.fresh parent.rank input := by
    unfold Index.fresh
    rw [rank, stopped.retained.notices]
    exact fresh
  obtain ⟨storage,cleanup⟩ := recovered j u after stopped
  refine .step (.receive_framed found (frameOfSource valid) clock pending (rank.symm ▸ storage)
    (rank.symm ▸ cleanup)) ?_
  rintro _ _ v _ ⟨next,l,rfl,raw,fromParent,unchanged,rfl,issued,_⟩ ready
  have edge : Valid sdk path.state next.source child := raw.symm ▸ valid
  obtain ⟨host,finishCheck⟩ := supply next l v raw ready issued edge
  refine .step (.validate_complete issued edge host finishCheck) ?_
  rintro _ _ _ _ ⟨r,k,rfl,rfl,⟨_,_,_,parentEq,sourceEq,stateEq,active,_⟩,_⟩ _
  exact .done ⟨j,r,k,rfl,rfl,stopped,parentEq.trans (congrArg some (fromParent.trans rank)),
    sourceEq.trans (congrArg some raw),stateEq,
    active.trans (unchanged.trans (congrArg Path.state stopped.retained.active))⟩

private def headerRetry (h : Handle) (x : Submission) (budget : Nat) :
    IO (Except Error Retained × Except Error Observation × Except Error Retained) := do
  let first ← validate h x budget
  let seen ← observe h
  match ← retained h x.parent with
  | .error e => return (first, seen, .error e)
  | .ok parent =>
    match ← receive h parent x.source with
    | .error e => return (first, seen, .error e)
    | .ok next =>
      let answer ← validate h next budget
      return (first, seen, answer)

/-- An attempt-row or decision-row denial takes priority over a reached
header stop. Observe the surviving owner, reacquire the parent, and retry
that ordinal after storage recovers. No new notice or rank is assumed. -/
theorem headerDenied_observe_retry {memory sdk root h i s x path budget stage f}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : ReachedHeader sdk path.state x.source f) (framed : Framed x.source)
    (deny : NegativeCheckDenialHost memory s h i x path budget f stage (BranchProbe.LocalSource.IssueAt i.provider))
    (finish : Finalize memory s h i (checkWith x budget))
    (read : ∀ j u, LiveAt memory sdk root h j u → BudgetWithheldAt i j x path budget stage (.error f) →
      FlagRead memory u h j (.receive ⟨x.parent,x.source⟩ wireRefusal) ∧
      Finalize memory u h j (.receive ⟨x.parent,x.source⟩ wireRefusal))
    (recovered : ∀ (y : Submission) k u, y.source = x.source → y.rank = x.rank →
      LiveAt memory sdk root h k u → ReceivedAt h k y path →
      RefusalHost memory u h k y path f budget ∧ Finalize memory u h k (checkWith y budget)) :
    At (headerRetry h x budget) s (fun a t => ∃ final,
      (∃ (j k : Index) (y : Submission) (l : Index), final = Session.Owner.live root h l ∧
        a = (.error (.operational .spool "mandatory spool"), .ok j.observation, .error (checkError budget f)) ∧
        BudgetWithheldAt i j x path budget stage (.error f) ∧ j.state = i.state ∧
        ReceivedAt h k y path ∧ y.rank = x.rank ∧ y.source = x.source ∧ RefusedAt k l y budget f) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (headerRetry h x budget) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold headerRetry
  refine .step (.validate_reached_header_spool_denied received positive source deny finish) ?_
  rintro _ _ _ _ ⟨j,rfl,rfl,stopped⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step (.retained_complete stopped.parent) ?_
  rintro _ _ u _ ⟨parent,rfl,rank,found,rfl⟩ after
  obtain ⟨flag,cleanup⟩ := read j u after stopped
  obtain ⟨raw,stored,associated⟩ := received.registered
  have notice : j.book.notices.lookup x.rank = some ⟨parent.rank,raw⟩ := by
    rw [stopped.retained.notices,rank,stored]
  have first : Selection.first j.book ⟨parent.rank,x.source⟩ = some x.rank := by
    rw [rank,Selection.first,stopped.retained.notices]; exact received.identity
  have bound : x.rank ≤ j.book.notices.length := stopped.retained.notices.symm ▸ received.position
  refine .step (.receive_again found framed associated first notice stopped.pending bound
    (rank.symm ▸ flag) (rank.symm ▸ cleanup)) ?_
  rintro _ _ v _ ⟨y,k,rfl,bytes,_,same,_,rfl,issued,_⟩ ready
  obtain ⟨rows,release⟩ := recovered y k v bytes same ready issued
  refine .step (.validate_reached_header_budget issued positive (bytes.symm ▸ source) rows release) ?_
  rintro _ _ _ _ ⟨l,rfl,rfl,refused⟩ _
  exact .done ⟨j,k,y,l,rfl,rfl,stopped,congrArg Path.state stopped.retained.active,issued,same,bytes,refused⟩

private def checkThenObserve (h : Handle) (x : Submission) (budget : Nat) :
    IO (Except Error Retained × Except Error Observation) := do
  let checked ← validate h x budget
  let seen ← observe h
  return (checked,seen)

/-- Modeled tree job failures at a positive budget: the actual public answer
distinguishes checker quota from provider refusal, and the same handle can
still read its unchanged incumbent at the new generation and revision. -/
theorem treeJobStop_then_observe {memory sdk root h i s x path budget scope f}
    (live : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (prior : BranchProbe.LocalSource.TreeJobPrefix sdk i.provider path.state x.source scope)
    (host : TreeJobRefusalHost memory s h i x path budget f)
    (finish : Finalize memory s h i (checkWith x budget)) :
    At (checkThenObserve h x budget) s (fun a t => ∃ final,
      (∃ j, final = Session.Owner.live root h j ∧
        ((f = .resource ∧ a.1 = .error (.quota {resource := .checkerBudget})) ∨
         (f = .provider ∧ a.1 = .error (.operational .provider "historical provider"))) ∧
        a.2 = .ok j.observation ∧ j.state = i.state ∧ RefusedAt i j x budget f) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (checkThenObserve h x budget) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold checkThenObserve
  refine .step (.validate_tree_job_stop_budget received positive prior host finish) ?_
  rintro _ _ _ _ ⟨j,kind,ret,rfl,stopped⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .done ⟨j,rfl,?_,rfl,congrArg Path.state stopped.retained.active,stopped⟩
  rcases kind with rfl | rfl
  · exact .inl ⟨rfl,ret⟩
  · exact .inr ⟨rfl,ret⟩

/-- Transfer to a new owner, try a pre-transfer ticket, then read the live
observation even after that expected refusal. No private projection. -/
def transferThenObserve (h : Handle) (ticket : Ticket) :
    IO (Except Error (Handle × Except Error Publication × Except Error Observation)) := do
  match ← checkpoint h with
  | .error e => return .error e
  | .ok cut =>
    let _ ← observe h
    match ← openCut cut with
    | .error e => return .error e
    | .ok fresh =>
      let _ ← openCut cut
      let answer ← install fresh ticket
      let visible ← observe fresh
      return .ok (fresh,answer,visible)

/-- The witness is for the actual public bind program. No caller hypothesis
that a later operation will succeed, or that a stale ticket fails. -/
theorem transferThenObserve_checked {memory sdk root h i s} (live : LiveAt memory sdk root h i s)
    (ticket : Ticket)
    (oldFrame : ∀ t, HandleSpent memory h t → HandleFrame memory h t)
    (cutFrame : ∀ cut t, CutSpent memory cut t → CutFrame memory cut t) :
    At (transferThenObserve h ticket) s (fun a t => ∃ final,
      (∃ fresh j, a = .ok (fresh,.error .stale,.ok i.observation) ∧
        final = Session.Owner.live root fresh j ∧ j.book = i.book ∧ j.rank = i.rank) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root h i) s (transferThenObserve h ticket) a final t) := by
  refine Session.Ready.run (owner := .live root h i) ?_ live
  unfold transferThenObserve
  refine .step .checkpoint_complete ?_
  rintro _ _ _ _ ⟨cut,j,rfl,book,rank,_,rfl,spent,observation,_,_⟩ checked
  have retired := CutAt.noTicket checked
  refine .step (.observe_transferred spent (oldFrame _ spent)) ?_
  rintro _ _ _ _ ⟨rfl,rfl,_⟩ _
  refine .step .openCut_complete ?_
  rintro _ _ _ _ ⟨fresh,rfl,rfl,consumed,_⟩ _
  refine .step (.openCut_transferred consumed (cutFrame _ _ consumed)) ?_
  rintro _ _ _ _ ⟨rfl,rfl,_⟩ _
  refine .step (.install_stale_without_nomination retired ticket none) ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨fresh,j,by rw [observation],rfl,book,rank⟩

/-- Probe the old owner only after reopen, then continue with the fresh
handle without using or replacing its checked state. -/
def reopenProbeAndObserve (old : Handle) : IO (Except Error (Handle × Except Error Retained × Observation)) := do
  match ← checkpoint old with
  | .error e => return .error e
  | .ok cut =>
    match ← openCut cut with
    | .error e => return .error e
    | .ok fresh =>
      let previous ← current old
      return (← observe fresh).map (fresh, previous, ·)

theorem reopenProbeAndObserve_checked {memory sdk root old i s inventory}
    (laws : memory.FrameLaws) (live : LiveAt memory sdk root old i s)
    (framed : SpentInventory.Holds inventory memory s) :
    At (reopenProbeAndObserve old) s (fun a t => ∃ (final : Session.Owner) (ledger : SpentInventory),
      (∃ cut fresh j, a = .ok (fresh,.error .closed,i.observation) ∧
        final = Session.Owner.live root fresh j ∧ j.book = i.book ∧ j.rank = i.rank ∧
        ledger = .cut cut :: .handle old :: inventory) ∧
      Session.Owns memory sdk final t ∧ ledger.Holds memory t ∧ List.Sublist inventory ledger ∧
      Session.FramedTrace memory sdk laws (.live root old i) inventory s (reopenProbeAndObserve old) a final ledger t) := by
  refine Session.FramedReady.run (owner := .live root old i) ?_ live framed
  unfold reopenProbeAndObserve
  refine .step (.command .live .checkpoint_complete) ?_
  rintro _ _ _ _ _ ⟨⟨cut,j,rfl,book,rank,_,rfl,_,observation,_,_⟩,rfl⟩ _ _
  refine .step (.command .cut .openCut_complete) ?_
  rintro _ _ _ _ _ ⟨⟨fresh,rfl,rfl,_,_⟩,rfl⟩ _ _
  refine .step (.probe (by simp [Session.retirement]) (.current old)) ?_
  rintro _ _ _ _ _ ⟨rfl,rfl,rfl⟩ _ _
  refine .step (.command .live .observe_complete) ?_
  rintro _ _ _ _ _ ⟨⟨rfl,rfl⟩,rfl⟩ _ _
  exact .done ⟨cut,fresh,j,by rw [observation]; rfl,rfl,book,rank,rfl⟩

def configureAfterReopen (old : Handle) (limits : Limits) : IO (Except Error (Handle × Observation)) := do
  match ← checkpoint old with
  | .error e => return .error e
  | .ok cut =>
    match ← openCut cut with
    | .error e => return .error e
    | .ok fresh =>
      match ← configure fresh limits with
      | .error e => return .error e
      | .ok () => return (← observe fresh).map (fresh, ·)

/-- The first report after reopen uses the original next invocation, and
the following observation exposes that report at the advanced index. -/
theorem configureAfterReopen_reported {memory sdk root old i s limits}
    (live : LiveAt memory sdk root old i s)
    (services : ∀ fresh j t, LiveAt memory sdk root fresh j t →
      j.book = i.book → j.invocation = i.invocation →
      DecisionStorage memory t fresh j (.configure limits) (configureDecision j limits) ∧
      Finalize memory t fresh j (.configure limits)) :
    At (configureAfterReopen old limits) s (fun a t => ∃ final,
      (∃ h j delivery, a = .ok (h,j.observation) ∧ final = Session.Owner.live root h j ∧
        j.invocation = i.invocation + 1 ∧
        j.observation.last = some ⟨i.invocation,some (SelectionProbe.Command.name (.configure limits)),
          j.generation,false,0,delivery⟩) ∧
      Session.Owns memory sdk final t ∧
      Session.Trace memory sdk (.live root old i) s (configureAfterReopen old limits) a final t) := by
  refine Session.Ready.run (owner := .live root old i) ?_ live
  unfold configureAfterReopen
  refine .step .checkpoint_complete ?_
  rintro _ _ _ _ ⟨cut,j,rfl,book,_,_,rfl,_,_,_,invocation,_⟩ _
  refine .step .openCut_complete ?_
  rintro _ _ t _ ⟨fresh,rfl,rfl,_,_⟩ reopened
  obtain ⟨storage,finish⟩ := services fresh j t reopened book invocation
  refine .step (.configure_complete storage finish) ?_
  rintro _ _ _ _ ⟨k,rfl,rfl,configured⟩ _
  obtain ⟨delivery,reported⟩ := configured.report
  refine .step .observe_complete ?_
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact .done ⟨fresh,k,delivery,rfl,rfl,reported.invocation.trans (congrArg (· + 1) invocation),
    by simpa only [Index.observation,invocation] using reported.last⟩

/-- A committed return identifies the installed observation and replay in
the actual return world, even if a configured sink failed to finish. -/
theorem replayOfCommit {memory sdk root h i s t ticket winner budget result}
    (live : LiveAt memory sdk root h i s) (chosen : NominatedAt h i ticket winner)
    (reads : InstallActorReadback memory h i s ticket winner budget)
    (ran : install h ticket budget s = .ok (.ok result) t) (commit : result.committed = true) :
    ∃ j, CommittedReplayAt h i j winner budget result t :=
  install_committed_replay live chosen reads ran commit

/-- A configured sink requires only the temporary read immediately following
this publication's terminal write. No law for arbitrary actor values is used. -/
theorem replayOfCommitWithSink {memory sdk root h i s t ticket winner budget result sink}
    (live : LiveAt memory sdk root h i s) (chosen : NominatedAt h i ticket winner)
    (mode : i.sink = some sink)
    (reads : ∀ ⦃ref written expected read done⦄,
      InstallActorWriteReached memory h i s ticket winner budget sink ref written expected →
      (ref.get : IO BranchProbe.Actor) written = .ok read done → read = expected)
    (ran : install h ticket budget s = .ok (.ok result) t) (commit : result.committed = true) :
    ∃ j, CommittedReplayAt h i j winner budget result t :=
  replayOfCommit live chosen (InstallActorReadback.of_some mode reads) ran commit

end Downstream.HistoricalValidator

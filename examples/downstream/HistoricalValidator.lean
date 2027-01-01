import Zcash.Validator.Historical.Proofs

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
      CheckHost memory sdk h j x path child source ∧ Finalize memory h j (checkCommand x)

/-- A nonempty original Sprout occurrence is checked on the actual public
submission, and the returned contender carries its checked source successor. -/
theorem checkOriginal_complete {memory sdk root h i s parent path input child}
    (live : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (edge : Valid sdk path.state input child) (original : HasOriginalPhgr path.state input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank input)
    (receiveStorage : DecisionStorage memory h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (cleanup : Finalize memory h i (.receive ⟨parent.rank,input⟩ wireRefusal))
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
    (receiveStorage : DecisionStorage memory h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input))
    (cleanup : Finalize memory h i (.receive ⟨rank,input⟩ wireRefusal))
    (validation : CheckSupply memory sdk root h path input child) :
    At (atRank h rank input) s (fun out t => ∃ r j,
      out = .ok r ∧ r.state = child ∧ r.source = some input ∧
      LiveAt memory sdk root h j t ∧ CheckedOriginalPhgr j path.state input) := by
  unfold atRank
  apply (retained_complete live represented).bind
  rintro _ u ⟨parent,rfl,parentRank,parentAt,ready⟩
  exact checkOriginal_complete ready parentAt edge original clock (parentRank.symm ▸ fresh)
    (parentRank.symm ▸ receiveStorage) (parentRank.symm ▸ cleanup) validation

private def firstOriginal (cfg : Config) (genesis : ByteArray) (input : Input) : IO (Except Error (Handle × Retained)) := do
  match ← openGenesis cfg genesis with
  | .error e => return .error e
  | .ok h => return (← atRank h 0 input).map (h, ·)

/-- Open from original genesis and check a first successor. Nonempty PHGR
work is covered separately at the parent where it occurs. -/
theorem firstOriginal_complete {memory : Memory} {sdk} {cfg : Config} {genesis} {input : Input} {child s}
    (genesisSource : Opening sdk cfg.profile genesis) (execution : cfg.execution = .local sdk) (quiet : cfg.sink = none)
    (keys : Parameters) (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, BranchProbe.RawLocalOpening.Opened refs keys sdk cfg.profile genesis p root t →
      memory.available t)
    (source : ∀ root, LocalHeader.GenesisSource cfg.profile genesis root → Valid sdk root input child)
    (clock : input.receivedAt < 2 ^ 64)
    (services : ∀ h i root t, LiveAt memory sdk root h i t →
      DecisionStorage memory h i (.receive ⟨0,input⟩ wireRefusal) (receiveDecision i 0 input) ∧
      Finalize memory h i (.receive ⟨0,input⟩ wireRefusal) ∧ CheckSupply memory sdk root h ⟨root,[]⟩ input child) :
    At (firstOriginal cfg genesis input) s (fun out t => ∃ h r j root,
      out = .ok (h,r) ∧ LocalHeader.GenesisSource cfg.profile genesis root ∧
      r.state = child ∧ r.source = some input ∧ LiveAt memory sdk root h j t) := by
  unfold firstOriginal
  apply (openGenesis_complete genesisSource execution quiet keys refs physical allocation).bind
  rintro _ u ⟨h,i,root,rfl,_,_,_,opened,_,represented,fresh,live⟩
  obtain ⟨wire,cleanup,spool⟩ := services h i root u live
  have edge := source root opened
  have checked : At (atRank h 0 input) u (fun out t => ∃ r k,
      out = .ok r ∧ r.state = child ∧ r.source = some input ∧ LiveAt memory sdk root h k t) := by
    unfold atRank
    apply (retained_complete live represented).bind
    rintro _ _ ⟨parent,rfl,parentRank,parentAt,ready⟩
    unfold checkOriginal
    apply (receive_complete ready parentAt edge clock (parentRank.symm ▸ fresh input)
      (parentRank.symm ▸ wire) (parentRank.symm ▸ cleanup)).bind
    rintro _ w ⟨submitted,j,rfl,bytes,_,_,before,received⟩
    have valid : Valid sdk root submitted.source child := bytes.symm ▸ edge
    obtain ⟨host,finish⟩ := spool submitted j w bytes before received valid
    refine (validate_complete before received valid host finish).weaken ?_
    rintro _ _ ⟨r,k,rfl,_,_,_,_,raw,state,_,after,_⟩
    exact ⟨r,k,rfl,state,raw.trans (congrArg some bytes),after⟩
  apply checked.bind
  rintro _ _ ⟨r,k,rfl,state,raw,after⟩
  exact At.pure ⟨h,r,k,root,rfl,opened,state,raw,after⟩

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
    (nominationStorage : DecisionStorage memory h i .plan (nominationDecision i))
    (nominationCleanup : Finalize memory h i .plan)
    (service : ∀ ticket j winner t (ready : LiveAt memory sdk root h j t) (picked : NominatedAt h j ticket winner),
      PublishHost memory sdk root h j winner ready.registry picked.chosen ∧
      Finalize memory h j (publicationCommand j winner)) :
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
  rintro _ w ⟨cut,l,rfl,book,rank,_,cutAt⟩
  apply (openCut_complete cutAt).bind
  rintro _ _ ⟨h',rfl,resumed⟩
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
      DecisionStorage memory h i (.receive ⟨rank,input⟩ wireRefusal) (receiveDecision i rank input) ∧
      Finalize memory h i (.receive ⟨rank,input⟩ wireRefusal) ∧ CheckSupply memory sdk root h path input child) :
    At (resumeOriginal cut rank input) s (fun out t => ∃ h r j,
      out = .ok (h,r) ∧ r.state = child ∧ r.source = some input ∧
      LiveAt memory sdk root h j t ∧ CheckedOriginalPhgr j path.state input) := by
  unfold resumeOriginal
  apply (openCut_complete cutAt).bind
  rintro _ u ⟨h,rfl,live⟩
  obtain ⟨wire,cleanup,spool⟩ := services h u live
  apply (atRank_complete live represented edge original clock fresh wire cleanup spool).bind
  rintro _ _ ⟨r,j,rfl,state,bytes,after,proof⟩
  exact At.pure ⟨h,r,j,rfl,state,bytes,after,proof⟩

end Downstream.HistoricalValidator

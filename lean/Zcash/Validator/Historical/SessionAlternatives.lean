import Zcash.Validator.Historical.SessionCustody
import Zcash.Validator.Historical.SessionReachability

namespace Zcash.Validator.Historical.Proofs.Session

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical (Job Receipt)
open WorkerReplay

/-- Canonical provider references and handle allocation. No hypothesis about
genesis initialization, the decoded block or the public return is included. -/
structure GenesisMedia (memory : Memory) (sdk : Deployment) (s : World) (cfg : Config) (raw : ByteArray) where
  refs : StartHost
  available : refs.live 9 s
  allocation : ∀ p root t, RawLocalOpening.Opened refs RawLocalOpening.canonicalKeys sdk cfg.profile raw p root t →
    ReadyToOpen memory cfg p root t

private theorem genesis_input_of_initialized {cfg : Config} {raw : ByteArray} {initial : State}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (genesis : LocalHeader.initializeGenesis cfg.profile raw = .ok initial) :
    LocalHeader.GenesisInput cfg.profile raw := by
  obtain ⟨configured,projection,obs,tree,original,merkle,origin,observed,limit,nonempty,_⟩ :=
    LocalHeader.initializeGenesis_sound genesis
  obtain ⟨plan,txs,wire,framed,transactions,assembly⟩ := original
  have project : projection = plan.project LocalHeader.sha LocalHeader.blake := by
    unfold MixedBlockProjection.Plan.project
    rw [transactions.projected]
    exact assembly
  clear assembly
  subst projection
  obtain ⟨_,_,_,header,fingerprint,parent,deployment,_⟩ := origin
  exact ⟨configured,deployment,size,plan,wire,framed,nonempty,⟨header,fingerprint,parent⟩,
    obs,tree,merkle,observed,limit⟩

set_option maxHeartbeats 600000 in
private theorem opening_of_gates {sdk : Deployment} {cfg : Config} {raw initial}
    (execution : cfg.execution = .local sdk)
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (selected : cfg.execution.checkProfile cfg.profile = .ok ())
    (genesis : LocalHeader.initializeGenesis cfg.profile raw = .ok initial)
    (sprout : ConcreteSprout.checkProfile cfg.profile = true)
    (sapling : ConcretePedersen.checkProfile cfg.profile = true) : Opening sdk cfg.profile raw := by
  have sproutFields := Zcash.Pools.Sprout.NoteTree.emptyMatches_iff.mp sprout
  have saplingFields : cfg.profile.consensus.genesis.emptySaplingRoot =
      Zcash.Pools.Sapling.Statement.encodeBase
        Zcash.Primitives.Pedersen.Protocol.emptyRoots[Zcash.Pools.Sapling.NoteTree.depth] ∧
      cfg.profile.consensus.genesis.emptySaplingFrontier = Zcash.Pools.Sapling.NoteTree.Codec.encode none :=
    of_decide_eq_true sapling
  refine ⟨genesis_input_of_initialized size genesis,⟨sproutFields.1,sproutFields.2,saplingFields.1,saplingFields.2⟩,?_⟩
  rw [execution] at selected
  unfold ExecutionConfig.checkProfile at selected
  cases era : eraAt cfg.profile.consensus 0 with
  | none => simp [era] at selected
  | some active =>
    have policy : (ExecutionConfig.local sdk).supportsEra active = true := by
      cases allowed : (ExecutionConfig.local sdk).supportsEra active <;> simp [era,allowed] at selected ⊢
    exact ⟨active,(eraAt_matches_source _ _).symm.trans era,(RawLocalOpening.supportsEra_iff _ _).mp policy⟩

theorem openGenesis_supply {memory sdk s} {cfg : Config} {raw}
    (execution : cfg.execution = .local sdk)
    (host : Opening sdk cfg.profile raw → Nonempty (GenesisMedia memory sdk s cfg raw)) :
    HasSupply memory sdk s .start (openGenesis cfg raw) := by
  by_cases size : raw.size ≤ Zcash.Types.maxBlockBytes
  · cases selected : cfg.execution.checkProfile cfg.profile with
    | error cause => exact ⟨_,.openGenesis_configuration_refused size selected⟩
    | ok result =>
      cases result
      cases genesis : LocalHeader.initializeGenesis cfg.profile raw with
      | error cause => exact ⟨_,.openGenesis_genesis_refused size selected genesis⟩
      | ok initial =>
        cases sprout : ConcreteSprout.checkProfile cfg.profile with
        | false => exact ⟨_,.openGenesis_cache_refused size selected genesis (.sprout sprout)⟩
        | true =>
          cases sapling : ConcretePedersen.checkProfile cfg.profile with
          | false => exact ⟨_,.openGenesis_cache_refused size selected genesis (.sapling sprout sapling)⟩
          | true =>
            have source := opening_of_gates execution size selected genesis sprout sapling
            obtain ⟨media⟩ := host source
            exact ⟨_,Supply.openGenesis_canonical source execution media.refs media.available media.allocation⟩
  · exact ⟨_,.openGenesis_oversize cfg raw (Nat.lt_of_not_ge size)⟩

/-- Raw handle operations. These constructors do not distinguish fresh,
stale, sufficient, successful, failing or otherwise classified arguments. -/
inductive HandleCall : Type → Type where
  | receive (parent : Retained) (input : Input) : HandleCall Submission
  | residual (x : Submission) : HandleCall (List Job)
  | validate (x : Submission) (budget : Nat) : HandleCall Retained
  | validateHybrid (x : Submission) (receipts : List Receipt) (budget : Nat) : HandleCall Retained
  | retained (rank : Nat) : HandleCall Retained
  | current : HandleCall Retained
  | nominate : HandleCall Ticket
  | install (ticket : Ticket) (budget : Option Nat) : HandleCall Publication
  | rewind (target : Retained) : HandleCall Publication
  | configure (limits : Limits) : HandleCall Unit
  | observe : HandleCall Observation
  | checkpoint : HandleCall CheckedCut
  | close : HandleCall Unit

def HandleCall.run (h : Handle) : {α : Type} → HandleCall α → IO (Except Error α)
  | _, .receive parent input => Historical.receive h parent input
  | _, .residual x => Historical.residual h x
  | _, .validate x budget => Historical.validate h x budget
  | _, .validateHybrid x receipts budget => Historical.validateHybrid h x receipts budget
  | _, .retained rank => Historical.retained h rank
  | _, .current => Historical.current h
  | _, .nominate => Historical.nominate h
  | _, .install ticket budget => Historical.install h ticket budget
  | _, .rewind target => Historical.rewind h target
  | _, .configure limits => Historical.configure h limits
  | _, .observe => Historical.observe h
  | _, .checkpoint => Historical.checkpoint h
  | _, .close => Historical.close h

inductive CutCall : Type → Type where
  | openCut : CutCall Handle
  | close : CutCall Unit

def CutCall.run (cut : CheckedCut) : {α : Type} → CutCall α → IO (Except Error α)
  | _, .openCut => Historical.openCut cut
  | _, .close => CheckedCut.close cut

/-- Typed syntax for a raw public call and its exact underlying IO action.
The same syntax is used after a close and across both transfers. -/
inductive Command : Type → Type 1 where
  | openGenesis (cfg : Config) (raw : ByteArray) : Command Handle
  | handle (h : Handle) (call : HandleCall α) : Command α
  | cut (cut : CheckedCut) (call : CutCall α) : Command α

def Command.run : {α : Type} → Command α → IO (Except Error α)
  | _, .openGenesis cfg raw => Historical.openGenesis cfg raw
  | _, .handle h call => call.run h
  | _, .cut token call => call.run token

private theorem HandleCall.spent {α} (call : HandleCall α) (h : Handle) :
    ∃ answer, SpentProbe (.handle h) (call.run h) answer := by
  cases call with
  | receive parent input => exact ⟨_,.receive h parent input⟩
  | residual x => exact ⟨_,.residual h x⟩
  | validate x budget => exact ⟨_,.validate h x budget⟩
  | validateHybrid x receipts budget => exact ⟨_,.validateHybrid h x receipts budget⟩
  | retained rank => exact ⟨_,.retained h rank⟩
  | current => exact ⟨_,.current h⟩
  | nominate => exact ⟨_,.nominate h⟩
  | install ticket budget => exact ⟨_,.install h ticket budget⟩
  | rewind target => exact ⟨_,.rewind h target⟩
  | configure limits => exact ⟨_,.configure h limits⟩
  | observe => exact ⟨_,.observe h⟩
  | checkpoint => exact ⟨_,.checkpoint h⟩
  | close => exact ⟨_,.closeHandle h⟩

private theorem CutCall.spent {α} (call : CutCall α) (cut : CheckedCut) :
    ∃ answer, SpentProbe (.cut cut) (call.run cut) answer := by
  cases call with
  | openCut => exact ⟨_,.openCut cut⟩
  | close => exact ⟨_,.closeCut cut⟩

/-- Supported local command arguments and *reached* physical media. Pure
retained/receipt/ticket association has no dependency on file operations.
No live services are required for an archived spent handle. -/
def HandleCall.Environment (memory : Memory) (sdk : Deployment) (s : World) (root : State)
    (h : Handle) (i : Index) : {α : Type} → HandleCall α → Prop
  | _, .receive token input => RetainedDomain h i token ∧ ReceiveServices memory s h i token input
  | _, .rewind token => RetainedDomain h i token ∧ RewindServices memory s sdk root h i token
  | _, .validate x budget => SubmissionDomain h i x ∧ ValidateServices memory s h i x budget
  | _, .validateHybrid x receipts budget => receipts = [] →
      SubmissionDomain h i x ∧ ValidateServices memory s h i x budget
  | _, .nominate => NominateServices memory s h i
  | _, .configure limits => ConfigureServices memory s h i limits
  | _, .install ticket budget => InstallServices memory s sdk root h i ticket budget
  | _, .close => HandleCloseHost memory h i s
  | _, .residual _ | _, .retained _ | _, .current | _, .observe | _, .checkpoint => True

def CutCall.Environment (memory : Memory) (s : World) (cut : CheckedCut) (i : Index) :
    {α : Type} → CutCall α → Prop
  | _, .openCut => True
  | _, .close => CutCloseHost memory cut i s

/-- One working owner, plus a disjoint ledger of previously retired handles
and cuts. Commands may target the working owner or probe a spent entry;
other independently live handles and a second genesis opening are not
operations on this sequential session. -/
def Environment (memory : Memory) (sdk : Deployment) (laws : memory.FrameLaws)
    (s : World) (owner : Owner) (ledger : SpentInventory) : {α : Type} → Command α → Prop
  | _, .openGenesis cfg raw => owner = .start ∧ ledger = [] ∧ cfg.execution = .local sdk ∧
      (Opening sdk cfg.profile raw → Nonempty (GenesisMedia (ledger.scope memory laws) sdk s cfg raw))
  | _, .handle h call =>
      ((∃ root i, owner = .live root h i) ∨ .handle h ∈ ledger) ∧
      ∀ root i, owner = .live root h i → call.Environment (ledger.scope memory laws) sdk s root h i
  | _, .cut token call =>
      ((∃ root i, owner = .cut root token i) ∨ .cut token ∈ ledger) ∧
      ∀ root i, owner = .cut root token i → call.Environment (ledger.scope memory laws) s token i

/-- Provenance of newly issued same-owner capabilities. An error never
produces a token. The result still identifies the surviving working cell. -/
def HandleCall.Issues (root : State) (h : Handle) :
    {α : Type} → HandleCall α → Except Error α → Owner → Prop
  | _, .receive .. => Delivered root h (ReceiptOrigin h)
  | _, .current | _, .retained _ | _, .validate .. | _, .validateHybrid .. =>
      Delivered root h (RetainedDomain h)
  | _, .nominate => Delivered root h fun j ticket => ∃ winner, NominatedAt h j ticket winner
  | _, .residual _ | _, .install .. | _, .configure _ | _, .observe | _, .rewind _
  | _, .checkpoint | _, .close => fun _ _ => True

def Command.Issues (owner : Owner) (ledger : SpentInventory) :
    {α : Type} → Command α → Except Error α → Owner → SpentInventory → Prop
  | _, .handle h call => fun out next after =>
      ∀ root i, owner = .live root h i →
        call.Issues root h out next ∧ after = retirement ledger owner next
  | _, .openGenesis .. | _, .cut .. => fun _ _ _ => True

private theorem unconstrained {memory sdk s owner α} {command : IO (Except Error α)}
    (service : HasSupply memory sdk s owner command) :
    Supplies memory sdk s owner command (fun _ _ => True) := by
  obtain ⟨_,supply⟩ := service
  exact ⟨_,supply,fun _ _ _ _ => trivial⟩

private theorem HandleCall.supply {memory sdk root h i s α} (call : HandleCall α)
    (live : LiveAt memory sdk root h i s) (parent : CheckDomain i) (slot : ElectionDomain i)
    (ranks : RankCoordinates i) (host : call.Environment memory sdk s root h i) :
    Supplies memory sdk s (.live root h i) (call.run h) (call.Issues root h) := by
  cases call with
  | receive token input => exact receive_supply live host.1 host.2
  | residual x => exact unconstrained ⟨_,.residual_local x⟩
  | validate x budget => exact validate_supply live host.1 parent host.2
  | validateHybrid x receipts budget =>
    by_cases empty : receipts = []
    · subst receipts
      exact validate_supply live (host rfl).1 parent (host rfl).2
    · refine ⟨_,.validateHybrid_nonempty empty budget,?_⟩
      rintro _ _ _ ⟨⟨supported,stale⟩,rfl⟩
      by_cases fresh : SubmissionFresh h i x
      · rw [supported fresh]; exact Delivered.error
      · rw [stale fresh]; exact Delivered.error
  | retained rank =>
    cases hit : Selection.findTip i.book rank with
    | none => exact ⟨_,.retained_absent hit,by rintro _ _ _ ⟨rfl,rfl⟩; exact Delivered.error⟩
    | some tip =>
      obtain ⟨n,path⟩ := tip
      have same := findTip_rank hit
      dsimp only at same
      subst n
      refine ⟨_,.retained_complete hit,?_⟩
      rintro _ _ _ ⟨_,rfl,_,token,rfl⟩
      exact Delivered.ok (retainedDomain_of_issued token)
  | current =>
    refine ⟨_,.current_complete,?_⟩
    rintro _ _ _ ⟨_,rfl,token,rfl⟩
    exact Delivered.ok (retainedDomain_of_current token live ranks.active)
  | nominate => exact nominate_supply host
  | install ticket budget => exact unconstrained (install_supply live slot host)
  | rewind target => exact unconstrained (rewind_supply live host.1 host.2)
  | configure limits => exact unconstrained (configure_supply host)
  | observe => exact unconstrained ⟨_,.observe_complete⟩
  | checkpoint => exact unconstrained ⟨_,.checkpoint_complete⟩
  | close => exact unconstrained ⟨_,.close_live host⟩

/-- Exhaust the raw command and its actual prior owner. Every live case
constructs the existing `Supply` with its exact effect; the retirement
ledger handles probes without replaying or restoring an old owner. -/
theorem command_supply {memory sdk laws owner ledger s α} (command : Command α)
    (owned : Owns memory sdk owner s) (framed : ledger.Holds memory s)
    (initial : owner.Founded) (slot : owner.Elected) (custody : owner.Custody)
    (host : Environment memory sdk laws s owner ledger command) :
    ∃ effect, FramedSupply memory sdk laws ledger s owner command.run effect ∧
      ∀ out next after t, effect out next after t → command.Issues owner ledger out next after := by
  cases command with
  | openGenesis cfg raw =>
    obtain ⟨rfl,rfl,selected,physical⟩ := host
    obtain ⟨_,supply⟩ := openGenesis_supply selected physical
    exact ⟨_,.command .start supply,fun _ _ _ _ _ => trivial⟩
  | handle h call =>
    obtain ⟨available,physical⟩ := host
    by_cases active : ∃ root i, owner = .live root h i
    · obtain ⟨root,i,rfl⟩ := active
      have read := LiveAt.registryRead owned initial
      have parent : CheckDomain i := fun _ _ hit input => read.retained _ (findTip_member hit) input
      obtain ⟨_,supply,issued⟩ := call.supply (LiveAt.inInventory owned framed) parent slot custody (physical root i rfl)
      refine ⟨_,.command .live supply,?_⟩
      intro out next after t result _ _ eq
      cases eq
      exact ⟨issued out next t result.1,result.2⟩
    · obtain ⟨_,probe⟩ := call.spent h
      exact ⟨_,.probe (available.resolve_left active) probe,
        fun _ _ _ _ _ root i eq => (active ⟨root,i,eq⟩).elim⟩
  | cut token call =>
    obtain ⟨available,physical⟩ := host
    rcases available with ⟨root,i,rfl⟩ | member
    · cases call with
      | openCut => exact ⟨_,.command .cut .openCut_complete,fun _ _ _ _ _ => trivial⟩
      | close => exact ⟨_,.command .cut (.close_cut (physical root i rfl)),fun _ _ _ _ _ => trivial⟩
    · obtain ⟨_,probe⟩ := call.spent token
      exact ⟨_,.probe member probe,fun _ _ _ _ _ => trivial⟩

/-- A finite adaptive program, with no Hoare triples hidden in its syntax.
The continuation sees the real public `Except`, including a noncommitting
publication or a failed optional delivery. -/
inductive Program (β : Type) : Type 1 where
  | done (value : β)
  | step {α : Type} (command : Command α) (next : Except Error α → Program β)

def Program.runIO {β : Type} : Program β → IO β
  | .done value => pure value
  | .step command next => command.run >>= fun out => (next out).runIO

/-- Supportedness asks for the primitive environment of the next raw
command at the actual reached owner and world. In the suffix obligation
`FramedSupply` is universally quantified, not supplied by the caller;
its derived footprint can be used to bind capabilities returned earlier. -/
inductive Program.Ready (memory : Memory) (sdk : Deployment) (laws : memory.FrameLaws) {β : Type}
    (post : β → Owner → SpentInventory → World → Prop) :
    Owner → SpentInventory → World → Program β → Prop where
  | done {owner ledger s value} (finished : post value owner ledger s) : Ready memory sdk laws post owner ledger s (.done value)
  | step {owner ledger s α} {command : Command α} {next : Except Error α → Program β}
      (physical : Environment memory sdk laws s owner ledger command)
      (suffix : ∀ effect (_derived : FramedSupply memory sdk laws ledger s owner command.run effect)
        out owner' ledger' t, command.run s = .ok out t → effect out owner' ledger' t →
        Owns memory sdk owner' t → ledger'.Holds memory t → owner'.Custody → owner.Preserves owner' →
        command.Issues owner ledger out owner' ledger' → Ready memory sdk laws post owner' ledger' t (next out)) :
      Ready memory sdk laws post owner ledger s (.step command next)

theorem FramedSupply.founded {memory sdk laws owner ledger s α} {act : IO (Except Error α)}
    {effect out next after t} (step : FramedSupply memory sdk laws ledger s owner act effect)
    (result : effect out next after t) (initial : owner.Founded) : next.Founded := by
  cases step with
  | command _ supply => exact supply.founded initial result.1
  | probe => exact result.2.1.symm ▸ initial

/-- Derive the branch at each bind, threading the immutable origin and
the saved election of every surviving live or suspended owner. -/
theorem Program.run {memory sdk laws β owner ledger s program} {post : β → Owner → SpentInventory → World → Prop}
    (ready : Program.Ready memory sdk laws post owner ledger s program)
    (owned : Owns memory sdk owner s) (framed : ledger.Holds memory s) (initial : owner.Founded)
    (slot : owner.Elected) (custody : owner.Custody) :
    At program.runIO s (fun a t => ∃ final ledger', post a final ledger' t ∧ final.Founded ∧ final.Elected ∧
      final.Custody ∧ final.Interpreted ∧
      Owns memory sdk final t ∧ ledger'.Holds memory t ∧ List.Sublist ledger ledger' ∧
        FramedTrace memory sdk laws owner ledger s program.runIO a final ledger' t) := by
  induction ready with
  | done finish =>
    exact At.pure ⟨_,_,finish,initial,slot,custody,owned.interpreted initial,owned,framed,List.Sublist.refl _,.done owned framed⟩
  | @step prior frame start α command next physical _ ih =>
    obtain ⟨_,supply,issues⟩ := command_supply command owned framed initial slot custody physical
    obtain ⟨out,t,ran,owner',ledger',effect,after,kept,extendsFrame⟩ := supply.run owned framed
    obtain ⟨carried,preserved⟩ := supply.custody custody owned framed effect after kept
    change At (command.run >>= fun result => (next result).runIO) start _
    apply bind_at ran
    refine (ih _ supply out owner' ledger' t ran effect after kept carried preserved
      (issues _ _ _ _ effect) after kept (supply.founded effect initial) (supply.elected slot effect) carried).weaken ?_
    rintro a u ⟨final,ledger',accepted,origin,elected,ranks,read,cert,inventoryAt,monotone,tail⟩
    exact ⟨final,ledger',accepted,origin,elected,ranks,read,cert,inventoryAt,extendsFrame.trans monotone,
      .step owned framed supply ran effect extendsFrame tail⟩

theorem Program.readback {memory sdk laws β owner ledger s program a t}
    {post : β → Owner → SpentInventory → World → Prop}
    (ready : Program.Ready memory sdk laws post owner ledger s program)
    (owned : Owns memory sdk owner s) (framed : ledger.Holds memory s)
    (initial : owner.Founded) (slot : owner.Elected) (custody : owner.Custody) (observed : program.runIO s = .ok a t) :
    ∃ final ledger', post a final ledger' t ∧ final.Founded ∧ final.Elected ∧ final.Custody ∧ final.Interpreted ∧
      Owns memory sdk final t ∧ ledger'.Holds memory t ∧ List.Sublist ledger ledger' ∧
        FramedTrace memory sdk laws owner ledger s program.runIO a final ledger' t := by
  obtain ⟨_,_,ran,result⟩ := Program.run ready owned framed initial slot custody
  rw [observed] at ran
  cases ran
  exact result

end Zcash.Validator.Historical.Proofs.Session

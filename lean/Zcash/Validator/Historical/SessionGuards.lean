import Zcash.Validator.Historical.Reception

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "receptionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.Reception 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

/-- The nonduplicate check-at refusals, before any checker or attempt row.
A missing notice and an associated notice with no retained parent are
separate selection decisions. -/
inductive CheckAtGuard (book : Selection.Book) (rank : Nat) (source : Input) : Selection.Status → Prop
  | unknownParent (unretained : Selection.findTip book rank = none)
      (missing : book.notices.lookup rank = none) : CheckAtGuard book rank source .unknownParent
  | stale {notice} (unretained : Selection.findTip book rank = none)
      (registered : book.notices.lookup rank = some notice)
      (incompatible : ¬ Selection.AttemptFor notice source) : CheckAtGuard book rank source .stale
  | pending {notice} (unretained : Selection.findTip book rank = none)
      (registered : book.notices.lookup rank = some notice)
      (associated : Selection.AttemptFor notice source)
      (missing : Selection.findTip book notice.parent = none) : CheckAtGuard book rank source .pending

theorem CheckAtGuard.checkedAt {book rank source status}
    (guard : CheckAtGuard book rank source status) :
    Selection.checkedAt book rank (BranchProbe.LocalSource.candidate source) = .error status := by
  cases guard with
  | unknownParent unretained missing =>
    simp [Selection.checkedAt, unretained, missing]; rfl
  | stale unretained registered incompatible =>
    simp [Selection.checkedAt, BranchProbe.LocalSource.candidate, unretained, registered, incompatible]; rfl
  | pending unretained registered associated missing =>
    simp [Selection.checkedAt, BranchProbe.LocalSource.candidate, unretained, registered, associated, missing]; rfl

/-- A fresh owner passes the outer ownership test and reaches selection and
reporting. The run (including notices, tips, saved nomination and refusal
log) is unchanged, but invocation and delivery observations are updated. -/
theorem validate_checkAt_guard {memory sdk root h i s x status} (live : LiveAt memory sdk root h i s)
    (issued : SubmissionFresh h i x) (guard : CheckAtGuard i.book x.rank x.source status) (budget : Nat)
    (flag : FlagRead memory s h i (checkWith x budget)) (finish : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      ReportOnly i j (checkWith x budget) ∧ out = .error (statusError status)) := by
  obtain ⟨l,cell,old⟩ := live.storage
  let found := if status == .stale then none else some x.rank
  have bad := guard.checkedAt
  have execute : ∀ context spool failed t,
      TypedSelection.execute i.provider context spool failed i.run (checkWith x budget) t =
        .ok ⟨some i.run,status,found,0,false,none⟩ t := by
    intro ctx spool failed t
    cases guard <;>
      simp [found, checkWith, TypedSelection.execute, SelectionProbe.perform, Selection.completeM, bad,
        bindIO, EST.bind, pureIO] <;> rfl
  have answer : (historical% checkResult) h x budget i.run ⟨some i.run,status,found,0,false,none⟩ =
      .error (statusError status) := by cases guard <;> rfl
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry cell old.2.1 ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have owned : (historical% owns) h i.book x u = .ok true v := by
    unfoldHistorical owns
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
      rw [issued.owner]; exact lifted key
    simp only [issued.generation, issued.revision, bindIO, EST.bind, ptr, beq_self_eq_true,
      Index.generation, Index.revision, pureIO, Bool.and_self]
  apply bind_at owned
  simp only [↓reduceIte,List.isEmpty_nil,Bool.not_true]
  have notPlanning : (checkWith x budget).name ≠ "workPlan" := by
    change "workCheck" ≠ "workPlan"
    decide
  have done : At ((historical% checked) l i.run (checkWith x budget) ((historical% checkResult) h x budget)) v
      (fun pair w => WriteAt memory (handleCell h).mutex l pair.1 w ∧ ∃ j, SelectedAt j pair.1 ∧
        ReportOnly i j (checkWith x budget) ∧
        pair.2 = (historical% checkResult) h x budget i.run ⟨some i.run,status,found,0,false,none⟩) :=
    (receptionPrivate% reportOnly_at) old (SelectedLock.compared cell old lock key transfer)
      (memory.available_of transfer ready) notPlanning execute flag finish
  refine done.weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,selected,record,ret⟩
  exact ⟨held,fun _ stored _ => ⟨j,(receptionPrivate% ReportOnly.live) record live stored selected,
    record,ret.trans answer⟩⟩

/-- Receipt identity does not include the clock. This records a repeated
notice whose original receipt time is strictly later than this submission's
clock, without giving the stronger check-ready `ReceivedAt` certificate. -/
structure EarlierReceipt (i : Index) (rank parent : Nat) (input : Input) : Prop where
  sameRank : Selection.first i.book ⟨parent,input⟩ = some rank
  unretained : Selection.findTip i.book rank = none
  earlier : ∃ original, i.book.notices.lookup rank = some ⟨parent,original⟩ ∧
    input.raw = original.raw ∧ input.receivedAt < original.receivedAt

theorem EarlierReceipt.guard {i rank parent input} (receipt : EarlierReceipt i rank parent input) :
    CheckAtGuard i.book rank input .stale := by
  obtain ⟨original,registered,_,before⟩ := receipt.earlier
  exact .stale receipt.unretained registered (fun associated => Nat.not_le_of_lt before associated.2.1)

theorem EarlierReceipt.notReceived {h i x path} (receipt : EarlierReceipt i x.rank x.parent x.source) :
    ¬ ReceivedAt h i x path := by
  intro received
  obtain ⟨c,a,ready⟩ := received.residualReady.2
  change Selection.checkedAt i.book x.rank (BranchProbe.LocalSource.candidate x.source) = .ok (c,a) at ready
  rw [receipt.guard.checkedAt] at ready
  cases ready

/-- A backdated repeat still issues an owned submission at the original
rank. It preserves the selection run and reports a separate reception. -/
theorem receive_earlier {memory sdk root h i s parent path input rank}
    (live : LiveAt memory sdk root h i s) (retained : RetainedAt h i parent path)
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
    (earlier : EarlierReceipt i rank parent.rank input)
    (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ x j,
      out = .ok x ∧ x.parent = parent.rank ∧ x.source = input ∧ x.rank = rank ∧
      LiveAt memory sdk root h j t ∧ ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧
      SubmissionFresh h j x ∧ EarlierReceipt j x.rank x.parent x.source) := by
  obtain ⟨size,_,decoded⟩ := framed
  refine (receive_existing live retained size clock (.repeated decoded earlier.sameRank) flag finish).weaken ?_
  rintro out t ⟨j,live,report,x,issued,fresh,parentEq,source,ordinal⟩
  refine ⟨x,j,issued,parentEq,source,ordinal,live,report,fresh,?_⟩
  refine ⟨?_,?_,?_⟩
  · simpa only [Index.book, report.run, parentEq, source, ordinal] using earlier.sameRank
  · simpa only [Index.book, report.run, ordinal] using earlier.unretained
  · simpa only [Index.book, report.run, parentEq, source, ordinal] using earlier.earlier

/-- This stale result is produced by check-at, not by an obsolete owner
key, generation or revision. The check is nevertheless reported. -/
theorem validate_earlier {memory sdk root h i s x} (live : LiveAt memory sdk root h i s)
    (issued : SubmissionFresh h i x) (earlier : EarlierReceipt i x.rank x.parent x.source) (budget : Nat)
    (flag : FlagRead memory s h i (checkWith x budget)) (finish : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      ReportOnly i j (checkWith x budget) ∧ out = .error .stale) :=
  validate_checkAt_guard live issued earlier.guard budget flag finish

/-- Consecutive public commands: the earlier receipt succeeds, but validation
of that very token reports stale with no checker attempt. The host premises
provide the flag read and cleanup/delivery of each reached invocation. -/
theorem receive_validate_earlier {memory sdk root h i s parent path input rank}
    (live : LiveAt memory sdk root h i s) (retained : RetainedAt h i parent path)
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
    (earlier : EarlierReceipt i rank parent.rank input)
    (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) (budget : Nat)
    (check : ∀ x j t, LiveAt memory sdk root h j t → SubmissionFresh h j x → EarlierReceipt j x.rank x.parent x.source →
      ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) →
      FlagRead memory t h j (checkWith x budget) ∧ Finalize memory t h j (checkWith x budget)) :
    At (do
      match ← receive h parent input with
      | .error e => return .error e
      | .ok x => validate h x budget) s (fun out t => ∃ x j k,
      x.source = input ∧ x.parent = parent.rank ∧ x.rank = rank ∧
      SubmissionFresh h j x ∧ EarlierReceipt j x.rank x.parent x.source ∧
      ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧ ReportOnly j k (checkWith x budget) ∧
      LiveAt memory sdk root h k t ∧ out = .error .stale) := by
  apply (receive_earlier live retained framed clock earlier flag finish).bind
  rintro out t ⟨x,j,rfl,parentEq,source,ordinal,after,reported,owned,backdated⟩
  obtain ⟨read,cleanup⟩ := check x j t after owned backdated reported
  exact (validate_earlier after owned backdated budget read cleanup).weaken
    (by rintro _ _ ⟨k,live,reportedCheck,stale⟩
        exact ⟨x,j,k,source,parentEq,ordinal,owned,backdated,reported,reportedCheck,live,stale⟩)

/-- The caller-size refusal precedes startup and performs no IO. -/
theorem openGenesis_oversize (cfg : Config) (raw : ByteArray) (s : World)
    (large : Zcash.Types.maxBlockBytes < raw.size) :
    At (openGenesis cfg raw) s (fun out t => out = .error (.malformed .caller "genesis bytes") ∧ t = s) := by
  exact ⟨_,s,by simp [openGenesis, large, pureIO],rfl,rfl⟩

/-- The facade maps a genesis wire error to its representation category;
other genesis failures preserve the originating genesis cause. -/
def genesisRefusal : LocalHeader.Error → Error
  | .projection (.wire cause) => blockWireError cause
  | cause => .genesis cause

private def startupRefusal : LocalStartupError → Error
  | .genesis cause => genesisRefusal cause
  | cause => .unsupported .deployment cause.message

private theorem openGenesis_startup_refused {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (bad : initializeLocal cfg.execution cfg.profile raw = .error cause) :
    At (openGenesis cfg raw) s (fun out t => out = .error (startupRefusal cause) ∧ t = s) := by
  have started : (BranchProbe.startLocal Ironwood.LocalDecision.check cfg.execution cfg.profile raw).toBaseIO s =
      .mk (.ok (.error cause)) s := by
    simp [BranchProbe.startLocal, bad, EIO.toBaseIO, pureIO]
  have reached := lifted started
  refine ⟨_,s,?_,rfl,rfl⟩
  simp only [openGenesis, Nat.not_lt_of_ge size, ↓reduceIte, bindIO, EST.bind, reached]
  cases cause with
  | configuration err => rfl
  | genesis err => cases err with
    | projection err => cases err <;> rfl
    | _ => rfl
  | _ => rfl

/-- The two cache checks run only after successful configuration and
genesis initialization, in the same order as the local worker. -/
inductive CacheRefusal (cfg : Config) : LocalStartupError → Prop where
  | sprout (bad : ConcreteSprout.checkProfile cfg.profile = false) : CacheRefusal cfg .sproutProfile
  | sapling (sprout : ConcreteSprout.checkProfile cfg.profile = true)
      (bad : ConcretePedersen.checkProfile cfg.profile = false) : CacheRefusal cfg .saplingProfile

theorem openGenesis_cache_refused {cfg : Config} {raw : ByteArray} {s : World} {initial cause}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (selected : cfg.execution.checkProfile cfg.profile = .ok ())
    (genesis : LocalHeader.initializeGenesis cfg.profile raw = .ok initial)
    (bad : CacheRefusal cfg cause) :
    At (openGenesis cfg raw) s (fun out t => out = .error (.unsupported .deployment cause.message) ∧ t = s) := by
  cases bad with
  | sprout fail =>
    apply openGenesis_startup_refused (cause := .sproutProfile) size
    simp [initializeLocal, selected, genesis, fail, Except.mapError, bind, Except.bind]; rfl
  | sapling ok fail =>
    apply openGenesis_startup_refused (cause := .saplingProfile) size
    simp [initializeLocal, selected, genesis, ok, fail, Except.mapError, bind, Except.bind]; rfl

/-- The selected execution policy does not cover the configured genesis
era. No provider or handle is opened, regardless of the raw genesis. -/
theorem openGenesis_configuration_refused {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (bad : cfg.execution.checkProfile cfg.profile = .error cause) :
    At (openGenesis cfg raw) s (fun out t =>
      out = .error (.unsupported .deployment (LocalStartupError.configuration cause).message) ∧ t = s) :=
  openGenesis_startup_refused (cause := .configuration cause) size
    (by simp [initializeLocal, bad, Except.mapError, bind, Except.bind])

/-- A pure genesis check refusal after the configuration gate. No
provider or handle is opened and the entry world is preserved. -/
theorem openGenesis_genesis_refused {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (selected : cfg.execution.checkProfile cfg.profile = .ok ())
    (bad : LocalHeader.initializeGenesis cfg.profile raw = .error cause) :
    At (openGenesis cfg raw) s (fun out t => out = .error (genesisRefusal cause) ∧ t = s) :=
  openGenesis_startup_refused (cause := .genesis cause) size
    (by simp [initializeLocal, selected, bad, Except.mapError, bind, Except.bind])

/-- An invalid consensus deployment is distinct from execution-policy
unsupportedness. This is the genesis profile gate after policy selection. -/
theorem openGenesis_invalid_deployment {cfg : Config} {raw : ByteArray} {s : World}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (selected : cfg.execution.checkProfile cfg.profile = .ok ())
    (invalid : Zcash.Network.Historical.validDeployment cfg.profile = false) :
    At (openGenesis cfg raw) s (fun out t => out = .error (.genesis (.genesis .profile)) ∧ t = s) :=
  openGenesis_genesis_refused (cause := .genesis .profile) size selected
    (by simp only [LocalHeader.initializeGenesis, invalid, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind]; rfl)

/-- A buffer other than the configured original fails association before
the decoder can classify its bytes. -/
theorem openGenesis_unbound_bytes {cfg : Config} {raw : ByteArray} {s : World}
    (size : raw.size ≤ Zcash.Types.maxBlockBytes)
    (selected : cfg.execution.checkProfile cfg.profile = .ok ())
    (deployment : Zcash.Network.Historical.validDeployment cfg.profile = true)
    (different : EthLib.Base.hexBytes? cfg.profile.consensus.genesis.rawHex.toList ≠ some raw) :
    At (openGenesis cfg raw) s (fun out t => out = .error (.genesis (.genesis .profile)) ∧ t = s) :=
  openGenesis_genesis_refused (cause := .genesis .profile) size selected
    (by simp only [LocalHeader.initializeGenesis, deployment, size, different, ↓reduceIte,
      pure, Except.pure, bind, Except.bind]; rfl)

/-- The pre-decoder conditions for the original genesis bytes. A different
configured buffer is refused as a profile mismatch, not a wire failure. -/
structure GenesisWireReady (cfg : Config) (raw : ByteArray) : Prop where
  size : raw.size ≤ Zcash.Types.maxBlockBytes
  selected : cfg.execution.checkProfile cfg.profile = .ok ()
  deployment : Zcash.Network.Historical.validDeployment cfg.profile = true
  configured : EthLib.Base.hexBytes? cfg.profile.consensus.genesis.rawHex.toList = some raw

/-- The complete original-byte preflight can refuse either on the wire or
during projection admission, before digests or providers are needed. -/
theorem openGenesis_projection_refused {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (ready : GenesisWireReady cfg raw)
    (bad : MixedBlockProjection.planExact ⟨raw,0,raw.size⟩ = .error cause) :
    At (openGenesis cfg raw) s (fun out t => out = .error (genesisRefusal (.projection cause)) ∧ t = s) := by
  apply openGenesis_genesis_refused ready.size ready.selected
  simp [LocalHeader.initializeGenesis, ready.deployment, ready.size, ready.configured,
    MixedBlockProjection.decodeExact, bad, Except.mapError, Except.map, bind, Except.bind]

/-- Malformed input, count quota and unsupported transaction versions
follow the public wire mapping, not consensus rejection. -/
theorem openGenesis_wire_refused {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (ready : GenesisWireReady cfg raw)
    (bad : Zcash.Block.Supported.decodeExact ⟨raw,0,raw.size⟩ = .error cause) :
    At (openGenesis cfg raw) s (fun out t => out = .error (blockWireError cause) ∧ t = s) :=
  openGenesis_projection_refused (cause := .wire cause) ready
    (by simp [MixedBlockProjection.planExact, bad, Except.mapError, bind, Except.bind])

theorem openGenesis_malformed_wire {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (ready : GenesisWireReady cfg raw)
    (bad : Zcash.Block.Supported.decodeExact ⟨raw,0,raw.size⟩ = .error cause)
    (malformed : blockWireKind cause = .malformed) :
    At (openGenesis cfg raw) s (fun out t => out = .error (.wire cause) ∧ t = s) := by
  simpa only [blockWireError, malformed] using openGenesis_wire_refused (s := s) ready bad

theorem openGenesis_unsupported_wire {cfg : Config} {raw : ByteArray} {s : World} {cause}
    (ready : GenesisWireReady cfg raw)
    (bad : Zcash.Block.Supported.decodeExact ⟨raw,0,raw.size⟩ = .error cause)
    (unsupported : blockWireKind cause = .unsupported) :
    At (openGenesis cfg raw) s (fun out t =>
      out = .error (.unsupported .transactionVersion "historical transaction version") ∧ t = s) := by
  simpa only [blockWireError, unsupported] using openGenesis_wire_refused (s := s) ready bad

/-- Control at the immutable notice boundary: only the clock changes. The
repeat reuses rank one at clock 9, but checking requires at least clock 10. -/
theorem backdated_checkAt_control (c : Controller) (limits : Selection.Limits) (raw : ByteArray) {view}
    (decoded : Zcash.Block.Supported.decodeExact ⟨raw,0,raw.size⟩ = .ok view) :
    let b := Selection.start c limits
    let b₁ := (Selection.register b ⟨0,⟨raw,10⟩⟩).1
    Selection.receiveExact b ⟨0,⟨raw,10⟩⟩ = .ok (b₁,1) ∧
    Selection.receiveExact b₁ ⟨0,⟨raw,9⟩⟩ = .ok (b₁,1) ∧
    Selection.findTip b₁ 1 = none ∧
    Selection.checkedAt b₁ 1 ⟨⟨raw,9⟩,[]⟩ = .error .stale ∧
    Selection.checkedAt b₁ 1 ⟨⟨raw,10⟩,[]⟩ = .ok (c,⟨⟨raw,10⟩,[]⟩) := by
  simp [Selection.start, Selection.register, Selection.first, Selection.Notice.key, Selection.receiveExact,
    decoded, Selection.checkedAt, Selection.findTip, Selection.AttemptFor, pure, Except.pure]; rfl

end Zcash.Validator.Historical.Proofs

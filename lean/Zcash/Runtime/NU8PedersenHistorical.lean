module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.BranchRuntime
import Zcash.Runtime.Historical.BranchIO
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.NU8ProtocolSinsemilla
import all Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Chain.Historical.BranchHistoryProofs
public import Zcash.Chain.Historical.BranchProofs
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinishProofs
public import Zcash.Validation.Historical.Ironwood.LocalFinishProofs
public import Zcash.Runtime.NU8HistoricalStagedIO

public section
namespace Zcash.Runtime.NU8PedersenHistorical

open Lean Zcash.Chain.Historical Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime.NU8RedJubjub (productionValidators)
open Zcash.Runtime.NU8HistoricalStagedIO
open Zcash.Validation.Historical Zcash.Primitives

/-- The selected historical runtime uses its local BLAKE and history
realizations. Only the original external SHA batch operation needs a
primitive assumption for this observation (not historical authorization). -/
structure Providers (sha : Sha256.Interpretation) (old : BranchProbe.Providers) : Prop where
  localHash : old.localHash = true
  external : old.execution = none
  sha : ∀ trace req reply, Returned (LegacyIdentity.exchange old.sha trace req).run (.ok reply) →
    Sha256.Batch.Truthful sha req reply
  /-- The source resource predicate applies to the actual preflight plan,
  independently of authorization, execution and the returned child. -/
  resources : ∀ (source : Branch.Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨source.raw, 0, source.raw.size⟩ = .ok plan →
    MixedBlockCommitments.Staged.ResourceBound plan

private theorem transportBind {x : Transport α} {f : α → Transport β} {b}
    (r : Returns (x >>= f) b) : ∃ a, Returns x a ∧ Returns (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind (x := x.run) r
  cases a with
  | error => cases rest
  | ok a => exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

private theorem pureReturn {a b : α} : Returns (pure a) b → a = b := by
  rintro ⟨_,_,r⟩
  exact Except.ok.inj (EST.Out.ok.inj r).1

private theorem lifted {x : IO α} (r : Returns (liftM x) a) : Returned x a := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a',u,ran,done⟩ := returned_bind (x := x) r
  have same := Except.ok.inj (EST.Out.ok.inj done).1
  exact ⟨s,u,same ▸ ran⟩

private theorem truthfulSHA {sha : Sha256.Interpretation} {requests replies}
    (h : Sha256.Batch.Truthful sha requests replies) : Sha256.Batch.ideal sha requests = replies := by
  unfold Sha256.Batch.Truthful at h
  induction requests generalizing replies with
  | nil => cases h; rfl
  | cons r rs ih =>
    cases h with
    | cons hReq hDigest hTail =>
      rename_i reply rest
      have head : (⟨r,(sha r.input).val⟩ : Sha256.Batch.Reply) = reply := by
        cases reply
        simp_all
      exact congrArg₂ List.cons head (ih hTail)

private abbrev BlakeSend := List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)

private def BlakeValue (send : BlakeSend) : Prop :=
  ∀ req reply, Returns (send req) reply → ConcreteBlake.exchange req = reply

private theorem BlakeValue.checked {send} (h : BlakeValue send) : BlakeReplies send := by
  intro req reply d ran check
  simpa only [h _ _ ran] using check

private theorem scriptLocal {req ans} (r : Returned (ScriptBackend.Backend.localBlake req) ans) :
    ConcreteBlake.exchange req = ans := by
  obtain ⟨s,t,r⟩ := r
  exact (EST.Out.ok.inj r).1

private theorem captureBlake {capture : ScriptTrace.Capture} (concrete : capture.concrete = true)
    {send : BlakeSend} (blake : BlakeValue send) : BlakeReplies (capture.exchange send) := by
  intro req reply d ran checked
  unfold ScriptTrace.Capture.exchange at ran
  split at ran
  · simpa only [blake _ _ ran] using checked
  · obtain ⟨i,_,ran⟩ := transportBind ran
    obtain ⟨⟨⟩,_,ran⟩ := transportBind ran
    have ran := concrete ▸ ran
    obtain ⟨expected,entered,ran⟩ := transportBind ran
    have same := scriptLocal (lifted entered)
    split at ran
    · obtain ⟨⟨⟩,_,ran⟩ := transportBind ran
      have empty := pureReturn ran
      subst reply
      cases req with
      | nil => exact checked
      | cons => cases checked
    · rename_i agrees
      have eq : capture.replies[i]?.getD [] = expected := by
        exact Classical.not_not.mp (by simpa only [concrete,bne_iff_ne] using agrees)
      rw [same, ← eq, pureReturn ran]
      exact checked

private theorem historyLocal (trace) :
    HistoryReplies (fun c q => liftM (History.concreteExchange trace c q)) := by
  intro c q r ran
  obtain ⟨s,t,ran⟩ := lifted ran
  unfold History.concreteExchange ConcreteBlake.historyExchange at ran
  unfold ConcreteBlake.historyExchange
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ran
      exact (EST.Out.ok.inj done).1

set_option linter.auxLemma false in
private theorem finallyReturn {x : IO α} {cleanup : IO β}
    (ran : Returned (tryFinally x cleanup) a) : Returned x a := by
  obtain ⟨s,t,ran⟩ := ran
  obtain ⟨result,_,ran,done⟩ := returned_bind
    (x := MonadFinally.tryFinally' x (fun _ => cleanup)) (f := fun p => pure p.1) ran
  have resultValue : result.1 = a := (EST.Out.ok.inj done).1
  simp only [MonadFinally.tryFinally', instMonadFinallyEIO._aux_1] at ran
  split at ran
  · rename_i value w got
    split at ran
    · have valueEq : value = result.1 := congrArg Prod.fst (EST.Out.ok.inj ran).1
      exact ⟨s,w,(valueEq.trans resultValue) ▸ got⟩
    · cases ran
  · split at ran <;> cases ran

private theorem captureMode {old scriptJob proj prep rows capture profile jobs}
    (ran : Returned (ScriptTrace.capture old scriptJob proj prep rows true false profile jobs) capture) :
    capture.concrete = true := by
  obtain ⟨s,t,ran⟩ := ran
  unfold ScriptTrace.capture at ran
  obtain ⟨_,u,_,ran⟩ := returned_bind ran
  obtain ⟨value,w,ran,done⟩ := returned_bind ran
  obtain ⟨_,_,produced⟩ := finallyReturn ⟨u,w,ran⟩
  repeat (obtain ⟨_,_,_,produced⟩ := returned_bind produced)
  cases (EST.Out.ok.inj produced).1
  cases (EST.Out.ok.inj done).1
  rfl

private theorem backend {old sha b} (p : Providers sha old) (ran : Returned (BranchProbe.backend old) b) :
    ShaReplies sha b.sha ∧ BlakeReplies b.blake ∧
      ∀ scope rows e, Returns (b.authorize scope rows) e → BlakeReplies e.blake ∧ HistoryReplies e.history := by
  obtain ⟨s,t,ran⟩ := ran
  unfold BranchProbe.backend at ran
  obtain ⟨job,u,_,ran⟩ := returned_bind ran
  obtain ⟨trace,_,_,done⟩ := returned_bind ran
  have entered := (EST.Out.ok.inj done).1
  have blake : BlakeValue b.blake := by
    intro req reply r
    rw [← entered] at r
    obtain ⟨_,_,r⟩ := r
    dsimp only at r
    rw [BranchProbe.blakeExchange_concrete p.localHash] at r
    exact Except.ok.inj (EST.Out.ok.inj r).1
  cases entered
  refine ⟨?_, blake.checked, ?_⟩
  · intro req reply r
    obtain ⟨s,t,r⟩ := r
    simp only [p.external, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, HashBackend.shaExchange] at r
    obtain ⟨value,u,observed,result⟩ := returned_bind r
    cases value with
    | ok value =>
      cases (EST.Out.ok.inj result).1
      exact truthfulSHA (p.sha _ _ _ ⟨s,u,observed⟩)
    | error e => cases e <;> cases result
  · intro scope rows e ran
    simp only [p.external, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨_,_,ran⟩ := transportBind ran
    cases gate : old.joinSplitSignatures <;> simp only [gate] at ran
    all_goals
      obtain ⟨selected,_,ran⟩ := transportBind ran
      obtain ⟨result,_,ran⟩ := transportBind ran
      cases result with
      | error => obtain ⟨_,_,ran⟩ := ran; cases ran
      | ok n =>
        obtain ⟨result,_,ran⟩ := transportBind ran
        cases result with
        | error => obtain ⟨_,_,ran⟩ := ran; cases ran
        | ok m =>
          by_cases equal : (n == m) = true
          · simp only [equal, ↓reduceIte] at ran
            obtain ⟨capture,returned,ran⟩ := transportBind ran
            have captured : Returned (ScriptTrace.capture old.note.path job scope.commitments.projection
                scope.prepared selected old.localHash false old.script
                (BranchProbe.externalJobs old.state (BranchProbe.jobs old scope))) capture := by
              obtain ⟨s,t,ran⟩ := returned
              obtain ⟨step,w,attempt,rest⟩ := returned_bind ran
              change EST.tryCatch _ _ s = _ at attempt
              unfold EST.tryCatch at attempt
              split at attempt
              · rename_i result w observed
                obtain ⟨value,u,actual,done⟩ := returned_bind observed
                cases (EST.Out.ok.inj done).1.trans (EST.Out.ok.inj attempt).1
                exact ⟨s,u,(Except.ok.inj (EST.Out.ok.inj rest).1) ▸ actual⟩
              · dsimp only at attempt
                split at attempt
                · cases attempt
                  cases rest
                · obtain ⟨_,_,actual,_⟩ := returned_bind attempt
                  cases actual
            have mode := captureMode (p.localHash ▸ captured)
            cases challenge : old.scriptChallenge <;> simp only [challenge] at ran
            case' some =>
              obtain ⟨_,_,ran⟩ := transportBind ran
              obtain ⟨_,_,ran⟩ := transportBind ran
            all_goals
              obtain ⟨checked,_,ran⟩ := transportBind ran
              split at ran
              · obtain ⟨_,failed,_⟩ := transportBind ran
                obtain ⟨_,_,done⟩ := failed
                cases done
              · obtain ⟨rounds,_,ran⟩ := transportBind ran
                have eq := pureReturn ran
                subst e
                exact ⟨captureBlake mode blake, by simpa only [p.localHash, ↓reduceIte] using historyLocal rounds⟩
          · simp only [equal] at ran
            obtain ⟨_,failed,_⟩ := transportBind ran
            obtain ⟨_,_,failed⟩ := failed
            cases failed

private theorem memoAnswer {memo : IO.Ref ProtocolSinsemilla.Memo} {req r}
    (ran : Returns (liftM (m := BaseIO) (memo.modifyGet (·.exchange req))) r) :
    ConcreteSinsemilla.exchange req = r := by
  let action : BaseIO _ := memo.modifyGet (·.exchange req)
  obtain ⟨s,t,h⟩ := lifted (x := (liftM action : IO _)) ran
  change BaseIO.toEIO action s = _ at h
  have live : action s = .mk r t := by
    unfold BaseIO.toEIO at h
    split at h
    cases h
    assumption
  have result := congrArg ST.Out.val live
  unfold action ST.Ref.modifyGet ST.Prim.Ref.modifyGet at result
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, bind, ST.bind] at result
  exact (ProtocolSinsemilla.Memo.exchange_eq (ST.Prim.Ref.get memo s).val req).symm.trans result

private theorem wrapper {memo traceAction traceSapling b scope rows e}
    (laws : ∀ e, Returns (b.authorize scope rows) e → BlakeReplies e.blake ∧ HistoryReplies e.history)
    (ran : Returns ((NU8ProtocolPedersen.historical traceSapling
      (NU8ProtocolSinsemilla.historical memo traceAction b)).authorize scope rows) e) :
    BlakeReplies e.blake ∧ HistoryReplies e.history ∧
      (∀ q r, Returns (e.note q) r → ConcreteSinsemilla.exchange q = r) ∧
      (∀ q r, Returns (e.sapling q) r → ConcretePedersen.exchange q = r) := by
  unfold NU8ProtocolPedersen.historical NU8ProtocolSinsemilla.historical ProtocolSinsemilla.withHistoricalExchange at ran
  obtain ⟨a,ran,done⟩ := transportBind ran
  obtain ⟨original,live,after⟩ := transportBind ran
  cases pureReturn after
  cases pureReturn done
  obtain ⟨blake,history⟩ := laws _ live
  refine ⟨blake,history,?_,?_⟩
  · intro q r ran
    obtain ⟨answer,whereFrom,reported⟩ := transportBind ran
    have selected := memoAnswer whereFrom
    cases traceAction with
    | none => exact selected.trans (pureReturn reported)
    | some trace =>
      obtain ⟨⟨⟩,_,done⟩ := transportBind reported
      exact selected.trans (pureReturn done)
  · intro q r ran
    dsimp only at ran
    unfold ProtocolPedersen.sapling at ran
    obtain ⟨⟨⟩,_,done⟩ := transportBind ran
    exact pureReturn done

private theorem branchReturned {b c x ok} {script : ScriptLocal.Profile}
    (ran : Returns ((if script.enabled then Branch.validateScriptsM b script else Branch.validateM b) c x) (.ok ok)) :
    ∃ scope e, Returns (Branch.prepareM b c x.source) (.ok scope) ∧
      Returns (b.authorize scope x.receipts) e ∧
      Returns (MixedBlockValidation.finishM e.blake e.history e.note e.sapling b.job e.noteJob scope e.receipts)
        (.ok ok.result) := by
  by_cases selected : script.enabled = true
  case' pos => simp only [selected,↓reduceIte,Branch.validateScriptsM] at ran
  case' neg => simp only [selected,Bool.false_eq_true,↓reduceIte,Branch.validateM] at ran
  all_goals
    obtain ⟨prep,prepared,ran⟩ := transportBind ran
    cases prep
    case' error => cases pureReturn ran
    case' ok scope =>
      obtain ⟨e,auth,ran⟩ := transportBind ran
  all_goals
    try
      split at ran
      case' isFalse => cases pureReturn ran
  all_goals
    obtain ⟨result,finished,ran⟩ := transportBind ran
    obtain ⟨⟨⟩,_,ran⟩ := transportBind ran
    cases result with
    | error => cases pureReturn ran
    | ok result =>
      cases pureReturn ran
      exact ⟨scope,e,prepared,auth,finished⟩

private theorem attemptReturned {old cap use sprout c x ok}
    (ran : Returned (BranchProbe.attemptWith old cap use sprout none c x) (.ok ok)) :
    ∃ b, Returned (BranchProbe.backend old) b ∧
      Returns ((match old.localSapling with
        | some keys => Branch.validateLocalM keys (use b) old.script sprout
        | none => if sprout then Branch.validateSproutM (use b) old.script
          else if old.script.enabled then Branch.validateScriptsM (use b) old.script
          else Branch.validateM (use b)) c x) (.ok ok) := by
  have applicable := BranchProbe.attemptWith_era_supported (p := old) (limit := cap) (realize := use)
    (sprout := sprout) (actions := none) (c := c) (x := x) (ok := ok) ran
  obtain ⟨s,t,ran⟩ := ran
  unfold BranchProbe.attemptWith at ran
  by_cases blocked : c.generation ≥ cap
  · simp only [blocked, ↓reduceIte] at ran
    cases ran
  · simp only [blocked, applicable, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨ret,_,ran,done⟩ := returned_bind ran
    have eq : ret = .error (.ok ok) ∨ ret = .ok (.ok ok) := by
      cases ret <;> cases (EST.Out.ok.inj done).1 <;> simp
    change EST.tryCatch _ _ s = _ at ran
    unfold EST.tryCatch at ran
    split at ran
    · rename_i result w entered
      cases ran
      obtain ⟨b,u,host,after⟩ := returned_bind entered
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          obtain ⟨⟨⟩,_,_,done⟩ := returned_bind done
          have same := (EST.Out.ok.inj done).1
          rcases eq with eq | eq
          · cases eq; cases same; exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases eq; cases same
    · rename_i failure w halted
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

private theorem sourceResources {sha j before cursor time scope}
    (bound : ∀ plan, MixedBlockCommitments.Staged.preflight cursor = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : ConcreteBlake.prepareExactM (m := Id) sha j before cursor time = .ok scope) :
    ∃ plan, MixedBlockProjection.planExact cursor = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan := by
  open MixedBlockCommitments.Staged in
  cases checked : preflight cursor with
  | error e =>
    unfold ConcreteBlake.prepareExactM MixedBlockValidation.prepareExactM at ready
    split at ready
    · cases ready
    · simp [decodeExactM, checked] at ready
  | ok plan =>
    have within := bound plan checked
    unfold preflight at checked
    cases planned : MixedBlockProjection.planExact cursor with
    | error e => simp [planned, Except.mapError, bind, Except.bind] at checked
    | ok plan' =>
      cases count : MixedBlockCommitments.checkCount plan'.view.transactions.length with
      | error e => simp [planned,count,Except.mapError,bind,Except.bind] at checked
      | ok u =>
        cases u
        cases bounded : checkResources plan' with
        | error e => simp [planned,count,bounded,Except.mapError,bind,Except.bind] at checked
        | ok u =>
          cases u
          simp [planned,count,bounded,Except.mapError,bind,Except.bind,pure,Except.pure] at checked
          have eq : plan' = plan := checked
          subst plan
          exact ⟨plan',rfl,count,within⟩

def selectedTrees (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (pedersen : Bool)
    (action sapling : Option (IO.Ref (Array Json))) : Branch.Backend Transport → Branch.Backend Transport :=
  let notes := (memo.map fun ref => NU8ProtocolSinsemilla.historical ref action).getD id
  if pedersen then NU8ProtocolPedersen.historical sapling ∘ notes else notes

/-- The issued historical attempt, indexed by the selected backend and the
exact returned child, after excluding output-only observations. -/
inductive HistoricalReturn (old : BranchProbe.Providers) (p : NU8Acceptance.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (limit : Nat) (actions : Option BranchProbe.ActionPolicy)
    {c x} (ok : Branch.Checked c x) : Prop where
  | compatibility (mode : old.execution = none) (action sapling : Option (IO.Ref (Array Lean.Json)))
      (ran : Returned (BranchProbe.attemptWith {old with localSapling := p.localSapling} limit
        (selectedTrees memo p.localPedersen action sapling) false actions c x) (.ok ok))
  | selected {config} (mode : old.execution = some config)
      (ran : Returned (BranchProbe.attemptWith old limit id true actions c x) (.ok ok))

set_option maxHeartbeats 1000000 in
private theorem historical_returned {old p traces memo limit check actions session c x ok}
    (ran : Returned ((NU8Selection.validators old p traces id (fun _ => none) memo limit
      check actions).historical session c x) (.ok ok)) :
    HistoricalReturn old p memo limit actions ok := by
  obtain ⟨s,t,ran⟩ := ran
  unfold NU8Selection.validators at ran
  dsimp only at ran
  cases route : old.execution with
  | none =>
    simp only [route,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at ran
    obtain ⟨_,_,ran⟩ := Zcash.Runtime.NU8RedJubjub.default_tree ran
    cases hm : p.localPedersen <;> cases memo <;>
      simp only [hm, Bool.false_eq_true, Option.isSome_none, Option.isSome_some, ↓reduceIte] at ran
    all_goals
      obtain ⟨action,_,_,ran⟩ := returned_bind ran
      obtain ⟨sapling,_,_,ran⟩ := returned_bind ran
      obtain ⟨out,_,entered,ran⟩ := returned_bind ran
      have same : out = .ok ok := by
        cases action <;> cases sapling
        all_goals
          repeat (obtain ⟨_,_,_,ran⟩ := returned_bind ran)
          exact (EST.Out.ok.inj ran).1
      subst out
      exact .compatibility route action sapling ⟨_,_,by
        simpa only [selectedTrees, hm, route, Bool.false_eq_true, ↓reduceIte] using entered⟩
  | some config =>
    simp only [route,Option.isSome_some,↓reduceIte,NU8Selection.historicalLocal] at ran
    obtain ⟨out,u,entered,after⟩ := returned_bind ran
    obtain ⟨⟨⟩,_,_,ret⟩ := returned_bind after
    exact .selected route ⟨s,u,(EST.Out.ok.inj ret).1 ▸ entered⟩

private theorem recorded_historical_returned {old p action attempts memo limit session c x ok}
    (ran : Returned ((NU8Selection.observedValidators old p action attempts id (fun _ => none) memo
      limit).historical session c x) (.ok ok)) :
    HistoricalReturn old p memo limit (action.map NU8Acceptance.historicalAction) ok := by
  obtain ⟨s,t,ran⟩ := ran
  unfold NU8Selection.observedValidators at ran
  dsimp only at ran
  obtain ⟨pair,_,prepared,ran⟩ := returned_bind ran
  unfold NU8Selection.observedHistoricalPrepare at prepared
  obtain ⟨traces,u,_,prepared⟩ := returned_bind prepared
  obtain ⟨result,v,entered,prepared⟩ := returned_bind prepared
  obtain ⟨_,_,_,prepared⟩ := returned_bind prepared
  have paired := (EST.Out.ok.inj prepared).1
  subst pair
  obtain ⟨saved,_,_,ran⟩ := returned_bind ran
  cases saved <;> cases ran
  exact historical_returned
    (check := fun p session log exchange => NU8Acceptance.attemptAuthorized p action session log exchange)
    (actions := action.map NU8Acceptance.historicalAction) (traces := traces) ⟨u,v,entered⟩

private theorem selectedAttempt {old p traces memo book budget session c x ok}
    (compatibility : old.execution = none)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    ∃ a s : Option (IO.Ref (Array Lean.Json)),
      Returned (BranchProbe.attemptWith {old with localSapling := p.localSapling}
        (book.current.generation + budget) (selectedTrees memo p.localPedersen a s) false none c x) (.ok ok) := by
  cases historical_returned (check := NU8Acceptance.attempt) (actions := none) ran with
  | compatibility _ action sapling entered => exact ⟨action,sapling,entered⟩
  | selected mode _ => cases compatibility.symm.trans mode
private theorem localReturned {b c x ok keys} {script : ScriptLocal.Profile}
    (ran : Returns (Branch.validateLocalM keys b script false c x) (.ok ok)) :
    ∃ scope e accepted, Returns (Branch.prepareM b c x.source) (.ok scope) ∧
      Returns (b.authorize scope x.receipts) e ∧
      Returns (SaplingGroth16.finishLocalM keys e.blake e.history e.note e.sapling b.job e.noteJob scope e.receipts)
        (.ok accepted) ∧ accepted.result = ok.result := by
  unfold Branch.validateLocalM at ran
  obtain ⟨prep,ready,ran⟩ := transportBind ran
  cases prep with
  | error => cases pureReturn ran
  | ok scope =>
    dsimp only at ran
    obtain ⟨e,auth,ran⟩ := transportBind ran
    by_cases gate : script.check e.receipts = true
    · simp only [gate,↓reduceIte] at ran
      obtain ⟨result,finished,ran⟩ := transportBind ran
      cases result with
      | error err =>
        cases err with
        | authorization => cases pureReturn ran
        | validation =>
          obtain ⟨⟨⟩,_,ran⟩ := transportBind ran
          cases pureReturn ran
      | ok accepted =>
        obtain ⟨⟨⟩,_,ran⟩ := transportBind ran
        exact ⟨scope,e,accepted,ready,auth,finished,congrArg Branch.Checked.result (Except.ok.inj (pureReturn ran))⟩
    · simp only [gate,↓reduceIte] at ran
      cases pureReturn ran

private theorem localSource {sha old c x keys scope accepted} {ok : Branch.Checked c x}
    {b : Branch.Backend Transport} {e : Branch.Exchanges Transport}
    (providers : Providers sha old) (hs : ShaReplies sha b.sha) (hb : BlakeReplies b.blake)
    (eb : BlakeReplies e.blake) (ei : HistoryReplies e.history)
    (en : ∀ q r, Returns (e.note q) r → ConcreteSinsemilla.exchange q = r)
    (es : ∀ q r, Returns (e.sapling q) r → ConcretePedersen.exchange q = r)
    (start : Returns (Branch.prepareM b c x.source) (.ok scope))
    (done : Returns (SaplingGroth16.finishLocalM keys e.blake e.history e.note e.sapling b.job e.noteJob scope e.receipts)
      (.ok accepted)) (same : accepted.result = ok.result) :
    Branch.LocalObserved ⟨sha, Blake2b256.Model.hash, Zcash.Primitives.Sinsemilla.tree,
      Zcash.Primitives.Pedersen.Protocol.tree⟩ keys (Branch.recorded ok) ∧
    MixedBlockValidation.InstalledChecks Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
      Zcash.Primitives.Pedersen.Protocol.tree ok.result := by
  have prepared := NU8HistoricalStagedIO.prepare hb hs b.job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope start
  have finished := NU8HistoricalStagedIO.finishLocal eb ei en es keys b.job e.noteJob scope e.receipts accepted done
  obtain ⟨_,planned,count,bound⟩ := sourceResources (providers.resources x.source) prepared
  have pureDone := SaplingGroth16.finishLocalM_success_truthful keys Blake2b256.Model.hash
    ConcreteBlake.exchange ConcreteBlake.exchange_truth ConcreteBlake.historyExchange ConcreteBlake.history_truth
    ConcreteSinsemilla.exchange ConcreteSinsemilla.truthful ConcretePedersen.exchange ConcretePedersen.truthful
    b.job e.noteJob scope e.receipts accepted finished
  have checks := MixedBlockValidation.finishFor_installedChecks (SaplingGroth16.finishLocal_shared pureDone).1
  refine ⟨⟨accepted, same, ?_, ?_⟩, same ▸ checks⟩
  · exact SaplingGroth16.finishLocal_success_source
      (MixedBlockValidation.prepareExactM_success_source sha Blake2b256.Model.hash (Sha256.Batch.ideal sha)
        ConcreteBlake.exchange (Sha256.Batch.ideal_truthful sha) ConcreteBlake.exchange_truth b.job c.active.state
        planned count bound x.source.receivedAt scope prepared)
      (MixedBlockValidation.prepareExactM_success_preparation prepared) pureDone
  · simpa only [Branch.recorded, Branch.Edge.after, same] using checks.sapling

/-- Obligations on unwrapped calls only. A memoized Action tree or a local
Pedersen tree is discharged by the corresponding wrapper, never by assuming
an external answer from that tree. -/
structure RemainingTrees (old : BranchProbe.Providers) (keys : SaplingGroth16.Keys)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (pedersen : Bool) : Prop where
  returned : ∀ b, Returned (BranchProbe.backend {old with localSapling := some keys}) b →
    ∀ scope rows e, Returns (b.authorize scope rows) e →
      (memo = none → ∀ q r, Returns (e.note q) r → ConcreteSinsemilla.exchange q = r) ∧
      (pedersen = false → ∀ q r, Returns (e.sapling q) r → ConcretePedersen.exchange q = r)

private theorem selectedTreeCalls {old keys memo pedersen b scope rows e a s}
    (external : RemainingTrees old keys memo pedersen)
    (issued : Returned (BranchProbe.backend {old with localSapling := some keys}) b)
    (laws : ∀ e, Returns (b.authorize scope rows) e → BlakeReplies e.blake ∧ HistoryReplies e.history)
    (ran : Returns ((selectedTrees memo pedersen a s b).authorize scope rows) e) :
    BlakeReplies e.blake ∧ HistoryReplies e.history ∧
      (∀ q r, Returns (e.note q) r → ConcreteSinsemilla.exchange q = r) ∧
      (∀ q r, Returns (e.sapling q) r → ConcretePedersen.exchange q = r) := by
  cases pedersen <;> cases memo
  · obtain ⟨hb,hi⟩ := laws e ran
    obtain ⟨en,es⟩ := external.returned b issued scope rows e ran
    exact ⟨hb,hi,en rfl,es rfl⟩
  · unfold selectedTrees at ran
    simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,Option.getD_some,
      NU8ProtocolSinsemilla.historical,ProtocolSinsemilla.withHistoricalExchange] at ran
    obtain ⟨original,live,after⟩ := transportBind ran
    cases pureReturn after
    obtain ⟨hb,hi⟩ := laws original live
    refine ⟨hb,hi,?_,(external.returned b issued scope rows original live).2 rfl⟩
    intro q r call
    obtain ⟨answer,whereFrom,reported⟩ := transportBind call
    have selected := memoAnswer whereFrom
    cases a with
    | none => exact selected.trans (pureReturn reported)
    | some trace =>
      obtain ⟨⟨⟩,_,done⟩ := transportBind reported
      exact selected.trans (pureReturn done)
  · unfold selectedTrees at ran
    simp only [↓reduceIte,Function.comp_apply,Option.map_none,Option.getD_none,id_eq,
      NU8ProtocolPedersen.historical] at ran
    obtain ⟨original,live,after⟩ := transportBind ran
    cases pureReturn after
    obtain ⟨hb,hi⟩ := laws original live
    refine ⟨hb,hi,(external.returned b issued scope rows original live).1 rfl,?_⟩
    intro q r call
    dsimp only at call
    unfold ProtocolPedersen.sapling at call
    obtain ⟨⟨⟩,_,done⟩ := transportBind call
    exact pureReturn done
  · rename_i memo
    exact wrapper (memo := memo) (traceAction := a) (traceSapling := s) laws ran

/-- Read the local authorization and installed checks of the same selected
historical return, in all four tree modes. -/
theorem observedSelectedChecks {sha old p traces memo book budget session c x ok keys}
    (providers : Providers sha old) (selected : p.localSapling = some keys)
    (trees : RemainingTrees old keys memo p.localPedersen)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    Branch.LocalObserved ⟨sha, Blake2b256.Model.hash, Zcash.Primitives.Sinsemilla.tree,
      Zcash.Primitives.Pedersen.Protocol.tree⟩ keys (Branch.recorded ok) ∧
    MixedBlockValidation.InstalledChecks Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
      Zcash.Primitives.Pedersen.Protocol.tree ok.result := by
  obtain ⟨a,s,attempt⟩ := selectedAttempt providers.external ran
  rw [selected] at attempt
  obtain ⟨b,ran,returned⟩ := attemptReturned attempt
  have residual : Providers sha {old with localSapling := some keys} :=
    ⟨providers.localHash,providers.external,providers.sha,providers.resources⟩
  obtain ⟨hs,hb,auth⟩ := backend residual ran
  obtain ⟨scope,e,accepted,start,middle,done,same⟩ := localReturned (keys := keys) (script := old.script)
    (b := selectedTrees memo p.localPedersen a s b) returned
  obtain ⟨eb,ei,en,es⟩ := selectedTreeCalls (a := a) (s := s) trees ran (auth _ _) middle
  refine localSource (b := selectedTrees memo p.localPedersen a s b) (e := e) providers ?_ ?_ eb ei en es start done same
  · cases memo <;> cases hp : p.localPedersen <;> exact hs
  · cases memo <;> cases hp : p.localPedersen <;> exact hb

/-- Read the local authorization of the actual selected historical validator. -/
theorem observedSelected {sha old p traces memo book budget session c x ok keys}
    (providers : Providers sha old) (selected : p.localSapling = some keys)
    (trees : RemainingTrees old keys memo p.localPedersen)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    Branch.LocalObserved ⟨sha, Blake2b256.Model.hash, Zcash.Primitives.Sinsemilla.tree,
      Zcash.Primitives.Pedersen.Protocol.tree⟩ keys (Branch.recorded ok) :=
  (observedSelectedChecks providers selected trees ran).1

/-- External historical tree calls retain their own per-reply contract.
There is no whole-block pass or Sapling authorization assumption here. -/
structure ExternalTrees (old : BranchProbe.Providers) (keys : SaplingGroth16.Keys) : Prop where
  returned : ∀ b, Returned (BranchProbe.backend {old with localSapling := some keys}) b →
    ∀ scope rows e, Returns (b.authorize scope rows) e →
      (∀ q r, Returns (e.note q) r → ConcreteSinsemilla.exchange q = r) ∧
      (∀ q r, Returns (e.sapling q) r → ConcretePedersen.exchange q = r)

/-- The selected local-Sapling fork does not require either optional tree
wrapper. Keep exactly their remaining exchange laws on the external route. -/
theorem observedLocalExternal {sha old p traces book budget session c x ok keys}
    (providers : Providers sha old) (trees : p.localPedersen = false) (selected : p.localSapling = some keys)
    (external : ExternalTrees old keys)
    (ran : Returned ((productionValidators old p traces none book budget).historical session c x) (.ok ok)) :
    Branch.LocalObserved ⟨sha, Blake2b256.Model.hash, Zcash.Primitives.Sinsemilla.tree,
      Zcash.Primitives.Pedersen.Protocol.tree⟩ keys (Branch.recorded ok) := by
  refine observedSelected providers selected ⟨?_⟩ ran
  intro b issued scope rows e returned
  rw [trees]
  have truth := external.returned b issued scope rows e returned
  exact ⟨fun _ => truth.1,fun _ => truth.2⟩

/-- The selected historical side of a local-Sapling replacement returns
an original indexed inventory, not a reconstruction from native receipts.
Both tree wrappers, the actual SHA calls and the retained parent are fixed. -/
theorem observedLocal {sha old p traces memo book budget session c x ok keys}
    (providers : Providers sha old) (trees : p.localPedersen = true) (selected : p.localSapling = some keys)
    (ran : Returned ((productionValidators old p traces (some memo) book budget).historical session c x) (.ok ok)) :
    Branch.LocalObserved ⟨sha, Blake2b256.Model.hash, Zcash.Primitives.Sinsemilla.tree,
      Zcash.Primitives.Pedersen.Protocol.tree⟩ keys (Branch.recorded ok) := by
  refine observedSelected providers selected ⟨?_⟩ ran
  intro b issued scope rows e returned
  simp [trees]

/-- A fresh returned production edge is a staged historical observation at
both protocol tree meanings. Prior path certification remains independent;
this result is indexed by the very `Branch.Checked` returned during replay. -/
theorem observed {sha old p traces memo book budget session c x ok}
    (providers : Providers sha old) (localSapling : p.localPedersen = true) (localAction : memo.isSome = true)
    (comparison : p.localSapling = none)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    Branch.Observed sha Blake2b256.Model.hash Zcash.Primitives.Sinsemilla.tree
      Zcash.Primitives.Pedersen.Protocol.tree (Branch.recorded ok) := by
  cases memo with
  | none => cases localAction
  | some memo =>
    obtain ⟨a,s,attempt⟩ := selectedAttempt providers.external ran
    rw [comparison, localSapling] at attempt
    obtain ⟨b,ran,returned⟩ := attemptReturned attempt
    have native : Providers sha {old with localSapling := none} :=
      ⟨providers.localHash, providers.external, providers.sha, providers.resources⟩
    obtain ⟨hs,hb,auth⟩ := backend native ran
    obtain ⟨scope,e,start,middle,done⟩ := branchReturned returned
    obtain ⟨eb,ei,en,es⟩ := wrapper (auth _ _) middle
    have prepared := NU8HistoricalStagedIO.prepare hb hs b.job c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope start
    have finished := NU8HistoricalStagedIO.finish eb ei en es b.job e.noteJob scope e.receipts ok.result done
    obtain ⟨_,planned,count,bound⟩ := sourceResources (providers.resources x.source) prepared
    exact Branch.Observed.concrete (Sha256.Batch.ideal sha) (Sha256.Batch.ideal_truthful sha)
      ConcreteSinsemilla.exchange ConcreteSinsemilla.truthful ConcretePedersen.exchange ConcretePedersen.truthful
      b.job e.noteJob planned count bound prepared finished

end Zcash.Runtime.NU8PedersenHistorical

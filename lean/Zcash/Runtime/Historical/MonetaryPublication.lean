-- The selected concrete Action verifier is an opt-in legacy import.
import Zcash.Chain.Historical.Monetary
import Zcash.Chain.Historical.Monetary.ActionLocal
import Zcash.Chain.Historical.SproutLifecycle.AssignmentLocal
import Zcash.Runtime.Historical.LocalPublication
import Zcash.Runtime.Historical.StateRecoveryPublication
import Zcash.Runtime.Historical.SproutPublication
import Zcash.Runtime.Historical.WorkerPublicationProofs

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives BranchStagedIO

/-- The ordinary worker route, with the original native Script and Sprout
selections. Transport laws speak only about replies actually received. -/
structure NativeIOExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) : Prop where
  native : providers.actionMode = .native
  saplingNative : providers.localSapling = none
  sproutNative : providers.localSprout = false
  scriptNative : providers.script.enabled = false
  resources : ∀ (input : Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨input.raw, 0, input.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan
  preparation : ∀ b, Returned (backend providers) b →
    ShaReplies p.sha (realize b).sha ∧ BlakeReplies p.blake (realize b).blake
  completion : ∀ b, Returned (backend providers) b → ∀ scope receipts e,
    Returns ((realize b).authorize scope receipts) e →
      BlakeReplies p.blake e.blake ∧ HistoryReplies p.blake e.history ∧
      NoteReplies p.sinsemilla e.note ∧ SaplingReplies p.pedersen e.sapling

private theorem attemptWith_native_returned {p providers realize limit c x} {ok : Checked c x}
    (laws : NativeIOExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    ∃ b, Returned (backend providers) b ∧ Returns (validateM (realize b) c x) (.ok ok) := by
  have selection : (providers.actionMode != .native || providers.localSapling.isSome) = false := by
    rw [laws.native, laws.saplingNative]
    rfl
  simpa only [selectedChecker, selection, laws.sproutNative, laws.scriptNative, Bool.false_eq_true, ↓reduceIte] using
    attemptWith_returned ran

private theorem validateM_native_steps {b : Backend Transport} {c x} {ok : Checked c x}
    (ran : Returns (validateM b c x) (.ok ok)) :
    ∃ scope e, Returns (prepareM b c x.source) (.ok scope) ∧
      Returns (b.authorize scope x.receipts) e ∧
      Returns (MixedBlockValidation.finishM e.blake e.history e.note e.sapling b.job e.noteJob scope e.receipts)
        (.ok ok.result) := by
  unfold validateM at ran
  obtain ⟨prep,ready,ran⟩ := transport_bind ran
  cases prep with
  | error => cases pure_returns ran
  | ok scope =>
    obtain ⟨e,auth,ran⟩ := transport_bind ran
    obtain ⟨done,finished,ran⟩ := transport_bind ran
    obtain ⟨⟨⟩,_,ran⟩ := transport_bind ran
    cases done with
    | error => cases pure_returns ran
    | ok accepted =>
      have same : accepted = ok.result :=
        congrArg Checked.result (Except.ok.inj (pure_returns ran))
      exact ⟨scope,e,ready,auth,same ▸ finished⟩

/-- Original native observation read from the actual successful worker. -/
theorem attemptWith_native_observed {p providers realize limit c x} {ok : Checked c x}
    (laws : NativeIOExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    Observed p.sha p.blake p.sinsemilla p.pedersen (recorded ok) := by
  obtain ⟨b,issued,checked⟩ := attemptWith_native_returned laws ran
  obtain ⟨scope,e,ready,authorized,finished⟩ := validateM_native_steps checked
  obtain ⟨sha,blake⟩ := laws.preparation b issued
  obtain ⟨hash,history,note,tree⟩ := laws.completion b issued scope x.receipts e authorized
  have prepared := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prepared
  have staged := finishNative hash history note tree (realize b).job e.noteJob scope e.receipts ok.result finished
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  exact .staged _ _ (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _)
    _ historyTruth _ (noteIdealTruth p.sinsemilla) _ (saplingIdealTruth p.pedersen)
    _ _ planned count bound prepared staged

end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Chain.Historical.Monetary

open Branch Selection PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement
open Zcash.Runtime.Historical.BranchProbe

/-- Full-local checker evidence contains no native authorization verdict for
covered Action occurrences. Local Sapling uses the keys in this very result. -/
def FullLocalObserved (p : Interpreters) (keys : Option SaplingGroth16.Keys) (edge : Edge) : Prop :=
  ∃ out : Finished LocalDecision.check, out.result = edge.result ∧
    out.Completed .fullLocal keys p.sha p.blake p.sinsemilla p.pedersen edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt ∧ out.FullActions edge.source.raw keys

theorem FullLocalObserved.installation {p keys e} (observed : FullLocalObserved p keys e)
    (prior : StateInvariant e.before) : Installation e := by
  obtain ⟨out,same,done,_⟩ := observed
  exact Installation.ofLocalObserved ⟨out,same,done⟩ prior

open Zcash.Primitives.Historical Zcash.Validation.Historical.MixedBlockValidation in
/-- Native tree writers are opaque. To use the persistent Sprout theorem
on that route, require only exact agreement of the two reached tree/trace
results with the independently constructed original-source result. -/
def NativeSproutTrees (edge : Edge) : Prop :=
  ∃ ready : SproutReady edge.result.checked.scope,
    selectSprout (some ready) edge.result.completion = .ok edge.result.completion

open Zcash.Primitives.Historical Zcash.Validation.Historical.MixedBlockValidation in
theorem nativeSproutReplaySource {p script edge}
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen edge)
    (nativeTrees : NativeSproutTrees edge) (scriptOff : script.enabled = false) :
    SproutReplaySource p script edge := by
  obtain ⟨ready, trees⟩ := nativeTrees
  have observed := seen.note.observation
  obtain ⟨_, prepared, _⟩ := observed.source
  obtain ⟨_, _, scope, rows, source, finished⟩ := observed.noteCompletion
  have scopeEq := (finish_success_steps p.blake scope rows edge.result finished).2.1
  subst scope
  exact ⟨finishFor_sprout_source source prepared (finishWithMatchingSprout finished trees),
    by simp [ScriptLocal.Profile.check, scriptOff]⟩

/-- Authorization provenance of a fresh native block, associated with its
one source-exact family rather than a second accounting witness choice. -/
def NativeSelected {p primitives e} (context : NativeOpeningSecurity p primitives e)
    (family : SelectedFamily p primitives e) : Prop :=
  Observed p.sha p.blake p.sinsemilla p.pedersen e ∧
  ∃ authorized : AuthorizedFamily e Zcash.Primitives.Pallas.group primitives p.blake (NativeSaplingSite p e context)
      (NativeActionSite p e primitives context), family = ⟨_, _, authorized⟩

/-- The selected witness rows belong to these exact returned local
inventories, including their original proof and signing transcripts. -/
def FullLocalSelected {p primitives e keys} (context : FullLocalOpeningSecurity keys primitives e)
    (family : SelectedFamily p primitives e) : Prop :=
  ∃ out : Finished LocalDecision.check, out.result = e.result ∧
    out.Completed .fullLocal (some keys) p.sha p.blake p.sinsemilla p.pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt ∧ out.FullActions e.source.raw (some keys) ∧
    ∃ authorized : AuthorizedFamily e Zcash.Primitives.Pallas.group primitives p.blake
        (JointSaplingSite out keys e context.sapling) (JointActionSite out e primitives context),
      family = ⟨_, _, authorized⟩

/-- A fresh block has only one designated extraction context. A different
proof of membership in the replay cannot change the models or returns. -/
def NativeReplay {p primitives book key result}
    (extract : ∀ e, ReplayScope book key result e → NativeOpeningSecurity p primitives e)
    {e} (family : SelectedFamily p primitives e) : Prop :=
  ∃ member, NativeSelected (extract e member) family

def FullLocalReplay {p primitives book key result keys}
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    {e} (family : SelectedFamily p primitives e) : Prop :=
  ∃ member, FullLocalSelected (extract e member) family

/-- Authorization for an already selected edge. Repeated publication may
retain an earlier route's original evidence instead of rechecking its jobs
under the fresh route. -/
def ReplaySelected {p primitives e} (family : SelectedFamily p primitives e) : Prop :=
  (∃ context, NativeSelected context family) ∨
    ∃ keys, ∃ context : FullLocalOpeningSecurity keys primitives e, FullLocalSelected context family

/-- Monetary preservation for what the native worker *returned*. All fresh
observations come from real validation returns after the rewind. -/
theorem publishNative {p providers realize limit book key result base primitives notes witnesses subsequent priorEdges priorInventory}
    (laws : NativeIOExchanges p providers (replayBackend providers realize))
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → NativeOpeningSecurity p primitives e)
    (selection : ExtractionChoice p primitives (NativeReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen := by
  obtain ⟨tip,common,fresh,picked,owned,agreement,rewound,suffix,sources,seen,_⟩ :=
    publishM_returned (fun _ _ _ done => attemptWith_native_observed laws done) (publishRetained_returned.mp ran) success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination picked).1
  obtain ⟨member,allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest book.tips book.limits book.current.active tip := by
    refine ⟨member, allowed, score tip, contenders tip best.1, ?_⟩
    intro u known policy w total
    have eligible := eligible_iff.mpr ⟨known, policy⟩
    rw [total_unique total (contenders u eligible)]
    exact best.2 u eligible
  refine publication_of_suffix cut incumbent old ?_ pedersen withinCut
    owned greatest agreement rewound suffix sources (fun e mem => .native (seen e mem)) selection security ?_
  · intro e _ authorized
    obtain ⟨member, issued⟩ := authorized
    exact .inl ⟨extract e member, issued⟩
  · intro e mem parent _
    have actual := seen e mem
    have scope : ReplayScope book key result e := ⟨tip, common, fresh, owned, rewound, suffix, mem⟩
    obtain ⟨family⟩ := authorizedFamily_of_native actual parent (extract e scope)
    exact ⟨⟨_, _, family⟩, scope, actual, family, rfl⟩

/-- Receipt-free Action plus local Sapling, at the exact worker publication
callback. The opening provider gets the selected locally authorized output
and original installed edge; it need not produce a native Action receipt. -/
theorem publishFullLocal {p providers realize limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (selected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen := by
  obtain ⟨_,tip,common,fresh,owned,best,agreement,rewound,suffix,sources,_,seen⟩ :=
    publishLocalAuthorizationM laws before contenders ran success
  refine publication_of_suffix cut incumbent old ?_ pedersen withinCut
    owned best agreement rewound suffix sources ?_ selection security ?_
  · intro e _ authorized
    obtain ⟨member, issued⟩ := authorized
    exact .inr ⟨keys, extract e member, issued⟩
  · intro e mem
    obtain ⟨out, same, done, _⟩ := seen e mem
    exact .localProofs ⟨out, same, done⟩
  · intro e mem parent era
    obtain ⟨out, same, done, full⟩ := seen e mem
    rw [selected] at done full
    have scope : ReplayScope book key result e := ⟨tip, common, fresh, owned, rewound, suffix, mem⟩
    obtain ⟨family⟩ := authorizedFamily_of_fullLocal (p := p) (e := e) (out := out)
      same done full parent hash era (extract e scope)
    exact ⟨⟨_, _, family⟩, scope, out, same, done, full, family, rfl⟩

/-- Secure-cut monetary publication on the actual joint state/authorization
route. The published suffix uses the same original sources and selected
openings as the ordinary proof-local route, while its tree/recovery calls are
proved independently of the residual native provider. -/
theorem publishFullLocalState_of_authorizer
    {p providers realize limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
    (ownsState : ∀ b, StateAuthorizer providers.state providers.receiptMode (realize b))
    (sprout : providers.state.trees = true → providers.localSprout = true)
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (selected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state providers.receiptMode e ∧
          (StateInvariant e.before → Installation e) := by
  obtain ⟨_,tip,common,fresh,owned,best,agreement,rewound,suffix,sources,_,seen⟩ :=
    publishRetained_state_local_of_authorizer ownsState sprout laws before contenders ran success
  have authorized := suffix.fullActions (before.rewind rewound) (fun e mem => (seen e mem).1)
  refine ⟨?_, tip,common,fresh,owned,rewound,suffix,
    fun e mem => ⟨(seen e mem).2, (seen e mem).2.monetary⟩⟩
  refine publication_of_suffix cut incumbent old ?_ pedersen withinCut
    owned best agreement rewound suffix sources (fun e mem => .localProofs (seen e mem).1) selection security ?_
  · intro e _ issued
    obtain ⟨member, evidence⟩ := issued
    exact .inr ⟨keys, extract e member, evidence⟩
  · intro e mem parent era
    obtain ⟨out, same, done, full⟩ := authorized e mem
    rw [selected] at done full
    have scope : ReplayScope book key result e := ⟨tip, common, fresh, owned, rewound, suffix, mem⟩
    obtain ⟨family⟩ := authorizedFamily_of_fullLocal (p := p) (e := e) (out := out)
      same done full parent hash era (extract e scope)
    exact ⟨⟨_, _, family⟩, scope, out, same, done, full, family, rfl⟩

/-- Secure-cut specialization for the plain branch worker, without a post-state decorator. -/
theorem publishFullLocalState
    {p providers realize limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
    (enabled : providers.state.enabled = true)
    (sprout : providers.state.trees = true → providers.localSprout = true)
    (laws : LocalIOExchanges p providers
      (replayBackend providers (withState providers.state providers.receiptMode ∘ realize)) .fullLocal)
    (selected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit
      (withState providers.state providers.receiptMode ∘ realize) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state providers.receiptMode e ∧
          (StateInvariant e.before → Installation e) :=
  publishFullLocalState_of_authorizer (fun _ => withState_authorizer enabled) sprout laws selected pedersen hash
    cut incumbent old before contenders withinCut ran success extract selection security

/-- Candidate checking itself never replaces the incumbent. This applies to
both a failed candidate and a successfully stored but not yet selected one. -/
theorem completeKeepsIncumbent {check : Checker IO} {book rank candidate result base initial edges live}
    (history : History base initial book.current.active edges live)
    (ran : Returned (completeM check book rank candidate) result) :
    History base initial result.1.current.active edges live := by
  obtain ⟨s,t,ran⟩ := ran
  unfold completeM at ran
  cases ready : checkedAt book rank candidate with
  | error why =>
    simp only [ready] at ran
    cases ran
    exact history
  | ok pair =>
    obtain ⟨parent, input⟩ := pair
    simp only [ready] at ran
    obtain ⟨checked,_,_,finished⟩ := returned_bind ran
    cases checked <;> cases finished <;> exact history

/-- No partial output, loss, or other ghost-inventory change is installed by
failed/stale selection. A subsequent command still has the incumbent proof. -/
theorem publishRefused {providers realize limit book key result base initial edges live}
    (history : History base initial book.current.active edges live)
    (ran : Returned (publishRetained providers limit realize book key) result) (failed : result.status ≠ .published) :
    History base initial result.book.current.active edges live ∧ result.book.tips = book.tips := by
  obtain ⟨same,tips⟩ := publishRetained_refused ran failed
  exact ⟨same.symm ▸ history, tips⟩

/-- On refusal the next attempt can use the identical selected opening
trace, including zero-value creations and their original block assignments. -/
theorem publishSelectedRefused {p primitives authority providers realize limit book key result base initial edges live}
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges live)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (ran : Returned (publishRetained providers limit realize book key) result) (failed : result.status ≠ .published) :
    (∃ next : ExtractedSuffix p primitives authority base initial result.book.current.active edges live,
      next.trace = incumbent.trace ∧ ∀ block ∈ next.trace, ReplaySelected block.selected) ∧
      result.book.tips = book.tips := by
  obtain ⟨same, tips⟩ := publishRetained_refused ran failed
  refine ⟨?_, tips⟩
  generalize book.current.active = previous at incumbent same
  generalize result.book.current.active = current at same ⊢
  cases same
  exact ⟨incumbent, rfl, old⟩

open Zcash.Primitives.Historical Zcash.Validation.Historical.MixedBlockValidation in
/-- The selected native proof and native transaction signature from this
exact accepted occurrence are independently interpreted. This is a
call-specific premise about the reached provider, not a second proof check. -/
structure NativeSproutOpening {p : Interpreters} {path i j} (native : HistoricalPrimitives)
    (circuit : JoinSplitPlan.CircuitModel) (sha512 : Zcash.Pools.Sprout.Statement.Ed25519.Sha512)
    (call : SproutProofAt p.blake path i j) : Prop where
  provider : JoinSplitProvider native call.edge.before call.edge.source.raw call.edge.result
  signature : ∃ adapter, call.tx.authorization.AdapterMeaning native adapter sha512
  extracts : call.row.Extracts native circuit
  correspondence : call.row.CircuitCorrespondence circuit

open Zcash.Primitives.Historical Zcash.Validation.Historical.MixedBlockValidation in
theorem SproutReplayRoute.nativeProofs {p script native circuit sha512 book key result}
    (seen : ∀ e, ReplayScope book key result e → SproutReplaySource p script e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → NativeSproutOpening (p := p) native circuit sha512 call) :
    SproutReplayRoute p script native circuit sha512 book key result := by
  refine ⟨seen, ?_⟩
  intro i j call ready reached
  have law := meaning call reached
  obtain ⟨adapter, signature⟩ := law.signature
  obtain ⟨sig, proof⟩ := call.checked.native ready.1 (by simpa using law.provider)
  exact call.assign proof law.extracts law.correspondence (signature sig)

/-- The native worker's particular returned trace supplies all fresh source
observations. Only the exact native tree/trace correspondence and reached
proof and signature meanings are supplied separately. -/
theorem nativeSproutReplayRoute {p providers realize limit book key result native circuit sha512}
    (laws : NativeIOExchanges p providers (replayBackend providers realize))
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (trees : ∀ e, ReplayScope book key result e → NativeSproutTrees e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → NativeSproutOpening (p := p) native circuit sha512 call) :
    SproutReplayRoute p providers.script native circuit sha512 book key result := by
  obtain ⟨tip, common, fresh, _, owned, _, rewound, suffix, _, seen, _⟩ :=
    publishM_returned (fun _ _ _ done => attemptWith_native_observed laws done)
      (publishRetained_returned.mp ran) success
  exact SproutReplayRoute.nativeProofs (fun e mem =>
    nativeSproutReplaySource (seen e (mem.on_suffix owned rewound suffix)) (trees e mem) laws.scriptNative) meaning

/-- All five pools on the actual native worker path. The historical cut and
its already fixed Sprout family are restored before fresh extraction. -/
theorem publishNativeOpened
    {p providers realize limit book key result base primitives notes witnesses subsequent priorEdges priorInventory
      native circuit sha512 initialSprout cutOpenings incumbentSprout}
    (laws : NativeIOExchanges p providers (replayBackend providers realize))
    (_nativeProofs : providers.sproutGroth16.mode = .native)
    (_nativeSignatures : providers.joinSplitSignatures = none)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → NativeOpeningSecurity p primitives e)
    (selection : ExtractionChoice p primitives (NativeReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    {ctx : SproutInventoryContext p providers.script native circuit sha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (trees : ∀ e, ReplayScope book key result e → NativeSproutTrees e)
    (meaning : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → NativeSproutOpening (p := p) native circuit sha512 call)
    (sproutSecurity : ReplaySproutSecurity ctx (nativeSproutReplayRoute laws ran success trees meaning) base initialSprout cutOpenings) :
    PublishedOpened key result incumbent sprout (nativeSproutReplayRoute laws ran success trees meaning)
      ReplaySelected selection.Chosen := by
  have published := publishNative laws pedersen cut incumbent old contenders withinCut ran success extract selection security
  exact published.opened cut sprout (nativeSproutReplayRoute laws ran success trees meaning) sproutSecurity

/-- Extraction and setup correspondence depend on the exact Groth16 call.
There is no PHGR extraction premise for this admitted Action-era route. -/
structure LocalSproutExtraction {p : Interpreters} {path i j}
    (circuit : JoinSplitPlan.CircuitModel) (call : SproutProofAt p.blake path i j) : Prop where
  groth16 : call.row.LocalExtracts circuit
  correspondence : call.row.CircuitCorrespondence circuit

/-- Authorization is transaction-level and independent of proof selection;
the adapter and signing transcript are those of this exact call. -/
def ReplaySproutSignature (p : Interpreters) (sha512 : Ed25519.Sha512)
    (book : Book) (key : Ticket) (result : Result) : Prop :=
  ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge →
    ∃ adapter : JoinSplitPlan.Ed25519Adapter, adapter.Valid sha512 call.tx.authorization.input

open Zcash.Validation.Historical.MixedBlockValidation in
theorem nativeReplaySproutSignature {p native sha512 book key result}
    (meaning : ∀ e, ReplayScope book key result e →
      JoinSplitSignatureProvider native e.before e.source.raw e.result)
    (interpret : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge →
      ∃ adapter, call.tx.authorization.AdapterMeaning native adapter sha512) :
    ReplaySproutSignature p sha512 book key result := by
  intro i j call reached
  obtain ⟨adapter, adapterLaw⟩ := interpret call reached
  exact ⟨adapter, adapterLaw (call.checked.nativeSignature (meaning call.edge reached))⟩

open Zcash.Validation.Historical.MixedBlockValidation in
theorem localReplaySproutSignature {p deployment book key result}
    (checked : ∀ e, ReplayScope book key result e → LocalJoinSplitAuthorization deployment p.blake e.result) :
    ReplaySproutSignature p Ed25519.concreteSha512 book key result := by
  intro i j call reached
  exact ⟨_, call.checked.localAuthorization (checked call.edge reached)⟩

/-- On a covered original Groth16 row only the equation from the worker is
used. No native acceptance premise for that row enters this route. -/
theorem SproutReplayRoute.localGroth16 {p script native circuit sha512 book key result}
    (seen : ∀ e, ReplayScope book key result e → SproutReplaySource p script e)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (checked : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → call.row.input.revision = .groth16 → call.row.LocalGroth16)
    (signature : ReplaySproutSignature p sha512 book key result)
    (extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call) :
    SproutReplayRoute p script native circuit sha512 book key result := by
  refine ⟨seen, ?_⟩
  intro i j call source reached
  have law := extract call reached
  have revision := actionEraSproutGroth16 source.1 (domain call.edge reached) call.checked
  obtain ⟨adapter, signed⟩ := signature call reached
  obtain ⟨selected, bound, _⟩ := call.assignFromGroth16 (checked call reached revision)
    law.groth16 law.correspondence signed
  exact ⟨selected, bound⟩

private theorem actualReplay {providers realize limit book key result} {seen : Edge → Prop}
    (checked : ∀ c x (ok : Checked c x),
      Returned (attemptWith providers limit (replayBackend providers realize) c x) (.ok ok) → seen (recorded ok))
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published) :
    ∀ e, ReplayScope book key result e → seen e := by
  obtain ⟨_, _, _, _, owned, _, rewound, suffix, _, observe, _⟩ :=
    publishM_returned checked (publishRetained_returned.mp ran) success
  exact fun e member => observe e (member.on_suffix owned rewound suffix)

/-- Read local Ed25519 authorization of the exact accepted transaction from
the same retained replay as the local Groth16 and tree observations. -/
theorem localReplaySproutSignatureOfReturned {p providers realize limit book key result mode}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (_selected : providers.joinSplitSignatures = some mode)
    (owns : ∀ b, Returned (backend providers) b → JoinSplitSignatureAuthorizer mode.deployment (realize b))
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published) :
    ReplaySproutSignature p Ed25519.concreteSha512 book key result :=
  localReplaySproutSignature (actualReplay (fun _ _ _ done =>
    attemptWith_joinsplitAuthorization laws (fun b issued =>
      replayBackend_signatureAuthorizer (owns b issued)) done) ran success)

open Zcash.Validation.Historical.MixedBlockValidation in
/-- The independently selected native proof composes with the worker's local
tree result and either authorization adapter. In local-signature mode the
native meaning quantifies only over proof jobs. -/
theorem localTreeNativeSproutReplayRoute {p providers realize limit book key result native circuit sha512}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true) (_nativeProofs : providers.sproutGroth16.mode = .native)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (proof : ∀ e, ReplayScope book key result e → JoinSplitProofProvider native e.before e.source.raw e.result)
    (signature : ReplaySproutSignature p sha512 book key result)
    (extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → call.row.Extracts native circuit ∧ call.row.CircuitCorrespondence circuit) :
    SproutReplayRoute p providers.script native circuit sha512 book key result := by
  refine ⟨actualReplay (fun _ _ _ done => attemptWith_sproutSource laws trees done) ran success, ?_⟩
  intro i j call source reached
  have accepted := call.checked.nativeProof source.1 (by simpa using proof call.edge reached)
  obtain ⟨adapter, signed⟩ := signature call reached
  obtain ⟨extracts, correspondence⟩ := extract call reached
  exact call.assign accepted extracts correspondence signed

/-- The selected tree and concrete proof observations are both read from
the worker's fresh replay. Use local or native signature readback at the
same transaction without changing which proof the occurrence uses. -/
theorem localGroth16SproutReplayRoute {p providers realize limit book key result native circuit sha512}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (hash : p.blake = Blake2b256.hash)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (signature : ReplaySproutSignature p sha512 book key result)
    (extract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call) :
    SproutReplayRoute p providers.script native circuit sha512 book key result := by
  have sources : ∀ e, ReplayScope book key result e → SproutReplaySource p providers.script e :=
    actualReplay (fun _ _ _ done => attemptWith_sproutSource laws trees done) ran success
  have verified := actualReplay (fun _ _ _ done => attemptWith_groth16_installed laws ownsProof done) ran success
  refine SproutReplayRoute.localGroth16 sources domain (fun call member revision => ?_) signature extract
  exact (verified call.edge member).checkedLocal (by simpa only [hash] using call.checked) revision

/-- All five pools on the actual local Action/Sapling and local Sprout proof
worker path. The signature readback is independent; in local mode it is
provided by `localReplaySproutSignature`, not by a native receipt premise. -/
theorem publishFullLocalGroth16Opened
    {p providers realize limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory
      native circuit sha512 initialSprout cutOpenings incumbentSprout}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (trees : providers.localSprout = true)
    (_proofs : providers.sproutGroth16.mode ≠ .native)
    (ownsProof : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    {ctx : SproutInventoryContext p providers.script native circuit sha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (signature : ReplaySproutSignature p sha512 book key result)
    (sproutExtract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call)
    (sproutSecurity : ReplaySproutSecurity ctx
      (localGroth16SproutReplayRoute ⟨laws.resources, laws.preparation, laws.completion⟩ trees ownsProof
        hash ran success (fun e mem => (security e mem).era) signature sproutExtract) base initialSprout cutOpenings) :
    PublishedOpened key result incumbent sprout
      (localGroth16SproutReplayRoute ⟨laws.resources, laws.preparation, laws.completion⟩ trees ownsProof
        hash ran success (fun e mem => (security e mem).era) signature sproutExtract)
      ReplaySelected selection.Chosen := by
  have published := publishFullLocal laws keysSelected pedersen hash cut incumbent old before contenders
    withinCut ran success extract selection security
  exact published.opened cut sprout _ sproutSecurity

open Zcash.Runtime.Historical.BranchProbe.WorkerPublication in
/-- The spool-wrapped selector supplies fresh observations from the same
positive calls that were allowed into the private replay after acknowledgment.
The cut and opening choices are indexed by this returned book. -/
theorem streamedFullLocalOpened
    {p providers realize context spool spoolFailed limit book key result keys base primitives notes witnesses subsequent
      priorEdges priorInventory native circuit initialSprout cutOpenings incumbentSprout signatureMode}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (trees : providers.localSprout = true)
    (proofs : ∀ b, Returned (backend providers) b →
      JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (_signatures : providers.joinSplitSignatures = some signatureMode)
    (ownsSignatures : ∀ b, Returned (backend providers) b →
      JoinSplitSignatureAuthorizer signatureMode.deployment (realize b))
    (keysSelected : providers.localSapling = some keys)
    (pedersen : p.pedersen = Zcash.Primitives.Pedersen.Protocol.tree)
    (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool spoolFailed) limit book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    {ctx : SproutInventoryContext p providers.script native circuit Ed25519.concreteSha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (sproutExtract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call)
    (sproutSecurity : ∀ route : SproutReplayRoute p providers.script native circuit Ed25519.concreteSha512 book key result,
      ReplaySproutSecurity ctx route base initialSprout cutOpenings) :
    ∃ route : SproutReplayRoute p providers.script native circuit Ed25519.concreteSha512 book key result,
      PublishedOpened key result incumbent sprout route ReplaySelected selection.Chosen := by
  let Seen (edge : Edge) : Prop :=
    LocalProofObserved p LocalDecision.check .fullLocal providers.localSapling edge ∧
      SproutReplaySource p providers.script edge ∧ LocalSproutGroth16 p edge ∧
      MixedBlockValidation.LocalJoinSplitAuthorization signatureMode.deployment p.blake edge.result
  have stateLaws : StateIOExchanges p providers (replayBackend providers realize) :=
    ⟨laws.resources,laws.preparation,laws.completion⟩
  have observed c x (ok : Checked c x)
      (done : Returned (persistAttempt context spool spoolFailed
        (attemptWith providers limit (replayBackend providers realize)) c x) (.ok ok)) : Seen (recorded ok) := by
    have checked := persistAttempt_readback done
    exact ⟨attemptWithLocalIronwood_observed laws checked, attemptWith_sproutSource stateLaws trees checked,
      attemptWith_groth16_installed stateLaws proofs checked,
      attemptWith_joinsplitAuthorization stateLaws (fun b issued => replayBackend_signatureAuthorizer
        (ownsSignatures b issued)) checked⟩
  obtain ⟨tip,common,fresh,picked,owned,agrees,rewound,suffix,sources,seen,_⟩ := publishM_returned observed ran success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination picked).1
  obtain ⟨member,allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest book.tips book.limits book.current.active tip := by
    refine ⟨member,allowed,score tip,(contenders tip best.1).work,?_⟩
    intro u known policy w total
    have eligible := eligible_iff.mpr ⟨known,policy⟩
    rw [total_unique total (contenders u eligible).work]
    exact best.2 u eligible
  have onReplay e (on : ReplayScope book key result e) : Seen e := seen e (on.on_suffix owned rewound suffix)
  have signature : ReplaySproutSignature p Ed25519.concreteSha512 book key result :=
    localReplaySproutSignature (fun e mem => (onReplay e mem).2.2.2)
  have route : SproutReplayRoute p providers.script native circuit Ed25519.concreteSha512 book key result := by
    refine SproutReplayRoute.localGroth16 (fun e mem => (onReplay e mem).2.1)
      (fun e mem => (security e mem).era) (fun call mem revision => ?_) signature sproutExtract
    exact (onReplay call.edge mem).2.2.1.checkedLocal (by simpa only [hash] using call.checked) revision
  have authorized := suffix.fullActions (before.rewind rewound) (fun e mem => (seen e mem).1)
  have published : Published key result incumbent ReplaySelected selection.Chosen := by
    refine publication_of_suffix cut incumbent old ?_ pedersen withinCut
      owned greatest agrees rewound suffix sources (fun e mem => .localProofs (seen e mem).1) selection security ?_
    · intro e _ issued
      obtain ⟨member, evidence⟩ := issued
      exact .inr ⟨keys,extract e member,evidence⟩
    · intro e mem parent era
      obtain ⟨out,same,done,full⟩ := authorized e mem
      rw [keysSelected] at done full
      have scope : ReplayScope book key result e := ⟨tip,common,fresh,owned,rewound,suffix,mem⟩
      obtain ⟨family⟩ := authorizedFamily_of_fullLocal (p := p) (e := e) (out := out)
        same done full parent hash era (extract e scope)
      exact ⟨⟨_,_,family⟩,scope,out,same,done,full,family,rfl⟩
  exact ⟨route, published.opened cut sprout route (sproutSecurity route)⟩

/-- Failed private replay and stale selection preserve both exact ghost
inventories and the assignment family. A healthy retry can apply the same
publication theorem using these transported incumbent objects. -/
theorem publishOpenedRefused {p primitives authority script native circuit sha512 providers realize limit book key result
    base initial initialSprout cutOpenings edges live liveSprout}
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges live)
    (ctx : SproutInventoryContext p script native circuit sha512 book.current.active)
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active liveSprout)
    (ran : Returned (publishRetained providers limit realize book key) result) (failed : result.status ≠ .published) :
    ∃ same : result.book.current.active = book.current.active,
      let kept : ExtractedSuffix p primitives authority base initial result.book.current.active edges live :=
        same.symm ▸ incumbent
      let keptCtx : SproutInventoryContext p script native circuit sha512 result.book.current.active := same.symm ▸ ctx
      kept.trace = incumbent.trace ∧
        OpenedHistory keptCtx base initial initialSprout cutOpenings edges live liveSprout ∧
        result.book.tips = book.tips := by
  obtain ⟨same, tips⟩ := publishRetained_refused ran failed
  refine ⟨same, ?_⟩
  generalize book.current.active = previous at incumbent ctx sprout same
  generalize result.book.current.active = current at same ⊢
  cases same
  exact ⟨rfl, ⟨incumbent.history, sprout⟩, tips⟩

end Zcash.Chain.Historical.Monetary

-- The selected concrete Action verifier is an opt-in legacy import.
import Zcash.Chain.Historical.Monetary
import Zcash.Chain.Historical.Monetary.ActionLocal
import Zcash.Runtime.Historical.LocalPublication
import Zcash.Runtime.Historical.StateRecoveryPublication

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives BranchStagedIO

/-- The ordinary worker route, with the original native Script and Sprout
selections. Transport laws speak only about replies actually received. -/
structure NativeIOExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) : Prop where
  saplingNative : providers.localSapling = none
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
    (ran : Returned (attemptWith providers limit realize false none c x) (.ok ok)) :
    ∃ b, Returned (backend providers) b ∧ Returns (validateM (realize b) c x) (.ok ok) := by
  have applicable := attemptWith_era_supported ran
  obtain ⟨s,t,ran⟩ := ran
  unfold attemptWith at ran
  by_cases blocked : c.generation ≥ limit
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
      simp only [laws.saplingNative, laws.scriptNative, Bool.false_eq_true, ↓reduceIte] at after
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          have same : .error (.ok accepted) = ret := by
            dsimp only at done
            repeat' first
              | exact (EST.Out.ok.inj done).1
              | (obtain ⟨⟨⟩,_,_,last⟩ := returned_bind done; exact (EST.Out.ok.inj last).1)
              | split at done
          rcases eq with eq | eq
          · have owned := Except.ok.inj (Except.error.inj (same.trans eq))
            cases owned
            exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases same.trans eq
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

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
    (ran : Returned (attemptWith providers limit realize false none c x) (.ok ok)) :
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
    (ran : Returned (publishRetained providers limit realize false none book key) result) (success : result.status = .published)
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
theorem publishFullLocal {p providers realize sprout limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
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
    (ran : Returned (publishRetained providers limit realize sprout (standaloneAction .fullLocal) book key) result) (success : result.status = .published)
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
    {p providers realize sproutMode limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
    (ownsState : ∀ b, StateAuthorizer providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome)
      (realize b))
    (sprout : providers.state.trees = true → sproutMode = true)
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
    (ran : Returned (publishRetained providers limit realize sproutMode (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) e ∧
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
    {p providers realize sproutMode limit book key result keys base primitives notes witnesses subsequent priorEdges priorInventory}
    (enabled : providers.state.enabled = true)
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : LocalIOExchanges p providers
      (replayBackend providers
        (withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ realize)) .fullLocal)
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
      (withState providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) ∘ realize)
      sproutMode (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result selection e) :
    Published key result incumbent ReplaySelected selection.Chosen ∧
      ∃ tip common fresh, key = ticket book tip ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
        Suffix common fresh result.book.current.active ∧
        ∀ e ∈ fresh, LocalStateObserved p providers.state (ProofMode.fullLocal.receiptMode providers.localSapling.isSome) e ∧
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
theorem publishRefused {providers realize sprout actions limit book key result base initial edges live}
    (history : History base initial book.current.active edges live)
    (ran : Returned (publishRetained providers limit realize sprout actions book key) result) (failed : result.status ≠ .published) :
    History base initial result.book.current.active edges live ∧ result.book.tips = book.tips := by
  obtain ⟨same,tips⟩ := publishRetained_refused ran failed
  exact ⟨same.symm ▸ history, tips⟩

/-- On refusal the next attempt can use the identical selected opening
trace, including zero-value creations and their original block assignments. -/
theorem publishSelectedRefused {p primitives authority providers realize sprout actions limit book key result base initial edges live}
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges live)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (ran : Returned (publishRetained providers limit realize sprout actions book key) result) (failed : result.status ≠ .published) :
    (∃ next : ExtractedSuffix p primitives authority base initial result.book.current.active edges live,
      next.trace = incumbent.trace ∧ ∀ block ∈ next.trace, ReplaySelected block.selected) ∧
      result.book.tips = book.tips := by
  obtain ⟨same, tips⟩ := publishRetained_refused ran failed
  refine ⟨?_, tips⟩
  generalize book.current.active = previous at incumbent same
  generalize result.book.current.active = current at same ⊢
  cases same
  exact ⟨incumbent, rfl, old⟩

end Zcash.Chain.Historical.Monetary

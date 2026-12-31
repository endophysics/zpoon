module

public import Zcash.Experimental.NU8.Acceptance.LocalRecoverySource
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalRecovery
open Zcash.Pools.Orchard Zcash.Encoding.Fields Zcash.Validation.Historical
open Economics.LocalRecovery (collect collected)
open Zcash.Pools.Orchard.Recovery.LocalExec (primitives)

/-- The selected consumer fixes the complete recovery interpretation. All
other meanings, and the same deployment and represented parent, are retained. -/
def meaning (m : Meaning) : Meaning := {m with recovery := primitives}

structure Residual (m : Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan)
    (r : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build r.scripts r.old
  shielded : MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs plan) r.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) r.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) r.shielded

theorem Residual.evidence {c : Economics.Candidate} {m build plan r} (h : Residual m build plan r)
    (produced : collect c.job = .ok r.recovery) : Evidence (meaning m) build plan r :=
  ⟨h.transparent,h.shielded,h.binding,h.encoding,(collected produced).2.2.2⟩

structure Installed (m : Meaning) (q : Scope) (s : State) : Prop where
  step : ∃ build c w r a trees mmr, Transition (meaning m) q s build c w r a trees mmr ∧
    collect c.job = .ok r.recovery ∧ LocalRecoverySource.Extracted c.prepared

theorem Installed.source {m q s} (i : Installed m q s) : Source (meaning m) q s := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,_,_⟩ := i.step
  exact ⟨build,c,w,r,a,trees,mmr,step⟩

theorem Execution.installed {m q build header r out c w a trees mmr}
    (ran : Acceptance.Execution m.sha m.pedersen m.sinsemilla build q header r out c w a trees mmr)
    (prior : Fidelity (meaning m) q.before)
    (headerLaw : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (evidence : Residual m build w.plan r) (produced : collect c.job = .ok r.recovery) :
    Installed m q out.after :=
  ⟨build,c,w,r,a,trees,mmr,ran.sound (m := meaning m) prior headerLaw (evidence.evidence produced),produced,
    LocalRecoverySource.extracted ran.prepared.policy⟩

/-- Pure acceptance verifies exactly the replies for its own candidate. The
producer equation binds the call; no truth condition on its operations does. -/
theorem validate_installed {m q build header r out}
    (prior : Fidelity (meaning m) q.before)
    (headerLaw : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (selected : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w →
      collect c.job = .ok r.recovery ∧ Residual m build w.plan r)
    (ok : validate m.sha m.pedersen m.sinsemilla build q header r = .ok out) : Installed m q out.after := by
  obtain ⟨c,w,a,trees,mmr,ran⟩ := validate_steps ok
  obtain ⟨produced,evidence⟩ := selected c w ran.prepared ran.checked
  exact Execution.installed ran prior headerLaw evidence produced

structure Faithful (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  collection : ∀ c plan r, b.collect c plan = .ok r →
    collect c.job = .ok r.recovery ∧ Residual m b.build plan r
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

theorem validateM_installed {m q b out} (prior : Fidelity (meaning m) q.before)
    (selected : Faithful m q b) (ok : validateM b q = .ok out) : Installed m q out.after := by
  obtain ⟨c,w,a,trees,mmr,r,done,ran⟩ := validateM_steps selected.hashes selected.sapling selected.action ok
  obtain ⟨produced,evidence⟩ := selected.collection c w.plan r done
  exact Execution.installed ran prior (selected.header _) evidence produced

/-- Pure/staged callers provide only the three unrelated authorization
records. Recovery is issued exactly once on the selected candidate, after
an earlier refusal (if any) has short-circuited the authorization collector. -/
def withLocal [Monad m] (b : Backend m)
    (authorization : Economics.Candidate → MixedShielded.Plan →
      m (Except Failure (Policy.Answers × OldScript.Transcript × List MixedShielded.Evidence))) : Backend m :=
  { b with collect := fun c plan => do
      let supplied ← authorization c plan
      return supplied.bind fun (scripts,old,shielded) =>
        (collect c.job).map (fun recovery => ⟨scripts,old,shielded,recovery⟩) }

theorem staged_installed {m q b authorization out}
    (prior : Fidelity (meaning m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send))
    (header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner)
    (sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla b.action)
    (other : ∀ c plan r, (withLocal (m := Id) b authorization).collect c plan = .ok r →
      Residual m b.build plan r)
    (ok : validateM (withLocal b authorization) q = .ok out) : Installed m q out.after := by
  refine validateM_installed (b := withLocal b authorization) prior ⟨hashes,header,?_,sapling,action⟩ ok
  intro c plan r supplied
  have residual := other c plan r supplied
  refine ⟨?_,residual⟩
  change (authorization c plan).bind (fun (scripts,old,shielded) =>
    (collect c.job).map (fun recovery => (⟨scripts,old,shielded,recovery⟩ : Answers))) = .ok r at supplied
  cases auth : authorization c plan with
  | error e => simp [auth,Except.bind] at supplied
  | ok tuple =>
    obtain ⟨_,_,_⟩ := tuple
    cases localResult : collect c.job with
    | error e => simp [auth,Except.bind,localResult,Except.map] at supplied
    | ok replies =>
      simp only [auth,Except.bind,localResult,Except.map,Except.ok.injEq] at supplied
      cases supplied
      rfl

/-- The ledger accepted by the very same transition retains the recovered
occurrence and the full funding, including payout matching. -/
theorem occurrence_at {m q s build c w r a trees mmr} {i : Nat} {action : WireV5.Action.View}
    (t : Transition (meaning m) q s build c w r a trees mmr)
    (original : LocalRecoverySource.Extracted c.prepared)
    (hit : (Economics.recoveryJob c.prepared).actions[i]? = some action) :
    let j := Economics.recoveryJob c.prepared
    ∃ (first last : Cursor) (trace : Recovery.Trace) (output : RecoveredOutput) (note : Recovery.Note),
      WireV5.Action.ViewWireSpec first action last ∧ first.bytes = j.source.bytes ∧
      Economics.LocalRecovery.InCoinbase j action ∧
      Recovery.wire action.nullifier = j.source.bytes.extract (action.span.start + 32) (action.span.start + 64) ∧
      r.recovery.ironwoodRecovery[i]? = some trace ∧ a.ledger.replies.recoveredOutputs[i]? = some output ∧
      IronwoodRecovery.Entry (Economics.localPrimitives primitives) j.source.bytes j.rawSha256 j.branchId
        i action trace output note ∧ note.plaintext.size = 564 ∧ note.memo.size = 512 ∧
      output.recipient = note.diversifier ++ note.pkd ∧ output.value = Int.ofNat note.value ∧
      output.plaintextVersion = 3 ∧
      Economics.Settlement q.before.profile q.before.parent.economics c.schedule
        c.prepared.proposal.rows c.prepared.proposal.economics := by
  obtain ⟨first,last,wire,bytes,within⟩ := original.action hit
  obtain ⟨trace,output,note,traced,result,_,entry⟩ := t.economic.recovery.atAction hit
  have encoded := Recovery.related_encoding entry.recovered i
  exact ⟨first,last,trace,output,note,wire,bytes,within,bytes ▸ LocalRecoverySource.rho_of_wire wire,
    traced,t.economic.replies.symm ▸ result,
    entry,encoded.1,encoded.2.2.2.2.2.2.1,congrArg RecoveredOutput.recipient entry.projected,
    entry.projected ▸ encoded.2.2.2.2.2.2.2.2.2.1,entry.projected ▸ encoded.2.2.2.2.2.2.2.2.2.2,
    t.economic.settlement⟩

end Zcash.Experimental.NU8.Acceptance.LocalRecovery

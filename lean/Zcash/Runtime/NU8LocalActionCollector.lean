module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalSaplingProofs
import all Zcash.Runtime.NU8LocalSapling
import Zcash.Primitives.EthLib.Base.Proofs.MapM
public import Zcash.Runtime.NU8LocalAction
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire NU8LocalSapling

/-- A native packet or a Sapling gate cannot supply an Action result. Only a
successful invocation of the selected Action checker can add such a row. -/
@[expose] def CheckedBy (verify : LocalActionCheck.Checker) (es : List MixedShielded.Evidence) : Prop :=
  ∀ e ∈ es, ∀ a, e.action? = some a → a.residual.checker = verify

private theorem packet_origin {response e} (decoded : evidence response = .ok [e]) :
    MixedShielded.Evidence.action? e = none := by
  unfold evidence at decoded
  obtain ⟨packets,_,decoded⟩ := EthLib.Base.bind_ok_iff.mp decoded
  cases ht : packets.mapM decodeEvidence with
  | error => simp [ht,Except.mapError] at decoded
  | ok rows =>
    simp only [ht,Except.mapError,Except.ok.injEq] at decoded
    subst rows
    obtain ⟨_,_,atRow⟩ := EthLib.Base.mapM_ok_mem ht e List.mem_cons_self
    exact NU8BatchWire.decoder_noAction atRow

private def Advance (verify : LocalActionCheck.Checker) (old : NU8LocalSapling.State) :
    ForInStep NU8LocalSapling.State → Prop
  | .done next => ∃ err, next.1 = some (.error err)
  | .yield next => ∃ e, next.1 = none ∧ next.2.2.2.1 = old.2.2.2.1.push e ∧
      ∀ a, e.action? = some a → a.residual.checker = verify

private theorem join {verify} (slots : List Slot)
    (body : Slot → NU8LocalSapling.State → IO (ForInStep NU8LocalSapling.State))
    (step : ∀ slot old s r t, body slot old s = .ok r t → Advance verify old r)
    {old out : NU8LocalSapling.State} {s t : NU8LocalSapling.World}
    (start : old.1 = none) (earlier : CheckedBy verify old.2.2.2.1.toList)
    (ran : forIn slots old body s = .ok out t) :
    (∃ err, out.1 = some (.error err)) ∨ out.1 = none ∧ CheckedBy verify out.2.2.2.1.toList := by
  induction slots generalizing old s with
  | nil => rw [List.forIn_nil] at ran; cases ran; exact .inr ⟨start,earlier⟩
  | cons slot slots ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨r,u,entered,next⟩ := returned_bind ran
    have one := step slot old s r u entered
    cases r with
    | done => cases next; exact .inl one
    | yield =>
      obtain ⟨e,clear,pushed,selected⟩ := one
      apply ih clear _ next
      rw [pushed,Array.toList_push]
      intro row mem
      rcases List.mem_append.mp mem with prev | last
      · exact earlier row prev
      · cases List.mem_singleton.mp last; exact selected

set_option maxHeartbeats 1000000 in
/-- Read the actual slot loop, including the pooled branch and any selected
Sapling checker. This is provenance, independent of the signature meaning. -/
theorem collected {session pool observe keys localTrace verify reporter compare limits native p trace s es rows t}
    (ran : runSelected session pool observe (Option.map (fun k => NU8LocalSapling.check k session p localTrace) keys)
      (some (LocalActionCheck.covers,check verify session p reporter)) compare limits native p trace s =
        .ok (.ok (es,rows)) t) : CheckedBy verify es := by
  unfold runSelected at ran
  simp only [Option.map_some,Option.getD_some,Option.isSome_map] at ran
  cases made : schedule session p limits keys.isSome LocalActionCheck.covers with
  | error err => simp only [made] at ran; cases ran
  | ok slots =>
    simp only [made] at ran
    obtain ⟨encoded,u,ret,ran⟩ := returned_bind ran
    change EST.Out.ok slots s = .ok encoded u at ret
    cases ret
    by_cases cap : NU8ParallelWire.admit limits.requestBytes 0
        ((slots.filterMap fun x => x.packet.map fun q => (x.job,q)).map Prod.snd) = true <;>
      simp only [cap,↓reduceIte] at ran
    case' neg => cases ran
    cases pool
    case' some pool =>
      iterate 2 obtain ⟨_,_,_,ran⟩ := returned_bind ran
      obtain ⟨replies,_,_,ran⟩ := returned_bind ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      cases replies
      case' error => cases ran
    all_goals
      obtain ⟨parallel,_,_,ran⟩ := returned_bind ran
      obtain ⟨ended,_,iterated,rest⟩ := returned_bind ran
      suffices reached : (∃ err, ended.1 = some (.error err)) ∨
          ended.1 = none ∧ CheckedBy verify ended.2.2.2.1.toList by
        rcases reached with ⟨err,closed⟩ | ⟨clear,source⟩
        · simp only [closed] at rest; cases rest
        · simp only [clear] at rest
          split at rest <;> cases rest
          exact source
      refine join slots _ ?_ rfl (by simp [CheckedBy]) iterated
      intro slot old w step z got
      revert step z
      change Returns _ w (Advance verify old)
      cases packet : slot.packet with
      | none =>
        by_cases sapling : (slot.job.pool == .sapling) = true
        · simp only [sapling,↓reduceIte]
          cases keys with
          | none => exact pureReturn ⟨_,rfl⟩
          | some k =>
            simp only [Option.map_some]
            refine through ?_
            intro answer u received
            cases answer with
            | error e => exact pureReturn ⟨e,rfl⟩
            | ok e =>
              obtain ⟨a,rfl,_⟩ := NU8LocalSapling.checked received (by simpa using sapling)
              exact pureReturn ⟨_,rfl,rfl,by intro a hit; cases hit⟩
        · simp only [sapling]
          refine through ?_
          intro answer u received
          cases answer with
          | error e => exact pureReturn ⟨e,rfl⟩
          | ok e => exact pureReturn ⟨e,rfl,rfl,fun _ => NU8BatchWire.actionChecker received⟩
      | some q =>
        cases present : old.2.1
        case' none => refine through ?_; intro packet _ _
        case' some pending =>
          cases pending
          case' nil => exact pureReturn ⟨_,rfl⟩
          case' cons packet pending => refine pass ?_
        all_goals
          split
          · exact pureReturn ⟨_,rfl⟩
          · refine through ?_; intro _ _ _
            split
            · rename_i e decoded
              refine pass ?_
              refine through ?_; intro decision _ _
              cases decision with
              | error f => exact pureReturn ⟨f,rfl⟩
              | ok value =>
                exact pureReturn ⟨e,rfl,rfl,by intro a hit; rw [packet_origin decoded] at hit; cases hit⟩
            · exact pureReturn ⟨_,rfl⟩
            · exact pureReturn ⟨_,rfl⟩

end Zcash.Runtime.NU8LocalAction

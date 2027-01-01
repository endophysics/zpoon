module

public import Zcash.Experimental.NU8.Acceptance.LateSapling
public import Zcash.Experimental.NU8.Acceptance.LateAction
public import Zcash.Experimental.NU8.Acceptance.LateRecovery
public import Zcash.Experimental.NU8.Acceptance.LateTransparent
public import Zcash.Experimental.NU8.Acceptance.LateState
public import Zcash.Experimental.NU8.Acceptance.ReadyProofs
public import Zcash.Runtime.NU8LocalAction
public import Zcash.Runtime.NU8LocalSapling

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Zcash.Experimental.NU8 Acceptance
open Zcash.Validation.Historical

/-- The positive part is only the successful prefix, on these exact bytes,
    generation and parent. It does not contain an authorization or state
    successor. The header reply is tied to the actual original request. -/
structure LateHeader (q : Scope) (c : Economics.Candidate) (header : HeaderRecord) : Prop where
  supported : Supported q
  prepared : Economics.staged (Digest.send Digest.sha) q = .ok c
  reply : ∃ r, Header.prepare q c.prepared.block = .ok header ∧
    Header.complete (Header.request q c.prepared.block) header r = .ok header

structure LatePlan (q : Scope) (c : Economics.Candidate) (w : Work) : Prop where
  header : LateHeader q c w.header
  planned : beginWithHeader q c (.ok w.header) = .ok w

theorem LateHeader.original {q c head} (p : LateHeader q c head) : Economics.PreparedFrom Digest.sha q c :=
  Economics.staged_sound (Digest.truth Digest.sha q.input.job) p.prepared

theorem LatePlan.scheduled {q c w} (p : LatePlan q c w) : MixedShielded.prepare c.prepared = .ok w.plan := by
  have ran := p.planned
  cases h : effects q.before c.prepared with
  | error why => simp [beginWithHeader,h,bind,Except.bind] at ran
  | ok effects =>
    cases jobs : MixedShielded.prepare c.prepared with
    | error why => simp [beginWithHeader,h,jobs,bind,Except.bind,Except.mapError] at ran
    | ok plan =>
      have same : (⟨w.header,effects,plan⟩ : Work) = w := by
        simpa [beginWithHeader,h,jobs,bind,Except.bind,Except.mapError,pure,Except.pure] using ran
      exact congrArg (fun w : Work => Except.ok w.plan) same

/-- An original transaction, its resolved coins and its scheduled shielded
    row are related at the same physical ordinal even on a failed attempt. -/
theorem LatePlan.original_at {q c w i tx} (p : LatePlan q c w)
    (atTx : c.prepared.block.view.transactions[i]? = some tx) :
    ∃ resolved sig scheduled, c.prepared.proposal.rows[i]? = some resolved ∧
      c.prepared.proposal.signatures[i]? = some sig ∧ w.plan.rows[i]? = some scheduled ∧
      resolved.frame.request = ⟨i,tx.source,.all⟩ ∧ Coins.Aligned resolved.frame.inputs resolved.spent ∧
      MixedShielded.row c.prepared.request.parent.economics.cut i tx resolved sig = .ok scheduled := by
  obtain ⟨_,r,s,row,_,found,digest,planned,_,_,request,_,_,coins,selected⟩ :=
    MixedShielded.original_at p.header.original.policy p.scheduled atTx
  exact ⟨r,s,row,found,digest,planned,request,coins,selected⟩

/-- The occurrence is the physical slot of the plan computed by `beginWithHeader`;
    it cannot come from an error string, a receipt or a parallel inventory. -/
structure LateJob (w : Work) (position : Nat) (j : MixedShielded.Job) : Prop where
  original : (MixedShielded.jobs w.plan)[position]? = some j

/-- `residual` is the route that checks proof and Binding without authorizing
    every SpendAuth. In particular no false SpendAuth judgment is inhabited
    in the residual arm; that case needs the ordered fallback/audit proof. -/
inductive LateShielded (w : Work) (position : Nat) (j : MixedShielded.Job) : Failure → Prop where
  | sapling (slot : LateJob w position j) (chosen : LocalSaplingCheck.select j = .ok (some site))
      (bad : LocalSaplingCheck.Refuses keys site.wire f) : LateShielded w position j (NU8LocalSapling.failure j f)
  | individual (slot : LateJob w position j) (chosen : LocalActionCheck.select j = .ok (some site))
      (decoded : LocalActionCheck.prepare site = .ok prepared)
      (bad : LocalActionCheck.Refuses accepts true prepared f) : LateShielded w position j (NU8LocalAction.failure j f)
  | residual (slot : LateJob w position j) (chosen : LocalActionCheck.select j = .ok (some site))
      (decoded : LocalActionCheck.prepare site = .ok prepared)
      (bad : LocalActionCheck.Refuses accepts false prepared f) : LateShielded w position j (NU8LocalAction.failure j f)

/-- Independently meaningful late refusals at the original scope. The
    hypotheses for reaching a particular gate are deliberately local to that
    constructor, so different defects do not imply a universal first error.
    No constructor refers to `Ready`, a worker's result, or publication. -/
inductive LateRefusal (q : Scope) : Failure → Prop where
  | effects (preceding : LateHeader q c header) (invalid : LateState.EffectsRefusal q c f) : LateRefusal q f
  | transparent (preceding : LatePlan q c w)
      (invalid : LateTransparent.Refuses c.prepared build scripts old f) : LateRefusal q f
  | shielded (preceding : LatePlan q c w)
      (transparent : Transparent.check c.prepared build scripts old = .ok charged)
      (invalid : LateShielded w position j f) : LateRefusal q f
  | recovery (preceding : LatePlan q c w)
      (bound : Economics.PreparedFrom Digest.sha q c)
      (transparent : Transparent.check c.prepared build scripts old = .ok charged)
      (invalid : LateRecovery.Refuses c.job i stop) :
      LateRefusal q (Economics.LocalRecovery.Refusal.note i stop).failure
  | payout (preceding : LatePlan q c w)
      (unpaid : ¬ Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
      LateRefusal q (.rejected .payout)
  | history (preceding : LatePlan q c w) (invalid : LateState.HistoryRefusal q c w trees f) : LateRefusal q f

end Zcash.Runtime.NU8AcceptanceSession

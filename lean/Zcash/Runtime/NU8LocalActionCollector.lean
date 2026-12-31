module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8LocalSaplingProofs
import all Zcash.Runtime.NU8LocalSapling
import Zcash.Primitives.EthLib.Base.Proofs.MapM
public import Zcash.Runtime.NU8LocalAction
public import Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Experimental.NU8 Acceptance NU8MixedShieldedWire NU8LocalSapling
open Zcash.Validation.Historical

private inductive Aligned (R : α → β → Prop) : List α → List β → Prop
  | nil : Aligned R [] []
  | cons : R x y → Aligned R xs ys → Aligned R (x :: xs) (y :: ys)

private theorem Aligned.at {R : α → β → Prop} {xs ys} (h : Aligned R xs ys)
    {i : Nat} {x y} (first : xs[i]? = some x) (second : ys[i]? = some y) : R x y := by
  induction h generalizing i x y with
  | nil => cases first
  | cons here _ ih =>
    cases i with
    | zero => cases Option.some.inj first; cases Option.some.inj second; exact here
    | succ i => exact ih first second

private theorem Aligned.all {R : α → β → Prop} {P : β → Prop} {xs ys}
    (h : Aligned R xs ys) (one : ∀ x y, R x y → P y) : ∀ y ∈ ys, P y := by
  induction h with
  | nil => simp
  | cons here _ ih =>
    intro y seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact one _ _ here
    · exact ih y later

private theorem schedule_map {α β ε : Type} {f : α → Except ε β} {read : β → α} {P : β → Prop}
    {xs : List α} {ys : List β}
    (slot : ∀ x y, f x = .ok y → read y = x ∧ P y)
    (ran : xs.mapM f = .ok ys) : ys.map read = xs ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => cases ran; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,ys,first,tail,rfl⟩ := EthLib.Base.mapM_cons_ok.mp ran
    obtain ⟨same,one⟩ := slot x y first
    obtain ⟨rest,others⟩ := ih tail
    exact ⟨by simp only [List.map_cons,same,rest],fun z mem =>
      (List.mem_cons.mp mem).elim (fun hit => hit.symm ▸ one) (others z)⟩

private theorem Aligned.scheduleAt {R : α → β → Prop} {read : α → γ}
    {slots : List α} {rows : List β} {orig : List γ} {i : Nat} {x : γ} {y : β}
    (h : Aligned R slots rows) (order : slots.map read = orig)
    (first : orig[i]? = some x) (second : rows[i]? = some y) :
    ∃ slot, read slot = x ∧ R slot y := by
  rw [← order,List.getElem?_map] at first
  obtain ⟨slot,slotAt,same⟩ := Option.map_eq_some_iff.mp first
  exact ⟨slot,same,h.at slotAt second⟩

/-- At each Sapling position the selected collector returned the actual
live gate result, or (if no key was selected) no local result. -/
@[expose] def SaplingResult (keys : Option SaplingGroth16.Keys) (session : Nat)
    (p : MixedShielded.Plan) (i : Nat) (j : MixedShielded.Job)
    (localResult : Option LocalSaplingCheck.Evidence) : Prop :=
  j.pool = .sapling → match keys with
  | none => localResult = none
  | some k => ∃ a, localResult = some a ∧
      LocalSaplingCheck.run k (LocalSaplingCheck.owner session p.prepared i) j = .ok (some a)

@[expose] def SaplingRows (keys : Option SaplingGroth16.Keys) (session : Nat)
    (p : MixedShielded.Plan) (read : α → Option LocalSaplingCheck.Evidence) (rows : List α) : Prop :=
  ∀ i j e, (MixedShielded.jobs p)[i]? = some j → rows[i]? = some e →
    SaplingResult keys session p i j (read e)

theorem SaplingRows.map {keys session p} {read : α → Option LocalSaplingCheck.Evidence}
    {read' : β → Option LocalSaplingCheck.Evidence} {rows f}
    (h : SaplingRows keys session p read rows) (same : ∀ row, read' (f row) = read row) :
    SaplingRows keys session p read' (rows.map f) := by
  intro i j e jobAt rowAt
  obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using rowAt)
  rw [same]
  exact h i j row jobAt atRow

theorem SaplingRows.source {keys session p rows}
    (h : SaplingRows keys session p MixedShielded.Evidence.local? rows)
    (selected : ∀ i j e, (MixedShielded.jobs p)[i]? = some j → rows[i]? = some e →
      ActionLocalSelection.selected p.prepared session i j e.action? = true) :
    ActionLocalSelection.SaplingSource keys session p rows := by
  intro i j e jobAt rowAt
  have raw := h i j e jobAt rowAt
  cases e with
  | localSapling a =>
    have pool := ActionLocalSelection.uncovered (selected i j _ jobAt rowAt)
    cases keys with
    | none => cases raw pool
    | some k =>
      obtain ⟨_,eq,checked⟩ := raw pool
      cases Option.some.inj eq
      exact ⟨k,rfl,checked⟩
  | mk | localAction | conditionalAction =>
    intro hasKeys pool
    cases keys with
    | none => cases hasKeys
    | some k =>
      obtain ⟨_,eq,_⟩ := raw pool
      cases eq

/-- A native packet or a Sapling gate cannot supply an Action result. Only a
successful invocation of the selected Action checker can add such a row. -/
@[expose] def CheckedBy (verify : LocalActionCheck.Checker) (es : List MixedShielded.Evidence) : Prop :=
  ∀ e ∈ es, ∀ a, e.action? = some a → a.residual.checker = verify

private theorem decoder_native {packet e} (ok : decodeEvidence packet = .ok e) :
    e.action? = none ∧ e.local? = none := by
  unfold decodeEvidence at ok
  split at ok
  · unfold decodeFailure at ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    cases ok
  · obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    unfold decodeCalls at ok
    repeat' obtain ⟨_,_,ok⟩ := EthLib.Base.bind_ok_iff.mp ok
    cases ok
    exact ⟨rfl,rfl⟩

private theorem packet_origin {response e} (decoded : evidence response = .ok [e]) :
    MixedShielded.Evidence.action? e = none ∧ MixedShielded.Evidence.local? e = none := by
  unfold evidence at decoded
  obtain ⟨packets,_,decoded⟩ := EthLib.Base.bind_ok_iff.mp decoded
  cases ht : packets.mapM decodeEvidence with
  | error => simp [ht,Except.mapError] at decoded
  | ok rows =>
    simp only [ht,Except.mapError,Except.ok.injEq] at decoded
    subst rows
    obtain ⟨_,_,atRow⟩ := EthLib.Base.mapM_ok_mem ht e List.mem_cons_self
    exact decoder_native atRow

private def Advance (P : Slot → MixedShielded.Evidence → Prop) (slot : Slot) (old : NU8LocalSapling.State) :
    ForInStep NU8LocalSapling.State → Prop
  | .done next => ∃ err, next.1 = some (.error err)
  | .yield next => ∃ e, next.1 = none ∧ next.2.2.2.1 = old.2.2.2.1.push e ∧ P slot e

private theorem join {P} (slots : List Slot)
    (body : Slot → NU8LocalSapling.State → IO (ForInStep NU8LocalSapling.State))
    (step : ∀ slot ∈ slots, ∀ old s r t, body slot old s = .ok r t → Advance P slot old r)
    {old out : NU8LocalSapling.State} {s t : NU8LocalSapling.World}
    (start : old.1 = none) (ran : forIn slots old body s = .ok out t) :
    (∃ err, out.1 = some (.error err)) ∨ out.1 = none ∧
      ∃ es, out.2.2.2.1.toList = old.2.2.2.1.toList ++ es ∧ Aligned P slots es := by
  induction slots generalizing old s with
  | nil => rw [List.forIn_nil] at ran; cases ran; exact .inr ⟨start,[],(List.append_nil _).symm,.nil⟩
  | cons slot slots ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨r,u,entered,next⟩ := returned_bind ran
    have one := step slot (by simp) old s r u entered
    cases r with
    | done => cases next; exact .inl one
    | yield =>
      obtain ⟨e,clear,pushed,selected⟩ := one
      rcases ih (fun q mem => step q (List.mem_cons_of_mem _ mem)) clear next with
        refused | ⟨h,es,kept,rest⟩
      · exact .inl refused
      · exact .inr ⟨h,e :: es,
          by simpa only [pushed,Array.toList_push,List.append_assoc,List.singleton_append] using kept,
          .cons selected rest⟩

private theorem ordinary_schedule {session p limits localMode slots}
    (built : schedule session p limits localMode LocalActionCheck.covers = .ok slots) :
    slots.map (fun x => (x.job,x.position)) = (MixedShielded.jobs p).zipIdx ∧
      ∀ slot ∈ slots, localMode = true → slot.job.pool = .sapling → slot.packet = none := by
  unfold schedule at built
  refine schedule_map (read := fun x => (x.job,x.position)) ?_ built
  rintro ⟨j,i⟩ slot made
  dsimp only at made
  split at made
  · cases made
    exact ⟨rfl,fun _ _ => rfl⟩
  · rename_i native
    cases req : (NU8RedJubjub.request session p limits i j).mapError wireFailure with
    | error => simp [req,bind,Except.bind] at made
    | ok q =>
      simp only [req,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at made
      subst slot
      exact ⟨rfl,fun has pool => (native (by simp [has,pool])).elim⟩

set_option maxHeartbeats 1000000 in
/-- Read the actual slot loop, including the pooled branch and any selected
Sapling checker. This is provenance, independent of the signature meaning. -/
theorem collected_joint {session pool observe keys localTrace verify reporter compare limits native p trace s es rows t}
    (ran : runSelected session pool observe (Option.map (fun k => NU8LocalSapling.check k session p localTrace) keys)
      (some (LocalActionCheck.covers,check verify session p reporter)) compare limits native p trace s =
        .ok (.ok (es,rows)) t) :
    CheckedBy verify es ∧ SaplingRows keys session p MixedShielded.Evidence.local? es := by
  unfold runSelected at ran
  simp only [Option.map_some,Option.getD_some,Option.isSome_map] at ran
  cases made : schedule session p limits keys.isSome LocalActionCheck.covers with
  | error err => simp only [made] at ran; cases ran
  | ok slots =>
    obtain ⟨order,noPacket⟩ := ordinary_schedule made
    let P (slot : Slot) (e : MixedShielded.Evidence) :=
      (∀ a, e.action? = some a → a.residual.checker = verify) ∧
        SaplingResult keys session p slot.position slot.job e.local?
    suffices aligned : Aligned P slots es by
      refine ⟨aligned.all (fun _ _ h => h.1),?_⟩
      intro i j e atJob atRow
      have atZip : (MixedShielded.jobs p).zipIdx[i]? = some (j,i) := by
        simp [List.getElem?_zipIdx,atJob]
      obtain ⟨slot,same,seen⟩ := aligned.scheduleAt order atZip atRow
      have eq := Prod.mk.inj same
      simpa only [← eq.1,← eq.2] using seen.2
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
          ended.1 = none ∧ ∃ answers, ended.2.2.2.1.toList = (#[] : Array MixedShielded.Evidence).toList ++ answers ∧
            Aligned P slots answers by
        rcases reached with ⟨err,closed⟩ | ⟨clear,answers,kept,source⟩
        · simp only [closed] at rest; cases rest
        · simp only [clear] at rest
          split at rest <;> cases rest
          simpa only [kept,Array.toList_empty,List.nil_append] using source
      refine join slots _ ?_ rfl iterated
      intro slot mem old w step z got
      revert step z
      change Returns _ w (Advance P slot old)
      cases packetAt : slot.packet with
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
              obtain ⟨a,rfl,checked⟩ := NU8LocalSapling.checked received (by simpa using sapling)
              exact pureReturn ⟨_,rfl,rfl,⟨(by intro a hit; cases hit),fun _ => ⟨a,rfl,checked⟩⟩⟩
        · simp only [sapling]
          refine through ?_
          intro answer u received
          cases answer with
          | error e => exact pureReturn ⟨e,rfl⟩
          | ok e =>
            exact pureReturn ⟨e,rfl,rfl,⟨fun _ => NU8BatchWire.actionChecker received,
              fun pool => (sapling (by simp [pool])).elim⟩⟩
      | some q =>
        cases present : old.2.1
        case' none => refine through ?_; intro packet _ _
        case' some pending =>
          cases pending
          case' nil => exact pureReturn ⟨_,rfl⟩
          case' cons packet pending => refine pass ?_
        all_goals
          split
          · refine through ?_; intro _ _ _
            split
            · rename_i e decoded
              refine pass ?_
              refine through ?_; intro decision _ _
              cases decision with
              | error f => exact pureReturn ⟨f,rfl⟩
              | ok value =>
                obtain ⟨notAction,notLocal⟩ := packet_origin decoded
                refine pureReturn ⟨e,rfl,rfl,⟨by simp [notAction],?_⟩⟩
                intro sapling
                cases keys with
                | none => exact notLocal
                | some k =>
                  have impossible := packetAt.symm.trans (noPacket slot mem rfl sapling)
                  cases impossible
            · exact pureReturn ⟨_,rfl⟩
            · exact pureReturn ⟨_,rfl⟩
          · exact pureReturn ⟨_,rfl⟩

theorem collected {session pool observe keys localTrace verify reporter compare limits native p trace s es rows t}
    (ran : runSelected session pool observe (Option.map (fun k => NU8LocalSapling.check k session p localTrace) keys)
      (some (LocalActionCheck.covers,check verify session p reporter)) compare limits native p trace s =
        .ok (.ok (es,rows)) t) : CheckedBy verify es :=
  (collected_joint ran).1

open NU8BatchWire

private theorem batch_schedule {p : Parallel.Plan} {limits localMode slots}
    (ran : p.shielded.zipIdx.mapM (requestLocalAction p limits localMode) = .ok slots) :
    slots.map (fun x => (x.job,x.position)) = p.shielded.zipIdx ∧
      ∀ slot ∈ slots, localMode = true → slot.job.pool = .sapling → slot.packet = none := by
  refine schedule_map (read := fun x => (x.job,x.position)) ?_ ran
  rintro ⟨j,i⟩ slot made
  unfold requestLocalAction at made
  split at made
  · cases made
    exact ⟨rfl,fun _ _ => rfl⟩
  · obtain ⟨same,shape⟩ := request_shape made
    refine ⟨same,fun has pool => ?_⟩
    rw [(Prod.mk.inj same).1] at pool
    simp only [has,pool,beq_self_eq_true,Bool.and_true,↓reduceIte] at shape
    exact shape.1

private theorem batchNative {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {full residual r packet s t calls row}
    (v : Visit h live full residual r packet s t (.ok row) calls) : row.local? = none := by
  generalize he : (Except.ok row : Except Failure (Batch.Reply p)) = answer at v
  cases v
  case fullCheck =>
    rename_i e decision slot decoded reached
    cases hd : decision with
    | error f => simp [hd,Except.bind] at he
    | ok u =>
      have same := checkedReply_value (by simpa only [hd,Except.bind] using he.symm)
      cases same
      exact (decoder_native decoded).2
  case owner =>
    rename_i e proof binding call slot decoded cards associated reached accepted
    cases hc : call.result with
    | error f => simp [hc,Except.bind] at he
    | ok output =>
      cases output with
      | inl rs =>
        have same := checkedReply_value (by simpa only [hc,Except.bind,ownerReply] using he.symm)
        cases same
        rfl
      | inr positive =>
        have same := checkedReply_value (by simpa only [hc,Except.bind,ownerReply] using he.symm)
        cases same
        rfl
  all_goals cases he

private theorem batchLocal {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {keys localTrace check observe r row}
    (returned : Returned (visitLocalAction h live check observe
      (Option.map (fun k => NU8LocalSapling.check k p.owner.session p.mixed localTrace) keys) r) (.ok row)) :
    SaplingResult keys p.owner.session p.mixed r.position r.job row.local? := by
  intro pool
  obtain ⟨s,t,ran⟩ := returned
  simp only [visitLocalAction,LocalActionCheck.covers,pool] at ran
  cases keys with
  | none => cases ran
  | some k =>
    obtain ⟨e,rfl,_,_,ran⟩ := localVisit_evidence ran
    obtain ⟨a,rfl,checked⟩ := NU8LocalSapling.checked ran pool
    exact ⟨a,rfl,checked⟩

private theorem batchJoin {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual reqs used log acc s rows t}
    {localCall : Request p → IO (Except Failure (Batch.Reply p))} {P : Request p → Batch.Reply p → Prop}
    (localRow : ∀ r ∈ reqs, ∀ row, Returned (localCall r) (.ok row) → P r row)
    (nativeRow : ∀ r ∈ reqs, ∀ q packet row, r.packet = some q →
      Returned (visit h live full residual r packet) (.ok row) → P r row)
    (ran : incremental h live limits native trace full residual localCall reqs used log acc s = .ok (.ok rows) t) :
    ∃ es, rows = acc.toList ++ es ∧ Aligned P reqs es := by
  induction reqs generalizing used log acc s with
  | nil =>
    simp only [incremental] at ran
    cases ran
    exact ⟨[],(List.append_nil _).symm,.nil⟩
  | cons r rs ih =>
    simp only [incremental] at ran
    have next (row) (one : P r row) {u nextUsed nextLog}
        (tail : incremental h live limits native trace full residual localCall rs nextUsed nextLog
          (acc.push row) u = .ok (.ok rows) t) :
        ∃ es, rows = acc.toList ++ es ∧ Aligned P (r :: rs) es := by
      obtain ⟨es,eq,rest⟩ := ih
        (fun r mem => localRow r (List.mem_cons_of_mem _ mem))
        (fun r mem => nativeRow r (List.mem_cons_of_mem _ mem)) tail
      exact ⟨row :: es,by simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using eq,
        .cons one rest⟩
    cases slot : r.packet with
    | none =>
      simp only [slot] at ran
      obtain ⟨answer,w,head,tail⟩ := returned_bind ran
      cases answer with
      | error f => cases tail
      | ok row => exact next row (localRow r (by simp) row ⟨s,w,head⟩) tail
    | some q =>
      simp only [slot] at ran
      obtain ⟨received,w,_,tail⟩ := returned_bind ran
      cases received with
      | error f => cases tail
      | ok payload =>
        obtain ⟨reply,_,_⟩ := payload
        obtain ⟨answer,u,head,tail⟩ := returned_bind tail
        cases answer with
        | error f => cases tail
        | ok row => exact next row (nativeRow r (by simp) q reply row slot ⟨w,u,head⟩) tail

/-- Owned-batch replies preserve the selected Sapling gate at its physical
slot, independently of audit or conditional SpendAuth outcomes. -/
theorem batch_sapling {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token p}
    {limits native trace full residual keys localTrace check observe rows s t}
    (ran : runLocalAction h live limits native trace full residual
      (Option.map (fun k => NU8LocalSapling.check k p.owner.session p.mixed localTrace) keys)
      check observe s = .ok (.ok rows) t) :
    SaplingRows keys p.owner.session p.mixed Batch.Reply.local? rows := by
  unfold runLocalAction at ran
  simp only [NU8ParallelWire.admitFrom_eq] at ran
  simp only [Option.isSome_map] at ran
  cases built : p.shielded.zipIdx.mapM (requestLocalAction p limits keys.isSome) with
  | error f => simp only [built] at ran; cases ran
  | ok requests =>
    simp only [built] at ran
    have order := batch_schedule built
    by_cases fits : NU8ParallelWire.admit limits.requestBytes 0 (requests.filterMap (·.packet)) = true
    · simp only [fits,↓reduceIte] at ran
      let P (r : Request p) (row : Batch.Reply p) :=
        SaplingResult keys p.owner.session p.mixed r.position r.job row.local?
      have linked : ∃ es, rows = [] ++ es ∧ Aligned P requests es := by
        refine batchJoin (fun _ _ _ hit => batchLocal hit) ?_ ran
        rintro r mem q packet row sent ⟨u,v,reached⟩ pool
        cases keys with
        | none =>
          obtain ⟨_,visited⟩ := visit_returned reached
          exact batchNative visited
        | some k =>
          have absent := order.2 r mem rfl pool
          rw [absent] at sent
          cases sent
      obtain ⟨answers,eq,aligned⟩ := linked
      simp only [List.nil_append] at eq
      subst answers
      intro i j e jobAt rowAt
      have atZip : p.shielded.zipIdx[i]? = some (j,i) := by
        simp [List.getElem?_zipIdx,show p.shielded[i]? = some j from jobAt]
      obtain ⟨r,same,seen⟩ := aligned.scheduleAt order.1 atZip rowAt
      have eq := Prod.mk.inj same
      simpa only [← eq.1,← eq.2] using seen
    · simp only [fits] at ran
      cases ran

end Zcash.Runtime.NU8LocalAction

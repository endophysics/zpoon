module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ReadyProofs
public import Zcash.Experimental.NU8.Acceptance.BatchProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Batch

open ShieldedState

abbrev AuditWorld := ST.Internal.Void IO.RealWorld

/-- The paired executions need not have identical effect state. In
particular counters and traces used by only one collector can differ. This
local premise compares only completed calls from paired worlds. -/
def PairedIO (past : AuditWorld → AuditWorld → Prop) (same : α → β → Prop)
    (strict : IO α) (ordinary : IO β) : Prop :=
  ∀ {s o a b t u}, past s o → strict s = .ok a t → ordinary o = .ok b u → same a b ∧ past t u

/-- The calls shared by strict and default have matching results; their
collectors need only agree on reached observations in the sense of
`AuditCollection`, not on when they stop or what answers they return. -/
structure AuditIO (b : BatchBackend IO) (ordinary : Backend IO) (q : Scope)
    (past : AuditWorld → AuditWorld → Prop) : Prop where
  preparation : Economics.staged b.ordinary.send q = Economics.staged ordinary.send q
  build : b.ordinary.build = ordinary.build
  milestone : ∀ step, PairedIO past Eq (b.ordinary.milestone step) (ordinary.milestone step)
  header : ∀ r, PairedIO past Eq (b.ordinary.header r) (ordinary.header r)
  collect : ∀ c (w : Work), Economics.staged b.ordinary.send q = .ok c →
    (∃ head, beginWithHeader q c head = .ok w) →
    let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
    PairedIO past (AuditCollection b.ordinary.build p) (b.collect p) (ordinary.collect c w.plan)
  trees : ∀ c (w : Work),
    let run (b : Backend IO) := Trees.run b.sapling b.action
      (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs
    PairedIO past Eq (run b.ordinary) (run ordinary)
  compare : ∀ mmr, PairedIO past Eq (b.ordinary.compare mmr) (ordinary.compare mmr)

private theorem return_value {a b : α} {s t : AuditWorld}
    (h : (pure a : IO α) s = .ok b t) : a = b :=
  (EST.Out.ok.inj h).1

private theorem pairedPure {past : AuditWorld → AuditWorld → Prop} {same : α → β → Prop} {a b}
    (h : same a b) : PairedIO past same (pure a) (pure b) := by
  intro s o x y t u start first second
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj first
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj second
  exact ⟨h,start⟩

private theorem pairedMap {past : AuditWorld → AuditWorld → Prop} {x y : IO α}
    (head : PairedIO past Eq x y) (f : α → β) :
    PairedIO past Eq (x >>= fun a => pure (f a)) (y >>= fun a => pure (f a)) := by
  intro s o a b t u start strict ordinary
  obtain ⟨v,s',strict,done⟩ := returned_bind strict
  obtain ⟨w,o',ordinary,finish⟩ := returned_bind ordinary
  obtain ⟨rfl,states⟩ := head start strict ordinary
  exact pairedPure rfl states done finish

private theorem auditHeader {b ordinary q past} (matched : AuditIO b ordinary q past) (block : Block.Result) :
    PairedIO past Eq (Header.checkM b.ordinary.header q block) (Header.checkM ordinary.header q block) := by
  unfold Header.checkM
  split
  · exact pairedPure rfl
  · exact pairedMap (matched.header _) _

private def SameResult (past : AuditWorld → AuditWorld → Prop) (f : α → γ) (g : β → γ)
    (strict : IO α) (ordinary : IO β) : Prop :=
  ∀ {s o a b t u}, past s o → strict s = .ok a t → ordinary o = .ok b u → f a = g b

private theorem ioBindAssoc (x : IO α) (next : α → IO β) (tail : β → IO γ) :
    (x >>= next) >>= tail = x >>= fun a => next a >>= tail := by
  funext s
  change EST.bind (EST.bind x next) tail s = EST.bind x (fun a => EST.bind (next a) tail) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem ioPureBind (a : α) (next : α → IO β) :
    (pure a >>= next) = next a := rfl

private theorem pairedBind {past : AuditWorld → AuditWorld → Prop} {same : α → β → Prop}
    {x : IO α} {y : IO β} {next : α → IO γ} {serial : β → IO δ} {f : γ → ε} {g : δ → ε}
    (head : PairedIO past same x y)
    (tail : ∀ a b, same a b → SameResult past f g (next a) (serial b)) :
    SameResult past f g (x >>= next) (y >>= serial) := by
  intro s o a b t u start strict ordinary
  obtain ⟨first,s',strict,done⟩ := returned_bind strict
  obtain ⟨second,o',ordinary,finish⟩ := returned_bind ordinary
  obtain ⟨matchHead,states⟩ := head start strict ordinary
  exact tail first second matchHead states done finish

private theorem sameBind {past : AuditWorld → AuditWorld → Prop} {x y : IO α}
    {next : α → IO β} {serial : α → IO γ} {f : β → δ} {g : γ → δ}
    (head : PairedIO past Eq x y) (tail : ∀ a, SameResult past f g (next a) (serial a)) :
    SameResult past f g (x >>= next) (y >>= serial) :=
  pairedBind head (fun a _ eq => eq ▸ tail a)

private theorem samePure {past : AuditWorld → AuditWorld → Prop} {f : α → γ} {g : β → γ} {a b}
    (h : f a = g b) : SameResult past f g (pure a) (pure b) := by
  intro s o x y t u _ left right
  rw [← return_value left, ← return_value right]
  exact h

/-- For two actual `IO` returns from paired starting worlds, strict audit
and normal individual validation have the same verdict, including early
strict negative receipt rejections and the full state on success. A thrown
or interrupted run is not an `ok` world transition. Quota, screening and
transport failures do not match an ordinary successful collection. -/
theorem validateIO_audit_serial {b serialBackend q past s o t u strict ordinary}
    (matched : AuditIO b serialBackend q past)
    (start : past s o) (audited : validateBatchM b q s = .ok strict t)
    (serial : validateM serialBackend q o = .ok ordinary u) :
    strict.map Ready.after = ordinary.map Ready.after := by
  suffices agrees : SameResult past (Except.map Ready.after) (Except.map Ready.after)
      (validateBatchM b q) (validateM serialBackend q) from agrees start audited serial
  unfold validateBatchM validateM validateWithM
  split
  · rename_i admitted
    apply sameBind (matched.milestone "admitted")
    intro _
    rw [← matched.preparation]
    cases prep : Economics.staged b.ordinary.send q with
    | error e => exact samePure rfl
    | ok c =>
      apply sameBind (matched.milestone "prepared")
      intro _
      apply sameBind (auditHeader matched c.prepared.block)
      intro header
      cases planned : beginWithHeader q c header with
      | error e => exact samePure rfl
      | ok w =>
        apply sameBind (matched.milestone "planned")
        intro _
        unfold readBatch readOrdinary
        simp only [ioBindAssoc]
        apply pairedBind (matched.collect c w prep ⟨header,planned⟩)
        intro collected original related
        rw [← matched.build]
        have auth := related.authorize_eq
        cases related with
        | commonRefusal =>
          simp only [ioPureBind]
          apply samePure
          rfl
        | negative =>
          simp only [Except.bind] at auth
          simp only [ioBindAssoc,ioPureBind,← auth,Except.map]
          intro _ _ _ _ _ _ _ left right
          obtain ⟨⟨⟩,_,_,finished⟩ := returned_bind right
          exact congrArg (Except.map Ready.after) ((return_value left).symm.trans (return_value finished))
        | @complete es rows scripts old recovery checked =>
          simp only [Except.bind] at auth
          simp only [ioBindAssoc,ioPureBind]
          apply sameBind (matched.milestone "collected")
          intro _
          rw [auth]
          cases authorize b.ordinary.build c w ⟨scripts,old,es,recovery⟩ with
          | error f =>
            simp only [Except.map]
            exact samePure rfl
          | ok a =>
            simp only [Except.map]
            apply sameBind (matched.milestone "authorized")
            intro _
            apply sameBind (matched.trees c w)
            intro built
            cases built with
            | error => exact samePure rfl
            | ok trees =>
              apply sameBind (matched.milestone "built")
              intro _
              cases historyFor q c w trees with
              | error => exact samePure rfl
              | ok mmr =>
                apply sameBind (matched.milestone "constructed")
                intro _
                apply sameBind (matched.compare mmr)
                intro compared
                cases comparison mmr compared with
                | error => exact samePure rfl
                | ok _ => exact samePure (issue_state _ _)
  · exact samePure rfl

end Zcash.Experimental.NU8.Acceptance.Batch

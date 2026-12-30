module

import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Input
public import Zcash.Validation.Historical.Ironwood.LocalAuthorization

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Validation.Historical.ActionAuthorization
  (TxView ActionView ActionUse SourceRows BundleSource buildRows buildResolvedPlan)
open Zcash.Validation.Historical.Ironwood (resolvedInput)
open Zcash.Validation.Historical.Ironwood.LocalAuthorization (ResolvedError checkResolved)
open Zcash.Validation.Historical.RedPallas
  (verifySpends verifySpends_ok verifyBinding verifyBinding_ok verifyResolvedPlan_ok)

abbrev Checker := Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict
abbrev Owner := LocalSaplingCheck.Owner
abbrev owner := LocalSaplingCheck.owner

inductive Error where
  | association | fields | variant | invalidProof | unsupported | spend (i : Nat) | binding
  deriving DecidableEq, Repr

deriving instance DecidableEq for TxView

/-- The selected signing context cannot be exchanged between formats. A V7
    job carries its per-site messages, while the old row carries the common
    digest of the original transaction and its resolved previous outputs. -/
inductive Site where
  | old (ordinal : Nat) (view : TxView) (previous : List Zcash.Validation.Historical.Output)
      (message : Digest) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool)
  | v7 (job : Authorization.Shielded.Job)
  deriving DecidableEq

/-- The mixed worker is past activation, so the selected revision for every
    Action pool is post-NU6.3, even when the transaction is V5/V6. Historical
    blocks before the revision are handled by the separate historical worker. -/
def covers (j : MixedShielded.Job) : Bool := j.pool != .sapling

def select : MixedShielded.Job → Except Error (Option Site)
  | .old r .orchard => .ok (some (.old r.ordinal r.view r.previousOutputs r.message .orchard))
  | .old r .ironwood => .ok (some (.old r.ordinal r.view r.previousOutputs r.message .ironwood))
  | .old _ .sapling => .ok none
  | .modern j => match j.bundle with
    | .sapling _ => .ok none
    | .protocol _ => .ok (some (.v7 j))

theorem covers_iff (j : MixedShielded.Job) : covers j = true ↔ ∃ s, select j = .ok (some s) := by
  cases j with
  | old r pool => cases pool <;> simp [covers, MixedShielded.Job.pool, select]
  | modern j =>
    cases h : j.bundle with
    | sapling => simp [covers, MixedShielded.Job.pool, select, h]
    | protocol b => cases hb : b.pool <;> simp [covers, MixedShielded.Job.pool, select, h, hb]

structure ActionSite where
  effect : ActionView
  signature : Span
  raw : ByteArray
  message : Digest

/-- Exact source spans and original authorization bytes, prior to any
    proof or signature operation. -/
structure Wire where
  raw : ByteArray
  anchor : Hash32
  balance : Int
  flags : UInt8
  cross : Bool
  actions : List ActionSite
  proof : Span
  binding : Span
  bindingRaw : ByteArray
  bindingMessage : Digest

def variant0 (s : SignedSite) : Bool :=
  s.site.record.info.extract s.site.owner.authCursor.bytes == ByteArray.mk #[0]

def modernWire (p : ActionPlan) (flags : UInt8) (anchor : Hash32) : Wire :=
  ⟨p.source.owner.authCursor.bytes, anchor, p.source.owner.balance, flags,
    Ironwood.restriction p.pool flags,
    p.actions.map (fun a => ⟨a.effect, a.auth.site.record.signature,
      a.auth.site.owner.authCursor.bytes, a.auth.message⟩),
    p.source.body.auth.proof, p.binding.site.record.signature,
    p.binding.site.owner.authCursor.bytes, p.binding.message⟩

def oldWire (view : TxView) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool)
    (message : Digest) (component : Zcash.Pools.Orchard.WireV5.View)
    (tail : Zcash.Pools.Orchard.WireV5.Tail.View) : Wire :=
  ⟨view.bytes, tail.anchor, tail.balance, tail.flags,
    (pool.crossAddress .postNu63 tail.flags).getD false,
    (component.actions.zipWith (fun a s => ActionSite.mk a s view.bytes message) tail.actionSigs),
    tail.proof, tail.bindingSig, view.bytes, message⟩

structure OldRegion (view : TxView) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) where
  component : Zcash.Pools.Orchard.WireV5.View
  tail : Zcash.Pools.Orchard.WireV5.Tail.View
  atRegion : view.region pool = some component
  atTail : component.tail = some tail
  lengthAt : component.actions.length = tail.actionSigs.length
  flagsAt : tail.flags.toNat < pool.rawFlagsBound

@[no_expose]
def oldRegion (view : TxView) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) :
    Except Error (OldRegion view pool) :=
  match atRegion : view.region pool with
  | none => .error .association
  | some component =>
    match atTail : component.tail with
    | none => .error .association
    | some tail =>
      if lengthAt : component.actions.length = tail.actionSigs.length then
        if flagsAt : tail.flags.toNat < pool.rawFlagsBound then
          .ok ⟨component, tail, atRegion, atTail, lengthAt, flagsAt⟩
        else .error .fields
      else .error .association

def Site.wire : Site → Except Error Wire
  | .old _ view _ msg pool =>
    (oldRegion view pool).map fun r => oldWire view pool msg r.component r.tail
  | .v7 j => do
    let .protocol p := j.bundle | throw .association
    if !(p.source.owner.key.typeId == p.pool.typeId && p.source.owner.key.variant == 0 &&
        p.actions.all (fun a => variant0 a.auth) && variant0 p.binding) then throw .variant
    let some flags := p.source.body.effects.flags | throw .fields
    if ¬ Protocol.FlagsShape p.pool flags then throw .fields
    let some anchor := Hash32.ofWireBytes
      (p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes) | throw .fields
    return modernWire p flags anchor

def ActionSite.spendCall (a : ActionSite) (i : Nat) : Call :=
  ⟨.actionSignature i, .signature a.effect.rk a.message (a.signature.extract a.raw)⟩

def Wire.spendCalls (w : Wire) : List Call :=
  w.actions.zipIdx.map fun (a, i) => a.spendCall i

def Wire.bindingCall (w : Wire) (key : Hash32) : Call :=
  ⟨.binding, .signature key w.bindingMessage (w.binding.extract w.bindingRaw)⟩

/-- Both source adapters share the existing checked Pallas row constructor.
    No externally supplied second matrix or binding key enters the computation. -/
structure Prepared (site : Site) where
  wire : Wire
  original : site.wire = .ok wire
  anchor : BaseField
  anchorAt : decodeBase wire.anchor = some anchor
  uses : List ActionUse
  rows : SourceRows anchor wire.flags (some wire.cross)
    (wire.actions.map (·.effect)) (wire.actions.map (·.signature)) uses
  input : Zcash.Primitives.Ironwood.Input
  inputAt : input = ⟨.postNu63, uses.map (·.inputs), wire.proof.extract wire.raw⟩
  bindingPoint : Point
  bindingAt : bindingPoint = Zcash.Primitives.Pallas.group.bindingKey (uses.map (·.inputs.cv)) wire.balance

@[no_expose] private def prepareModern (job : Authorization.Shielded.Job) :
    Except Error (Prepared (.v7 job)) := do
  let site : Site := .v7 job
  match hw : site.wire with
  | .error e => throw e
  | .ok w =>
    match ha : decodeBase w.anchor with
    | none => throw .fields
    | some anchor =>
      let rows ← (buildRows
        Zcash.Validation.Historical.Pallas.decoder anchor w.flags (some w.cross)
        (w.actions.map (·.effect)) (w.actions.map (·.signature))).mapError fun _ => .fields
      let point := Zcash.Primitives.Pallas.group.bindingKey (rows.val.map (·.inputs.cv)) w.balance
      return ⟨w, hw, anchor, ha, rows.val, rows.property,
        ⟨.postNu63, rows.val.map (·.inputs), w.proof.extract w.raw⟩, rfl, point, rfl⟩

private theorem zipColumns {es : List ActionView} {ss : List Span} {raw msg}
    (len : es.length = ss.length) :
    (es.zipWith (fun a s => ActionSite.mk a s raw msg) ss).map (·.effect) = es ∧
    (es.zipWith (fun a s => ActionSite.mk a s raw msg) ss).map (·.signature) = ss := by
  induction es generalizing ss with
  | nil => cases ss <;> simp_all
  | cons e es ih =>
    cases ss with
    | nil => simp at len
    | cons s ss =>
      obtain ⟨effects, signatures⟩ := ih (by simpa using len)
      simp [List.zipWith, effects, signatures]

private structure PreparedOld (site : Site) where
  prepared : Prepared site
  source : BundleSource
  plan : Zcash.Validation.Historical.ActionAuthorization.Plan
  inputAt : prepared.input = resolvedInput source plan
  wireAt : prepared.wire = oldWire source.transaction source.pool plan.message source.component source.tail
  bindingAt : prepared.bindingPoint = plan.bindingKey
  rows : SourceRows plan.anchor source.tail.flags (source.pool.crossAddress source.revision source.tail.flags)
    source.component.actions source.tail.actionSigs plan.actions

@[no_expose]
private def prepareOld (i : Nat) (view : TxView) (previous : List Zcash.Validation.Historical.Output)
    (message : Digest) (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) :
    Except Error (PreparedOld (.old i view previous message pool)) := do
  match hr : oldRegion view pool with
  | .error e => throw e
  | .ok r =>
    let source : BundleSource := ⟨pool, .postNu63, view, r.component, r.tail⟩
    let built ← (buildResolvedPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
      source (fun () => .ok message)).mapError fun _ => .fields
    let wire := oldWire view pool message r.component r.tail
    have messageAt : message = built.val.message := Except.ok.inj built.property.2
    have restriction : some wire.cross = pool.crossAddress .postNu63 r.tail.flags := by
      cases pool <;> rfl
    have cols := zipColumns (raw := view.bytes) (msg := message) r.lengthAt
    have rows : SourceRows built.val.anchor wire.flags (some wire.cross)
        (wire.actions.map (·.effect)) (wire.actions.map (·.signature)) built.val.actions := by
      change SourceRows built.val.anchor r.tail.flags (some wire.cross)
        ((r.component.actions.zipWith (fun a s => ActionSite.mk a s view.bytes message)
          r.tail.actionSigs).map ActionSite.effect)
        ((r.component.actions.zipWith (fun a s => ActionSite.mk a s view.bytes message)
          r.tail.actionSigs).map ActionSite.signature) built.val.actions
      rw [restriction, cols.1, cols.2]
      exact built.property.1.rows
    have atWire : (Site.old i view previous message pool).wire = .ok wire := by
      simp [Site.wire, hr, Except.map, wire]
    return ⟨⟨wire, atWire, built.val.anchor, built.property.1.anchor, built.val.actions, rows,
      resolvedInput source built.val, rfl, built.val.bindingKey, built.property.1.bindingKey⟩,
      source, built.val, rfl, by simp only [wire, source, ← messageAt], rfl, built.property.1.rows⟩

@[no_expose] def prepare (site : Site) : Except Error (Prepared site) :=
  match site with
  | .old i tx prev msg pool => (prepareOld i tx prev msg pool).map (·.prepared)
  | .v7 job => prepareModern job

def ValidSpend : Call → Prop
  | ⟨.actionSignature _, .signature key message bytes⟩ =>
    Zcash.Primitives.RedPallas.verify .spendAuth key.toWireBytes message.val bytes = true
  | _ => False

def ValidBinding : Call → Prop
  | ⟨.binding, .signature key message bytes⟩ =>
    Zcash.Primitives.RedPallas.verify .binding key.toWireBytes message.val bytes = true
  | _ => False

instance (c : Call) : Decidable (ValidSpend c) := by
  cases c with
  | mk role args => cases role <;> cases args <;> unfold ValidSpend <;> infer_instance

instance (c : Call) : Decidable (ValidBinding c) := by
  cases c with
  | mk role args => cases role <;> cases args <;> unfold ValidBinding <;> infer_instance

def ValidCall (check : Checker) (c : Call) : Prop :=
  match c with
  | ⟨.aggregateProof, .proof rows bytes⟩ =>
      ∃ inputs, Ironwood.encodedRows inputs = rows ∧ check ⟨.postNu63, inputs, bytes⟩ = .accepted
  | ⟨.actionSignature _, _⟩ => ValidSpend c
  | ⟨.binding, _⟩ => ValidBinding c
  | _ => False

/-- This type says nothing about SpendAuth. The conditional-positive route
    consumes it without ever running the individual checker. -/
structure Residual where
  owner : Owner
  site : Site
  prepared : Prepared site
  checker : Checker
  proof : checker prepared.input = .accepted
  binding : ValidBinding (prepared.wire.bindingCall prepared.bindingPoint.representation)

abbrev Residual.input (a : Residual) := a.prepared.input
def Residual.bindingKey (a : Residual) := a.prepared.bindingPoint.representation
def Residual.proofCall (a : Residual) : Call :=
  ⟨.aggregateProof, .proof (Ironwood.encodedRows a.input.actions) a.input.proof⟩
def Residual.bindingCall (a : Residual) := a.prepared.wire.bindingCall a.bindingKey
def Residual.spendCalls (a : Residual) := a.prepared.wire.spendCalls
def Residual.calls (a : Residual) := a.proofCall :: (a.spendCalls ++ [a.bindingCall])

theorem Residual.validProof (a : Residual) : ValidCall a.checker a.proofCall := by
  refine ⟨a.input.actions, rfl, ?_⟩
  have eq : (⟨.postNu63, a.input.actions, a.input.proof⟩ : Zcash.Primitives.Ironwood.Input) =
      a.input := by
    change (⟨.postNu63, a.prepared.input.actions, a.prepared.input.proof⟩ :
      Zcash.Primitives.Ironwood.Input) = a.prepared.input
    rw [a.prepared.inputAt]
  exact eq.symm ▸ a.proof

theorem Residual.validBinding (a : Residual) : ValidBinding a.bindingCall := a.binding

def Residual.associated (a : Residual) (j : MixedShielded.Job) : Bool :=
  match select j with
  | .ok (some site) => decide (a.site = site)
  | _ => false

theorem Residual.selected {a : Residual} {j : MixedShielded.Job}
    (h : a.associated j = true) : select j = .ok (some a.site) := by
  cases h' : select j with
  | error e => simp [Residual.associated,h'] at h
  | ok o => cases o with
    | none => simp [Residual.associated,h'] at h
    | some s => simpa [Residual.associated,h',eq_comm] using h

structure Evidence where
  residual : Residual
  spends : ∀ c ∈ residual.spendCalls, ValidSpend c

abbrev Evidence.owner (a : Evidence) := a.residual.owner
abbrev Evidence.bindingKey (a : Evidence) := a.residual.bindingKey
abbrev Evidence.calls (a : Evidence) := a.residual.calls
abbrev Evidence.associated (a : Evidence) := a.residual.associated

private theorem spendCall_role {w : Wire} {c : Call} (h : c ∈ w.spendCalls) :
    ∃ i key m s, c = ⟨.actionSignature i, .signature key m s⟩ := by
  obtain ⟨⟨a, i⟩, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i, _, _, _, rfl⟩

theorem Evidence.validCall (a : Evidence) {c : Call} (h : c ∈ a.calls) :
    ValidCall a.residual.checker c := by
  simp only [Evidence.calls, Residual.calls, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | hs | rfl
  · exact a.residual.validProof
  · have valid := a.spends c hs
    obtain ⟨_, _, _, _, rfl⟩ := spendCall_role hs
    exact valid
  · exact a.residual.validBinding

private def signatureError : Zcash.Validation.Historical.RedPallas.Failure → Error
  | .spend i => .spend i
  | .binding => .binding

private def resolvedError : ResolvedError → Error
  | .invalid => .invalidProof
  | .unsupported => .unsupported
  | .signature failure => signatureError failure

private theorem oldSpend {anchor flags cross es ss us raw msg}
    (rows : SourceRows anchor flags cross es ss us)
    (signed : ∀ a ∈ us, Zcash.Primitives.RedPallas.verify .spendAuth
      a.inputs.rk.representation.toWireBytes msg.val (a.signature.extract raw) = true)
    {i : Nat} {s : ActionSite}
    (atSite : (es.zipWith (fun a sig => ActionSite.mk a sig raw msg) ss)[i]? = some s) :
    ValidSpend (s.spendCall i) := by
  induction es generalizing ss us i with
  | nil => simp at atSite
  | cons e es ih =>
    cases ss with
    | nil => simp at atSite
    | cons sig ss =>
      cases us with
      | nil => simp [SourceRows] at rows
      | cons u us =>
        obtain ⟨row, rest⟩ := rows
        cases i with
        | zero =>
          simp only [List.zipWith, List.getElem?_cons_zero, Option.some.injEq] at atSite
          subst s
          change Zcash.Primitives.RedPallas.verify .spendAuth e.rk.toWireBytes msg.val
            (sig.extract raw) = true
          rw [← row.rk, ← row.signatureAt]
          exact signed u (by simp)
        | succ i =>
          have accepted := ih rest (fun a ha => signed a (List.mem_cons_of_mem u ha)) (by simpa using atSite)
          cases s
          exact accepted

private structure CheckedSite (full : Bool) (check : Checker) (owner : Owner) (site : Site) where
  residual : Residual
  ownerAt : residual.owner = owner
  siteAt : residual.site = site
  checkerAt : residual.checker = check
  spends : full = true → ∀ c ∈ residual.spendCalls, ValidSpend c

@[no_expose] private def checkOld (full : Bool) (check : Checker) (owner : Owner) (i : Nat)
    (view : TxView) (previous : List Zcash.Validation.Historical.Output) (msg : Digest)
    (pool : Zcash.Validation.Historical.ActionAuthorization.Pool) :
    Except Error (CheckedSite full check owner (.old i view previous msg pool)) := do
  let p ← prepareOld i view previous msg pool
  let valid ← (checkResolved check (if full then .full else .bindingOnly)
    p.source p.plan p.prepared.input p.inputAt).mapError resolvedError
  have bound : ValidBinding (p.prepared.wire.bindingCall p.prepared.bindingPoint.representation) := by
    rw [p.wireAt, p.bindingAt]
    exact valid.down.bound (by cases full <;> decide)
  return ⟨⟨owner, _, p.prepared, check, p.inputAt.symm ▸ valid.down.ran, bound⟩, rfl, rfl, rfl, by
    intro enabled c hc
    change c ∈ p.prepared.wire.spendCalls at hc
    rw [p.wireAt] at hc
    obtain ⟨⟨a, n⟩, ha, rfl⟩ := List.mem_map.mp hc
    exact oldSpend p.rows (verifyResolvedPlan_ok (valid.down.signed (by simp [enabled]))).1
      (List.mk_mem_zipIdx_iff_getElem?.mp ha)⟩

/-- V7 retains its per-site messages and proof/Binding-first residual.
The shared signature traversal is reached only for individual checking. -/
@[no_expose] private def checkModern (full : Bool) (check : Checker) (owner : Owner)
    (job : Authorization.Shielded.Job) :
    Except Error (CheckedSite full check owner (.v7 job)) := do
  let p ← prepareModern job
  match proof : check p.input with
  | .invalid => throw .invalidProof
  | .unsupported => throw .unsupported
  | .accepted =>
    let w := p.wire
    match bound : verifyBinding p.bindingPoint.representation w.bindingMessage.val
        (w.binding.extract w.bindingRaw) with
    | .error failure => throw (signatureError failure)
    | .ok () =>
      let residual : Residual := ⟨owner, .v7 job, p, check, proof, verifyBinding_ok bound⟩
      if enabled : full = true then
        match signed : verifySpends (fun a : ActionSite => a.message.val) (fun i _ => i) (·.effect.rk)
            (fun a => a.signature.extract a.raw) 0 w.actions with
        | .error failure => throw (signatureError failure)
        | .ok () => return ⟨residual, rfl, rfl, rfl, fun _ c hc => by
            obtain ⟨⟨a, n⟩, ha, rfl⟩ := List.mem_map.mp hc
            exact verifySpends_ok signed a (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp ha))⟩
      else return ⟨residual, rfl, rfl, rfl, fun h => False.elim (enabled h)⟩

@[no_expose] private def checkSite (full : Bool) (check : Checker) (owner : Owner) (site : Site) :
    Except Error (CheckedSite full check owner site) :=
  match site with
  | .old i view previous msg pool => checkOld full check owner i view previous msg pool
  | .v7 job => checkModern full check owner job

@[no_expose] def runResidual (check : Checker) (owner : Owner) (j : MixedShielded.Job) :
    Except Error (Option Residual) := do
  let some site ← select j | return none
  return some (← checkSite false check owner site).residual

@[no_expose] def run (check : Checker) (owner : Owner) (j : MixedShielded.Job) :
    Except Error (Option Evidence) := do
  let some site ← select j | return none
  let checked ← checkSite true check owner site
  return some ⟨checked.residual, checked.spends rfl⟩

theorem associated_iff (a : Residual) (j : MixedShielded.Job) :
    a.associated j = true ↔ select j = .ok (some a.site) :=
  ⟨Residual.selected, fun h => by simp [Residual.associated,h]⟩

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : β} :
    (x >>= f) = .ok a ↔ ∃ z, x = .ok z ∧ f z = .ok a := by
  cases x <;> simp [bind, Except.bind]

/-- Checker identity is fixed by the actual return, not supplied by an
    acceptance-side interpretation of a serialized verdict. -/
theorem runResidual_source {check k j} {a : Residual} (ok : runResidual check k j = .ok (some a)) :
    a.owner = k ∧ a.checker = check ∧ select j = .ok (some a.site) := by
  unfold runResidual at ok
  obtain ⟨o, selected, ok⟩ := bind_ok.mp ok
  cases o with
  | none => simp [pure, Except.pure] at ok
  | some site =>
    obtain ⟨r, _, same⟩ := bind_ok.mp ok
    simp [pure, Except.pure] at same
    subst a
    exact ⟨r.ownerAt, r.checkerAt, r.siteAt.symm ▸ selected⟩

theorem run_source {check k j} {a : Evidence} (ok : run check k j = .ok (some a)) :
    a.owner = k ∧ a.residual.checker = check ∧ a.associated j = true := by
  unfold run at ok
  obtain ⟨o, selected, ok⟩ := bind_ok.mp ok
  cases o with
  | none => simp [pure, Except.pure] at ok
  | some site =>
    obtain ⟨r, _, same⟩ := bind_ok.mp ok
    simp [pure, Except.pure] at same
    subst a
    exact ⟨r.ownerAt, r.checkerAt, (associated_iff _ _).mpr (r.siteAt.symm ▸ selected)⟩

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck

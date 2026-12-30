module

import all Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
public import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Input
public import Zcash.Validation.Historical.Ironwood.LocalAuthorization
public import Zcash.Primitives.RedPallas.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Validation.Historical.ActionAuthorization (TxView ActionView ActionUse SourceRows)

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

def Site.wire : Site → Except Error Wire
  | .old _ view _ msg pool => do
    let some component := view.region pool | throw .association
    let some tail := component.tail | throw .association
    if component.actions.length ≠ tail.actionSigs.length then throw .association
    if tail.flags.toNat ≥ pool.rawFlagsBound then throw .fields
    return oldWire view pool msg component tail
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

@[no_expose] def prepare (site : Site) : Except Error (Prepared site) := do
  match hw : site.wire with
  | .error e => throw e
  | .ok w =>
    match ha : decodeBase w.anchor with
    | none => throw .fields
    | some anchor =>
      let rows ← (Zcash.Validation.Historical.ActionAuthorization.buildRows
        Zcash.Validation.Historical.Pallas.decoder anchor w.flags (some w.cross)
        (w.actions.map (·.effect)) (w.actions.map (·.signature))).mapError fun _ => .fields
      let point := Zcash.Primitives.Pallas.group.bindingKey (rows.val.map (·.inputs.cv)) w.balance
      return ⟨w, hw, anchor, ha, rows.val, rows.property,
        ⟨.postNu63, rows.val.map (·.inputs), w.proof.extract w.raw⟩, rfl, point, rfl⟩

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

private def checkPrepared (check : Checker) (owner : Owner) (site : Site)
    (p : Prepared site) : Except Error Residual :=
  match h : check p.input with
  | .invalid => .error .invalidProof
  | .unsupported => .error .unsupported
  | .accepted =>
    if signed : ValidBinding (p.wire.bindingCall p.bindingPoint.representation) then
      .ok ⟨owner, site, p, check, h, signed⟩
    else .error .binding

@[no_expose] def runResidual (check : Checker) (owner : Owner) (j : MixedShielded.Job) :
    Except Error (Option Residual) := do
  let some site ← select j | return none
  let p ← prepare site
  return some (← checkPrepared check owner site p)

/-- Evaluate each reached signature directly from its site. The call list
    occurs only in the erased proof; evaluation does not allocate it. -/
@[no_expose] private def checkSpends : (i : Nat) → (sites : List ActionSite) →
    Except Error (PLift (∀ c ∈ (sites.zipIdx i).map (fun (a, j) => a.spendCall j), ValidSpend c))
  | _, [] => .ok ⟨by simp⟩
  | i, a :: as => do
    if h : ValidSpend (a.spendCall i) then
      let tail ← checkSpends (i+1) as
      pure ⟨by
        intro c member
        simp only [List.zipIdx_cons,List.map_cons,List.mem_cons] at member
        exact member.elim (fun eq => eq.symm ▸ h) (tail.down c)⟩
    else throw (.spend i)

@[no_expose] def run (check : Checker) (owner : Owner) (j : MixedShielded.Job) :
    Except Error (Option Evidence) := do
  let some a ← runResidual check owner j | return none
  let signed ← checkSpends 0 a.prepared.wire.actions
  return some ⟨a, signed.down⟩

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
    obtain ⟨p, _, ok⟩ := bind_ok.mp ok
    obtain ⟨r, checked, same⟩ := bind_ok.mp ok
    simp [pure, Except.pure] at same
    subst a
    unfold checkPrepared at checked
    split at checked
    · contradiction
    · contradiction
    · split at checked
      · cases checked
        exact ⟨rfl, rfl, selected⟩
      · contradiction

theorem run_source {check k j} {a : Evidence} (ok : run check k j = .ok (some a)) :
    a.owner = k ∧ a.residual.checker = check ∧ a.associated j = true := by
  unfold run at ok
  obtain ⟨o, selected, ok⟩ := bind_ok.mp ok
  cases o with
  | none => simp [pure, Except.pure] at ok
  | some r =>
    obtain ⟨s, _, same⟩ := bind_ok.mp ok
    simp [pure, Except.pure] at same
    cases same
    obtain ⟨owner, checker, source⟩ := runResidual_source selected
    exact ⟨owner, checker, (associated_iff _ _).mpr source⟩

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck

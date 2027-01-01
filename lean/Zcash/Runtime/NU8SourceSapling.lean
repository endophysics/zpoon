module

public import Zcash.Runtime.NU8SourceSaplingHints
public import Zcash.Runtime.NU8SourceSaplingOld
public import Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs
import all Zcash.Runtime.NU8SourceSaplingEquations
import all Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs

@[expose] public section

namespace Zcash.Runtime.NU8SourceSapling
open Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Authorization.Shielded (SaplingPlan Call)
open Zcash.Validation.Historical
open Zcash.Types (Hash32)
open NU8SelectedEvidence (SaplingInput Material)

/-- The selected job family. On V7 the source owner and signature-info
bytes identify the concrete circuit and RedJubjub variant. The job was
scheduled from the original occurrence: its site messages are not replaced. -/
inductive SelectedSource : MixedShielded.Job → Prop where
  | old (r : MixedShielded.OldRow) : SelectedSource (.old r .sapling)
  | modern {job p} (bundle : job.bundle = .sapling p) (variant : VariantZero p)
      (spendOwner : ∀ s ∈ p.spends, s.auth.site.owner = p.source.owner)
      (bindingOwner : p.binding.site.owner = p.source.owner) : SelectedSource (.modern job)

open Zcash.Experimental.NU8.Authorization.Shielded in
open Zcash.Transaction.V7.Shielded in
private theorem originalProjection {profile request out i x r view roots signed bs p}
    (original : Authorization.Bound profile request out i x r view roots signed)
    (inv : Inventory (required view) (messages signed) bs) (mem : Bundle.sapling p ∈ bs) :
    p.source.owner.key = ⟨2,0⟩ ∧ Sapling.BodySpec p.source.owner.effectCursor p.source.owner.authCursor p.source.body := by
  have requiredAt : Required.sapling p.source ∈ required view := by
    rw [← inv.owners]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  have hit : view.shielded.sapling = some p.source := by
    simpa [required] using requiredAt
  have src := original.computation.ready.original.shielded
  rw [original.view] at src
  have o := src.sapling
  rw [hit,SelectionSpec] at o
  obtain ⟨_,wire,_⟩ := src.envelope
  exact ⟨(o.1.records wire).2.2.1,o.2⟩

open Zcash.Experimental.NU8.Authorization.Shielded in
open Zcash.Transaction.Digest.V7 Zcash.Transaction.V7.Shielded in
/-- The selected V7 circuit and signature encoding follow from the
original projected owner and the same all-sites digest computation that
provided the allocated messages. No local gate need have run. -/
theorem SelectedSource.modern_of_original {profile request out i x r view roots signed bs p cut}
    (original : Authorization.Bound profile request out i x r view roots signed)
    (inv : Inventory (required view) (messages signed) bs) (mem : Bundle.sapling p ∈ bs) :
    SelectedSource (.modern (job cut signed (.sapling p))) := by
  have key := (originalProjection original inv mem).1
  obtain ⟨_,_,sites,_,_,binding⟩ := inv.layout _ mem
  have owner (s) (member : s ∈ p.spends) : s.auth.site.owner = p.source.owner := by
    have inSites : s.auth.site ∈ spendSites p.source := sites ▸ List.mem_map.mpr ⟨s,member,rfl⟩
    obtain ⟨⟨⟨_,_,_⟩,_⟩,_,eq⟩ := List.mem_map.mp inSites
    exact (congrArg UseSite.owner eq).symm
  have rawInfo (u) (member : u ∈ (Bundle.sapling p).signed) :
      u.site.record.info.extract u.site.owner.authCursor.bytes = ByteArray.mk #[0] := by
    have ordered : u.site ∈ (bs.flatMap Bundle.signed).map SignedSite.site :=
      List.mem_map.mpr ⟨u,List.mem_flatMap.mpr ⟨_,mem,member⟩,rfl⟩
    rw [inv.sites] at ordered
    have reached : shieldedSite u.site ∈ Zcash.Transaction.Digest.V7.inventory view := by
      rw [inventory_split]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ordered,rfl⟩)
    obtain ⟨n,indexed⟩ := List.mem_iff_getElem?.mp reached
    exact (Authorization.Shielded.allSites original).2.2 n _ indexed |>.1
  refine .modern rfl ⟨congrArg (·.typeId) key,congrArg (·.variant) key,?_,?_⟩ owner ?_
  · intro s hs
    exact rawInfo s.auth (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩))
  · exact rawInfo p.binding (List.mem_append_right _ List.mem_cons_self)
  · rw [binding]
    rfl

theorem SelectedSource.pool {j} (src : SelectedSource j) : j.pool = .sapling := by
  cases src with
  | old => rfl
  | modern bundle => simp [MixedShielded.Job.pool,bundle]

theorem SelectedSource.fold {j} (src : SelectedSource j) (group : Zcash.Pools.Orchard.Statement.GroupOps)
    (key : Hash32) : j.KeyFold group key := by
  cases src with
  | old => trivial
  | modern bundle => simp [MixedShielded.Job.KeyFold,bundle]

/-- Sapling's output ephemeral point is an explicit canonical input in the
source representation. The additional Action-only ephemeral predicate
requires nothing further for a Sapling job. -/
theorem SelectedSource.ephemeral {j} (src : SelectedSource j) : j.EphemeralMeaning := by
  cases src with
  | old => trivial
  | modern bundle => simp [MixedShielded.Job.EphemeralMeaning,bundle]

private theorem SelectedSource.layout {j} (src : SelectedSource j) {key calls}
    (layout : SourceArguments.Layout j key calls) :
    ∃ site : LocalSaplingCheck.Site, ∃ inputs : RedJubjub.Inputs site.wire,
      LocalSaplingCheck.select j = .ok (some site) ∧
      inputs.bindingPoint.representation = key ∧ inputs.steps.map RedJubjub.Step.call = calls := by
  cases src with
  | old => exact old_layout layout
  | modern atBundle variant spends binding =>
    exact modern_layout atBundle variant spends binding (by simpa [SourceArguments.Layout,atBundle] using layout)

/-- Independent accepted-source facts for a selected Sapling occurrence.
The original layout specifies represented fields, spans and all call
arguments. Its equations have no successful local/worker calls as premises. -/
structure ValidAt (m : Meaning) (keys : SaplingGroth16.Keys) (j : MixedShielded.Job) : Prop where
  source : SelectedSource j
  concrete : Compatible m keys
  equations : ∃ key calls, SourceArguments.Layout j key calls ∧ ∀ c ∈ calls, CallEquation keys c

open Zcash.Pools.Sapling.Statement in
open Zcash.Validation.Historical.SaplingAuthorization in
/-- Historical V5/V6 source fields and equations give the selected local
input using the original span vectors and the common message on `r`. -/
theorem ValidAt.old_of_source {m keys r spends outputs balance span binding} (wire : r.view.Wire)
    (balanceAt : (componentOf r.view).balance = some (balance,span))
    (bindingAt : (componentOf r.view).bindingSig = some binding) (compatible : Compatible m keys)
    (ss : Rows (SpendSource Coordinates.group ((componentOf r.view).anchor.map Prod.fst)) (componentOf r.view).spends spends)
    (os : Rows (OutputSource Coordinates.group) (componentOf r.view).outputs outputs)
    (equations : ∀ c ∈ historicalCalls r spends outputs balance binding, CallEquation keys c) :
    ValidAt m keys (.old r .sapling) :=
  ⟨.old r,compatible,_,_,old_layout_of_source wire balanceAt bindingAt ss os,equations⟩

open Zcash.Experimental.NU8.Authorization.Shielded in
open Zcash.Pools.Sapling.Statement in
open Zcash.Validation.Historical.SaplingAuthorization (SpendSource OutputSource) in
/-- Build the V7 source input from the original occurrence and digest
inventory, canonical representations and exact selected proof/signature
equations. This derives the compatibility layout; callers supply no hints. -/
theorem ValidAt.modern_of_source {m keys profile request out i x r view roots signed bs p cut rep}
    (original : Authorization.Bound profile request out i x r view roots signed)
    (inv : Inventory (required view) (messages signed) bs) (mem : Bundle.sapling p ∈ bs)
    (compatible : Compatible m keys)
    (spends : ∀ s ∈ p.spends, SpendSource Coordinates.group (saplingSharedAnchor p) s.effect (rep.spend s))
    (outputs : ∀ o ∈ p.outputs, OutputSource Coordinates.group o.effect (rep.output o))
    (equations : ∀ c ∈ saplingCalls Coordinates.group p rep, CallEquation keys c) :
    ValidAt m keys (.modern (job cut signed (.sapling p))) := by
  obtain ⟨_,spansS,_,_,spansO,_⟩ := inv.layout _ mem
  have layout := modern_layout_of_source (originalProjection original inv mem).2 spansS spansO spends outputs
  exact ⟨SelectedSource.modern_of_original original inv mem,compatible,_,_,layout,equations⟩

/-- Derive the selected site's byte decoder and all of the exact selected
primitive inputs. The local checker is not invoked to establish validity. -/
theorem ValidAt.realize {m keys j} (h : ValidAt m keys j) :
    ∃ x : SaplingInput keys j, Material m j x.valid.bindingKey x.valid.calls := by
  obtain ⟨key,calls,layout,equations⟩ := h.equations
  obtain ⟨site,inputs,selected,keyAt,callsAt⟩ := h.source.layout layout
  have equations' : ∀ c ∈ inputs.steps.map RedJubjub.Step.call, CallEquation keys c := by
    rw [callsAt]
    exact equations
  let valid := checked_of_equations inputs equations'
  have decoded := decode_of_source inputs
  let x : SaplingInput keys j := ⟨site,selected,valid,decoded⟩
  refine ⟨x, ⟨?_,h.source.fold _ _,fun c member => h.concrete j h.source.pool c (valid.validCall member)⟩⟩
  show SourceArguments.Layout j inputs.bindingPoint.representation (inputs.steps.map RedJubjub.Step.call)
  rwa [keyAt,callsAt]

/-- The same concrete equations supply the existing independent source
interface, including Action-only compatibility vacuity for Sapling. -/
theorem ValidAt.primitive {m keys j} (h : ValidAt m keys j) : PrimitiveSource m j := by
  obtain ⟨x,material⟩ := h.realize
  exact ⟨x.valid.bindingKey,x.valid.calls,material.layout,material.binding,h.source.ephemeral,material.meaning⟩

/-- A job under the selected concrete meaning reuses the primitive source
premise without restating the equations or calling any local checker. -/
theorem ValidAt.of_primitive {m keys j} (source : SelectedSource j)
    (valid : PrimitiveSource (SaplingLocal.meaning keys m) j) : ValidAt (SaplingLocal.meaning keys m) keys j := by
  obtain ⟨key,calls,layout,_,_,equations⟩ := valid
  refine ⟨source,Compatible.concrete keys m,key,calls,layout,fun c mem => ?_⟩
  exact callEquation_iff.mpr ((concrete_iff source.pool).mp (equations c mem))

/-- The selected gate returns the same proof-bearing original-site evidence
that the source equations determined. -/
theorem ValidAt.run {m keys j} (h : ValidAt m keys j) (owner : LocalSaplingCheck.Owner) :
    ∃ a : LocalSaplingCheck.Evidence, LocalSaplingCheck.run keys owner j = .ok (some a) ∧
      Material m j a.checked.bindingKey a.checked.calls := by
  obtain ⟨x,material⟩ := h.realize
  exact ⟨x.evidence owner,x.run owner,material⟩

/-- Successful source realization cannot be reattached at another job
ordinal, even if its represented call list happens to be identical. -/
theorem different_position_not_owned {p : Policy.Prepared} {j} {keys : SaplingGroth16.Keys}
    (x : SaplingInput keys j) (session : Nat) {i k : Nat} (different : i ≠ k) :
    MixedShielded.owned p k j (some (x.evidence (LocalSaplingCheck.owner session p i))) = false := by
  have neq : LocalSaplingCheck.owner session p i ≠ LocalSaplingCheck.owner session p k :=
    fun h => different (congrArg LocalSaplingCheck.Owner.position h)
  change (decide (LocalSaplingCheck.owner session p i = LocalSaplingCheck.owner session p k) &&
    (x.evidence (LocalSaplingCheck.owner session p i)).associated j) = false
  simp [neq]

/-- The historical site's previous-output vector is part of association,
even if a replacement context were assigned the same common digest. -/
theorem different_previous_not_associated {a : LocalSaplingCheck.Evidence}
    {r : MixedShielded.OldRow} {ordinal previous w}
    (site : a.site = .old ordinal previous w) (different : r.previousOutputs ≠ previous) :
    a.associated (.old r .sapling) = false := by
  cases h : a.associated (.old r .sapling) with
  | false => rfl
  | true =>
    have selected := a.selected h
    rw [site] at selected
    cases wire : RedJubjub.oldWire r with
    | none => simp [LocalSaplingCheck.select,wire] at selected
    | some actual =>
      simp only [LocalSaplingCheck.select,wire,Except.ok.injEq,Option.some.injEq,
        LocalSaplingCheck.Site.old.injEq] at selected
      exact (different selected.2.1).elim

end Zcash.Runtime.NU8SourceSapling

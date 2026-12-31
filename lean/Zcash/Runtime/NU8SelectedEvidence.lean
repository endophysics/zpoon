module

public import Zcash.Experimental.NU8.Acceptance.SourcePrimitives
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
import all Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import all Zcash.Experimental.NU8.Acceptance.LocalSaplingCheck
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.RedPallas.PlanCheck
import all Zcash.Validation.Historical.SaplingGroth16.Route

@[expose] public section

namespace Zcash.Runtime.NU8SelectedEvidence
open Zcash.Experimental.NU8 Acceptance AuthorizationProgress
open Zcash.Validation.Historical
open MixedShielded (Job Plan jobs)
open Zcash.Types
open Zcash.Experimental.NU8.Authorization.Shielded (Call Receipt)

/-- The selected key pair and deterministic source adapter determine these
inputs. `valid` contains the exact per-proof, per-signature and binding
judgments, not a return from either the local checker or the worker. -/
structure SaplingInput (keys : SaplingGroth16.Keys) (j : Job) where
  site : LocalSaplingCheck.Site
  selected : LocalSaplingCheck.select j = .ok (some site)
  valid : LocalSaplingCheck.Checked keys site.wire
  decoded : site.wire.decode = .ok valid.inputs

private theorem checkRows_complete {R : α → β → Prop}
    {f : Nat → (a : α) → (b : β) → Except LocalSaplingCheck.Error (PLift (R a b))}
    (one : ∀ i a b (h : R a b), f i a b = .ok ⟨h⟩)
    {as : List α} {bs : List β} (valid : Zcash.Validation.Historical.SaplingAuthorization.Rows R as bs)
    (i : Nat) : LocalSaplingCheck.checkRows f i as bs = .ok ⟨valid⟩ := by
  induction valid generalizing i with
  | nil => rfl
  | cons h tail ih => simp [LocalSaplingCheck.checkRows, one _ _ _ h, ih, bind, Except.bind, pure, Except.pure]

private theorem verifySapling {k : SaplingGroth16.Keys} {kind input proof} (h : k.Computed kind input proof) :
    k.verify kind input proof = .ok ⟨h⟩ := by
  unfold SaplingGroth16.Keys.verify
  split
  · rename_i err bad
    rw [h] at bad
    cases bad
  · rfl

def SaplingInput.evidence {keys j} (x : SaplingInput keys j) (owner : LocalSaplingCheck.Owner) :
    LocalSaplingCheck.Evidence := ⟨keys,owner,x.site,x.valid⟩

private theorem SaplingInput.check {keys j} (x : SaplingInput keys j) :
    LocalSaplingCheck.check keys x.site.wire = .ok x.valid := by
  have spends : LocalSaplingCheck.checkRows (R := LocalSaplingCheck.SpendValid keys x.site.wire.raw)
      (fun i s input => do
        let proof ← (keys.verify .spend input.val (s.proof.extract x.site.wire.raw)).mapError (.proof false i)
        let signature := s.signature.extract x.site.wire.raw
        if valid : Zcash.Primitives.RedJubjub.verifyPoint (Zcash.Primitives.RedJubjub.Role.spendAuth.base)
            input.val.rk s.message.val signature = true then
          return ⟨proof.down, (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mp valid⟩
        else throw (.spend i)) 0 x.site.wire.spends x.valid.inputs.spends = .ok ⟨x.valid.spends⟩ := by
    apply checkRows_complete _ x.valid.spends
    intro i s input h
    have sig := (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mpr h.2
    simp [verifySapling h.1, sig, Except.mapError, bind, Except.bind, pure, Except.pure]
  have outputs : LocalSaplingCheck.checkRows (R := LocalSaplingCheck.OutputValid keys x.site.wire.raw)
      (fun i o input => (keys.verify .output input (o.proof.extract x.site.wire.raw)).mapError (.proof true i))
      0 x.site.wire.outputs x.valid.inputs.outputs = .ok ⟨x.valid.outputs⟩ := by
    apply checkRows_complete _ x.valid.outputs
    intro i o input h
    simp [verifySapling h, Except.mapError]
  have binding := (Zcash.Primitives.RedJubjub.verifyPoint_protocol_iff _ _ _ _).mpr x.valid.binding
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at spends outputs
  rw [LocalSaplingCheck.check, x.decoded]
  simp only [Except.mapError, bind, Except.bind, spends, outputs, binding, ↓reduceDIte, pure, Except.pure]

/-- The selected key-pair checker succeeds from its primitive judgments on
the original spans and signing messages. -/
theorem SaplingInput.run {keys j} (x : SaplingInput keys j) (owner : LocalSaplingCheck.Owner) :
    LocalSaplingCheck.run keys owner j = .ok (some (x.evidence owner)) := by
  simp [LocalSaplingCheck.run, x.selected, x.check, SaplingInput.evidence, bind, Except.bind, pure, Except.pure]

open LocalActionCheck (ActionSite ValidBinding ValidSpend)
open Zcash.Validation.Historical.RedPallas (verifySpends verifyBinding verifyResolvedPlan)

/-- The selected Action realization uses the locally decoded source matrix
and actual revision-selected proof input. SpendAuth and Binding are separate
primitive equations on the original signature spans, not a collected reply. -/
structure ActionInput (checker : LocalActionCheck.Checker) (j : Job) where
  site : LocalActionCheck.Site
  selected : LocalActionCheck.select j = .ok (some site)
  prepared : LocalActionCheck.Prepared site
  decoded : LocalActionCheck.prepare site = .ok prepared
  proof : checker prepared.input = .accepted
  spends : ∀ a ∈ prepared.wire.actions, Zcash.Primitives.RedPallas.verify .spendAuth
    a.effect.rk.toWireBytes a.message.val (a.signature.extract a.raw) = true
  binding : ValidBinding (prepared.wire.bindingCall prepared.bindingPoint.representation)

private theorem verifySpends_complete {α : Type} {message : α → ByteArray} {ordinal : Nat → α → Nat}
    {key : α → Hash32} {signature : α → ByteArray} {actions : List α}
    (h : ∀ a ∈ actions, Zcash.Primitives.RedPallas.verify .spendAuth
      (key a).toWireBytes (message a) (signature a) = true) (i : Nat) :
    verifySpends message ordinal key signature i actions = .ok () := by
  induction actions generalizing i with
  | nil => rfl
  | cons a rest ih =>
    simp only [verifySpends, h a List.mem_cons_self, ↓reduceIte]
    exact ih (fun b mem => h b (List.mem_cons_of_mem _ mem)) (i+1)

theorem actionSpendCalls {w : LocalActionCheck.Wire}
    (h : ∀ a ∈ w.actions, Zcash.Primitives.RedPallas.verify .spendAuth
      a.effect.rk.toWireBytes a.message.val (a.signature.extract a.raw) = true) :
    ∀ c ∈ w.spendCalls, ValidSpend c := by
  intro c mem
  obtain ⟨⟨a,i⟩,atZip,rfl⟩ := List.mem_map.mp mem
  exact h a (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atZip))

def ActionInput.residual {checker j} (x : ActionInput checker j) (owner : LocalActionCheck.Owner) :
    LocalActionCheck.Residual := ⟨owner,x.site,x.prepared,checker,x.proof,x.binding⟩

def ActionInput.evidence {checker j} (x : ActionInput checker j) (owner : LocalActionCheck.Owner) :
    LocalActionCheck.Evidence := ⟨x.residual owner,actionSpendCalls x.spends⟩

private theorem actionCheckSite {checker owner site} {p : LocalActionCheck.Prepared site}
    (decoded : LocalActionCheck.prepare site = .ok p)
    (proof : checker p.input = .accepted)
    (spends : ∀ a ∈ p.wire.actions, Zcash.Primitives.RedPallas.verify .spendAuth
      a.effect.rk.toWireBytes a.message.val (a.signature.extract a.raw) = true)
    (binding : ValidBinding (p.wire.bindingCall p.bindingPoint.representation)) :
    ∃ checked, LocalActionCheck.checkSite true checker owner site = .ok checked ∧
      checked.residual = ⟨owner,site,p,checker,proof,binding⟩ := by
  cases site with
  | v7 job =>
    change LocalActionCheck.prepareModern job = .ok p at decoded
    have bounded : verifyBinding p.bindingPoint.representation p.wire.bindingMessage.val
        (p.wire.binding.extract p.wire.bindingRaw) = .ok () := by
      simpa [verifyBinding, ValidBinding, LocalActionCheck.Wire.bindingCall] using binding
    have signatures := verifySpends_complete (ordinal := fun i _ => i) spends 0
    simp only [LocalActionCheck.checkSite, LocalActionCheck.checkModern, decoded, bind, Except.bind]
    split <;> rename_i result
    · simp [proof] at result
    · simp [proof] at result
    · split <;> rename_i received
      · simp [bounded] at received
      · simp only [↓reduceDIte]
        split <;> rename_i signed
        · simp [signatures] at signed
        · exact ⟨_,rfl,rfl⟩
  | old i view previous msg pool =>
    cases built : LocalActionCheck.prepareOld i view previous msg pool with
    | error err => simp [LocalActionCheck.prepare,built,Except.map] at decoded
    | ok prepared =>
      simp only [LocalActionCheck.prepare,built,Except.map,Except.ok.injEq] at decoded
      subst p
      have signed : verifyResolvedPlan prepared.source prepared.plan = .ok () := by
        have each : ∀ use ∈ prepared.plan.actions, Zcash.Primitives.RedPallas.verify .spendAuth
            use.inputs.rk.representation.toWireBytes prepared.plan.message.val
              (use.signature.extract prepared.source.transaction.bytes) = true := by
          intro use seen
          obtain ⟨n,atUse⟩ := List.mem_iff_getElem?.mp seen
          obtain ⟨a,s,atAction,atSig,row⟩ := prepared.rows.atIndex atUse
          let slot : ActionSite := ⟨a,s,prepared.source.transaction.bytes,prepared.plan.message⟩
          have atWire : prepared.prepared.wire.actions[n]? = some slot := by
            simp [prepared.wireAt, LocalActionCheck.oldWire, List.getElem?_zipWith, atAction, atSig, slot]
          have reached := spends slot (List.mem_of_getElem? atWire)
          rw [row.rk, row.signatureAt]
          exact reached
        have bound := binding
        rw [prepared.wireAt, prepared.bindingAt] at bound
        have signature : verifyBinding prepared.plan.bindingKey.representation prepared.plan.message.val
            prepared.source.bindingSignature = .ok () := by
          simp only [ValidBinding,LocalActionCheck.Wire.bindingCall,LocalActionCheck.oldWire] at bound
          simp only [verifyBinding,Zcash.Validation.Historical.ActionAuthorization.BundleSource.bindingSignature,
            bound,↓reduceIte]
        simp [verifyResolvedPlan, verifySpends_complete (ordinal := fun i _ => i) each 0,
          signature, bind, Except.bind]
      have resolved : Zcash.Validation.Historical.Ironwood.LocalAuthorization.checkResolved checker .full
          prepared.source prepared.plan prepared.prepared.input prepared.inputAt =
          .ok ⟨⟨prepared.inputAt ▸ proof,fun _ => signed,
            fun _ => (Zcash.Validation.Historical.RedPallas.verifyResolvedPlan_ok signed).2⟩⟩ := by
        unfold Zcash.Validation.Historical.Ironwood.LocalAuthorization.checkResolved
        split <;> rename_i result
        · simp [proof] at result
        · simp [proof] at result
        · dsimp only
          split <;> rename_i checked
          · simp [signed] at checked
          · rfl
      simp [LocalActionCheck.checkSite,LocalActionCheck.checkOld,built,resolved,Except.mapError,
        bind,Except.bind,pure,Except.pure]

private theorem actionEvidence_ext {a b : LocalActionCheck.Evidence}
    (eq : a.residual = b.residual) : a = b := by
  cases a
  cases b
  cases eq
  rfl

/-- The actual selected Action gate delivers an individual result on the
same job. A conditional result cannot be synthesized from these rows. -/
theorem ActionInput.run {checker j} (x : ActionInput checker j) (owner : LocalActionCheck.Owner) :
    LocalActionCheck.run checker owner j = .ok (some (x.evidence owner)) := by
  obtain ⟨checked,ran,same⟩ := actionCheckSite (owner := owner) x.decoded x.proof x.spends x.binding
  have eq : checked.residual = x.residual owner := same
  simp only [LocalActionCheck.run, x.selected, bind, Except.bind, ran, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq]
  exact actionEvidence_ext eq

/-- Additional compatibility with the chosen source meaning is granular:
the physical layout (including all source intervals), the binding-key fold,
and the meaning of each exact local call. No collector, guard, or block
success is required. -/
structure Material (m : Meaning) (j : Job) (key : Hash32) (calls : List Call) : Prop where
  layout : SourceArguments.Layout j key calls
  binding : j.KeyFold m.group key
  meaning : ∀ c ∈ calls, m.shielded.meaning j c

/-- Only selected local families need additional realization on the actual
ordered source plan. The native case is backed by the original admission. -/
structure Realization (m : Meaning) (keys : Option SaplingGroth16.Keys)
    (action : Option LocalActionCheck.Checker) (plan : Plan) : Prop where
  sapling : ∀ (i : Nat) j k, (jobs plan)[i]? = some j → keys = some k → j.pool = .sapling →
    ∃ x : SaplingInput k j, Material m j x.valid.bindingKey x.valid.calls
  action : ∀ (i : Nat) j check, (jobs plan)[i]? = some j → action = some check → LocalActionCheck.covers j = true →
    ∃ x : ActionInput check j, Material m j x.prepared.bindingPoint.representation
      ((x.residual (LocalActionCheck.owner 0 plan.prepared i)).calls)

theorem Realization.native (m : Meaning) (plan : Plan) : Realization m none none plan :=
  ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩

structure CheckedAt (m : Meaning) (j : Job) (r : MixedShielded.Evidence) : Prop where
  associated : MixedShielded.association j r = true
  verdict : TruthfulReceipt m.shielded.meaning j r
  valid : ∀ e ∈ r.receipts, m.shielded.meaning j e.call
  binding : j.BindingFold m.group r
  ephemeral : j.EphemeralMeaning

private theorem rendered_at {m j key calls r} (h : Material m j key calls)
    (sameKey : r.derived = key) (sameRows : r.receipts = SourceArguments.render calls)
    (ephemeral : j.EphemeralMeaning) : CheckedAt m j r := by
  have associated : MixedShielded.association j r = true := by
    have same : MixedShielded.association j r =
        MixedShielded.association j (.mk key (SourceArguments.render calls)) := by
      cases j with
      | old row pool =>
        cases pool <;> (simp only [MixedShielded.association]; rw [sameKey,sameRows]; rfl)
      | modern j => simp only [MixedShielded.association]; rw [sameKey,sameRows]; rfl
    rw [same]
    exact h.layout.readback
  have every (receipt) (mem : receipt ∈ r.receipts) :
      receipt.accepted = true ∧ m.shielded.meaning j receipt.call := by
    rw [sameRows] at mem
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,h.meaning c seen⟩
  exact ⟨associated, fun e mem => ⟨fun _ => (every e mem).2,fun _ => (every e mem).1⟩,
    fun e mem => (every e mem).2, by simpa only [Job.BindingFold,sameKey] using h.binding, ephemeral⟩

private theorem CheckedAt.native {m j r} (prior : CheckedAt m j r) :
    CheckedAt m j (.mk r.derived r.receipts) :=
  ⟨by cases j with
    | old row pool => cases pool <;> exact prior.associated
    | modern j => exact prior.associated,
    prior.verdict,prior.valid,prior.binding,prior.ephemeral⟩

/-- What one selected row actually represents. In the native arm both the
derived key and the original ordered receipt vector are unchanged. The two
local constructors instead come from their exact selected pure gates. -/
inductive Chosen (keys : Option SaplingGroth16.Keys) (action : Option LocalActionCheck.Checker)
    (session : Nat) (p : Policy.Prepared) (i : Nat) (j : Job) (original : MixedShielded.Evidence) :
    MixedShielded.Evidence → Prop where
  | native (sapling : ∀ k, keys = some k → j.pool ≠ .sapling)
      (uncovered : ∀ check, action = some check → LocalActionCheck.covers j = false) :
      Chosen keys action session p i j original (.mk original.derived original.receipts)
  | sapling (pool : j.pool = .sapling) {k a} (selected : keys = some k)
      (owner : a.owner = LocalSaplingCheck.owner session p i)
      (site : LocalSaplingCheck.select j = .ok (some a.site))
      (ran : LocalSaplingCheck.run k (LocalSaplingCheck.owner session p i) j = .ok (some a)) :
      Chosen keys action session p i j original (.localSapling a)
  | action (pool : LocalActionCheck.covers j = true) {check a} (selected : action = some check)
      (ran : LocalActionCheck.run check (LocalActionCheck.owner session p i) j = .ok (some a)) :
      Chosen keys action session p i j original (.localAction a)

private theorem choose {m keys action session plan i j original}
    (choice : Realization m keys action plan) (atJob : (jobs plan)[i]? = some j)
    (prior : CheckedAt m j original) :
    ∃ r, CheckedAt m j r ∧ Chosen keys action session plan.prepared i j original r := by
  by_cases pool : j.pool = .sapling
  · cases h : keys with
    | none =>
      exact ⟨_,prior.native,.native (fun _ h => nomatch h) (fun _ _ => by simp [LocalActionCheck.covers,pool])⟩
    | some k =>
      obtain ⟨x, material⟩ := choice.sapling i j k atJob h pool
      let owner := LocalSaplingCheck.owner session plan.prepared i
      exact ⟨.localSapling (x.evidence owner), rendered_at material rfl rfl prior.ephemeral,
        .sapling pool rfl rfl x.selected (x.run owner)⟩
  · cases h : action with
    | none => exact ⟨_,prior.native,.native (fun _ _ => pool) (fun _ h => nomatch h)⟩
    | some check =>
      have covered : LocalActionCheck.covers j = true := by simp [LocalActionCheck.covers,pool]
      obtain ⟨x, material⟩ := choice.action i j check atJob h covered
      let owner := LocalActionCheck.owner session plan.prepared i
      exact ⟨.localAction (x.evidence owner), rendered_at material rfl rfl prior.ephemeral,
        .action covered rfl (x.run owner)⟩

/-- Synchronized original and selected inventories, indexed by physical job
position, not by transaction ID or by the presence of identical calls. -/
inductive Inventory (m : Meaning) (keys : Option SaplingGroth16.Keys) (action : Option LocalActionCheck.Checker)
    (session : Nat) (p : Policy.Prepared) :
    Nat → List Job → List MixedShielded.Evidence → List MixedShielded.Evidence → Prop where
  | nil : Inventory m keys action session p i [] [] []
  | cons : CheckedAt m j r → Chosen keys action session p i j original r →
      Inventory m keys action session p (i+1) js originals rs →
      Inventory m keys action session p i (j :: js) (original :: originals) (r :: rs)

private theorem inventory {m keys action session plan js originals i}
    (choice : Realization m keys action plan)
    (source : MixedShielded.Verified m.shielded.meaning js originals)
    (position : ∀ (n : Nat) j, js[n]? = some j → (jobs plan)[i+n]? = some j)
    (truth : ∀ (n : Nat) j r, js[n]? = some j → originals[n]? = some r →
      TruthfulReceipt m.shielded.meaning j r ∧ j.BindingFold m.group r ∧ j.EphemeralMeaning) :
    ∃ selected, Inventory m keys action session plan.prepared i js originals selected := by
  induction source generalizing i with
  | nil => exact ⟨[], .nil⟩
  | @cons j r js rs related all rest ih =>
    obtain ⟨verdict,fold,ephemeral⟩ := truth 0 j r rfl rfl
    have atJob := position 0 j rfl
    rw [Nat.add_zero] at atJob
    obtain ⟨row,checked,picked⟩ := choose choice (session := session) atJob
      ⟨related,verdict,all,fold,ephemeral⟩
    obtain ⟨tail,kept⟩ := ih (i := i+1) (fun n j atLater => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 n] using position (n+1) j atLater)
      (fun n j r atJob atReply => truth (n+1) j r atJob atReply)
    exact ⟨row :: tail, .cons checked picked kept⟩

private theorem Inventory.verified {m keys action session p i js originals selected}
    (h : Inventory m keys action session p i js originals selected) :
    MixedShielded.Verified m.shielded.meaning js selected := by
  induction h with
  | nil => exact .nil
  | cons checked _ _ ih => exact .cons checked.associated checked.valid ih

private theorem Inventory.atRow {m keys action session p i js originals selected}
    (h : Inventory m keys action session p i js originals selected)
    {n j r} (job : js[n]? = some j) (row : selected[n]? = some r) :
    ∃ before, originals[n]? = some before ∧ CheckedAt m j r ∧ Chosen keys action session p (i+n) j before r := by
  induction h generalizing n j r with
  | nil => cases job
  | @cons j r i before js originals rs checked picked _ ih =>
    cases n with
    | zero =>
      cases Option.some.inj job
      cases Option.some.inj row
      exact ⟨before,rfl,checked,by simpa only [Nat.add_zero] using picked⟩
    | succ n =>
      simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 n] using ih job row

theorem Inventory.chosen_at {m keys action session p i js originals selected}
    (h : Inventory m keys action session p i js originals selected) {n j r before}
    (job : js[n]? = some j) (row : selected[n]? = some r) (original : originals[n]? = some before) :
    Chosen keys action session p (i+n) j before r := by
  obtain ⟨seen,atOriginal,_,picked⟩ := h.atRow job row
  cases Option.some.inj (original.symm.trans atOriginal)
  exact picked

private theorem Chosen.actionOwned {keys action session p i j original r}
    (h : Chosen keys action session p i j original r) :
    MixedShielded.actionOwned p (some session) i j r.action? = true := by
  cases h with
  | native | sapling => rfl
  | action pool selected ran =>
    obtain ⟨owner,_,associated⟩ := LocalActionCheck.run_source ran
    simp [MixedShielded.actionOwned,MixedShielded.Evidence.action?,MixedShielded.ActionEvidence.residual,owner,associated]

private theorem Chosen.actionSelected {keys action session p i j original r check}
    (h : Chosen keys action session p i j original r) (selected : action = some check) :
    ActionLocalSelection.individual r = true ∧ ActionLocalSelection.selected p session i j r.action? = true := by
  refine ⟨?_,?_⟩
  · cases h <;> rfl
  · unfold ActionLocalSelection.selected
    rw [h.actionOwned]
    cases h with
    | native _ uncovered => simp [uncovered _ selected,MixedShielded.Evidence.action?]
    | sapling pool => simp [LocalActionCheck.covers,pool,MixedShielded.Evidence.action?]
    | action covered => simp [covered,MixedShielded.Evidence.action?]

private theorem Inventory.actionSchedule {m keys action session p i js originals selected check}
    (h : Inventory m keys action session p i js originals selected) (mode : action = some check) :
    ActionLocalSelection.checkSchedule p session MixedShielded.Evidence.action?
      ActionLocalSelection.individual i js selected = true := by
  induction h with
  | nil => rfl
  | cons _ picked _ ih =>
    have point := picked.actionSelected mode
    simp only [ActionLocalSelection.checkSchedule,point.1,point.2,ih,Bool.and_self]

private theorem verified_at {meaning js rows} (h : MixedShielded.Verified meaning js rows)
    {i : Nat} {j r} (atJob : js[i]? = some j) (atRow : rows[i]? = some r) :
    MixedShielded.association j r = true ∧ ∀ e ∈ r.receipts, meaning j e.call := by
  induction h generalizing i j r with
  | nil => cases atJob
  | cons associated valid tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj atJob
      cases Option.some.inj atRow
      exact ⟨associated,valid⟩
    | succ i => exact ih atJob atRow

private theorem Inventory.replies {m keys action session p i js originals selected}
    (h : Inventory m keys action session p i js originals selected) :
    ShieldedReplies m.shielded.meaning js selected := by
  induction h with
  | nil => exact .nil
  | cons checked _ _ ih => exact .cons checked.associated checked.verdict checked.valid ih

/-- Admission and exact selected gate results refer to the same transcript.
Script, recovery, prepared plan, scope, keys and selected checker are not
changed by the conversion. -/
structure Selected (m : Meaning) (keys : Option SaplingGroth16.Keys) (action : Option LocalActionCheck.Checker)
    (session : Nat) (q : Scope) (x : Prescription) (plan : Plan) (build : Authorization.PQ.Build)
    (original selected : Answers) : Prop where
  admitted : Admitted m q x plan build selected
  scripts : selected.scripts = original.scripts
  old : selected.old = original.old
  recovery : selected.recovery = original.recovery
  inventory : Inventory m keys action session plan.prepared 0 (jobs plan) original.shielded selected.shielded
  actionGate : ∀ check, action = some check → ActionLocalSelection.check session plan selected.shielded = .ok ()
theorem Selected.finish {m keys action session q x plan build original selected}
    (h : Selected m keys action session q x plan build original selected) :
    MixedShielded.finish plan selected.shielded = .ok () :=
  shielded_finish_complete h.inventory.replies h.admitted.obligations.addresses h.admitted.obligations.actionAddresses

theorem Selected.saplingSource {m keys action session q x plan build original selected}
    (h : Selected m keys action session q x plan build original selected) :
    ActionLocalSelection.SaplingSource keys session plan selected.shielded := by
  intro i j r atJob atRow
  obtain ⟨_,_,_,picked⟩ := h.inventory.atRow atJob atRow
  cases picked with
  | native sapling _ =>
    intro enabled
    cases mode : keys with
    | none => simp [mode] at enabled
    | some k => exact sapling k mode
  | sapling _ mode _ _ ran => exact ⟨_,mode,by simpa only [Nat.zero_add] using ran⟩
  | action covered => exact fun _ pool => by simp [LocalActionCheck.covers,pool] at covered

theorem Selected.actionAt {m keys action session q x plan build original selected}
    (h : Selected m keys action session q x plan build original selected)
    {check i j r} (mode : action = some check) (atJob : (jobs plan)[i]? = some j)
    (atRow : selected.shielded[i]? = some r) (covered : LocalActionCheck.covers j = true) :
    ∃ a, r = .localAction a ∧
      LocalActionCheck.run check (LocalActionCheck.owner session plan.prepared i) j = .ok (some a) := by
  obtain ⟨_,_,_,picked⟩ := h.inventory.atRow atJob atRow
  cases picked with
  | native _ absent => rw [absent check mode] at covered; cases covered
  | sapling pool => simp [LocalActionCheck.covers,pool] at covered
  | action _ selected ran =>
    cases Option.some.inj (selected.symm.trans mode)
    exact ⟨_,rfl,by simpa only [Nat.zero_add] using ran⟩


/-- Replace only the rows whose local realization was selected. The
resulting admissible witness is for the original source transition and the
real local constructor at every covered slot; it is not a native transcript
with fabricated local fields. -/
theorem Realization.admitted {m keys action q x plan build original}
    (choice : Realization m keys action plan) (session : Nat)
    (source : Admitted m q x plan build original) :
    ∃ selected, Selected m keys action session q x plan build original selected := by
  let prior := source.obligations
  have native (i : Nat) j r (atJob : (jobs plan)[i]? = some j) (atRow : original.shielded[i]? = some r) :
      TruthfulReceipt m.shielded.meaning j r ∧ j.BindingFold m.group r ∧ j.EphemeralMeaning := by
    have truthful := prior.verdicts i j r atJob atRow
    have shape := verified_at prior.shielded atJob atRow
    exact ⟨truthful,prior.truth.binding i j r atJob atRow,
      prior.truth.encoding i j r atJob atRow shape.1
        (List.all_eq_true.mpr (fun e mem => (truthful e mem).mpr (shape.2 e mem)))⟩
  obtain ⟨rows, aligned⟩ := inventory (session := session) (i := 0) choice prior.shielded
    (by simpa only [Nat.zero_add] using fun _ _ h => h) native
  let selected := { original with shielded := rows }
  have addressed : MixedShielded.Addresses plan rows := by
    intro i j a job row
    obtain ⟨_,_,_,picked⟩ := aligned.atRow job row
    cases picked with
    | sapling _ _ owner site _ => exact ⟨by rw [owner,Nat.zero_add]; rfl,site⟩
  have actions : MixedShielded.actionOwners plan.prepared none MixedShielded.Evidence.action?
      0 (jobs plan) rows = true := by
    apply MixedShielded.actionOwners_any_session (session := session) (MixedShielded.actionOwners_complete ?_)
    intro i j r job row
    obtain ⟨_,_,_,picked⟩ := aligned.atRow job row
    exact picked.actionOwned
  have evidence : Acceptance.Evidence m build plan selected := by
    refine ⟨prior.truth.transparent,?_,?_,?_,prior.truth.recovery⟩
    · intro i j r job row e mem _
      obtain ⟨_,_,checked,_⟩ := aligned.atRow job row
      exact checked.valid e mem
    · intro i j r job row
      obtain ⟨_,_,checked,_⟩ := aligned.atRow job row
      exact checked.binding
    · intro i j r job row _ _
      obtain ⟨_,_,checked,_⟩ := aligned.atRow job row
      exact checked.ephemeral
  refine ⟨selected,⟨⟨source.toPreparedSource,source.construction,?_⟩,rfl,rfl,rfl,aligned,?_⟩⟩
  · refine ⟨prior.schedule,prior.modern,prior.resources,prior.historical,aligned.verified,addressed,actions,
      evidence,?_,prior.recoveryOwner,prior.recovery⟩
    intro i j r job row
    obtain ⟨_,_,checked,_⟩ := aligned.atRow job row
    exact checked.verdict
  · intro check mode
    simp only [ActionLocalSelection.check,selected,aligned.actionSchedule mode,↓reduceIte]

end Zcash.Runtime.NU8SelectedEvidence

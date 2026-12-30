module

public import Zcash.Experimental.NU8.Acceptance.SourceReplies
public import Zcash.Experimental.NU8.Acceptance.CanonicalState

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SourceHistory
open Zcash.Primitives Zcash.Validation.Historical Zcash.Chain.Historical
open ShieldedState AuthorizationProgress

/-- Source coordinates, before allocating a plan, obtaining answers, or
computing a single child tree or cache. The MMR here belongs to the parent. -/
structure Input where
  flight : Policy.Flight
  block : Block.Result
  checked : Block.Checked
  header : HeaderRecord
  proposal : Coins.Proposal
  fresh : Triple HashSet
  parent : MMR

def Input.fill (i : Input) (trees : TreesAt) (mmr : MMR) : Prescription :=
  ⟨i.flight,i.block,i.checked,i.header,i.proposal,i.fresh,trees,mmr⟩

/-- Authorization and preparation refer only to the original coordinates;
the retained tree and cache coordinates are not proposed child values. -/
def Input.retained (i : Input) (s : State) : Prescription :=
  i.fill ⟨s.sapling.current,s.orchard.current,s.ironwood.current⟩ i.parent

/-- Only one source-derived tree extension needs a representable history.
The representation is independent of every backend and validation result. -/
def Extension (m : Meaning) (s : State) (p : Policy.Prepared) (trees : TreesAt) : Prop :=
  ∃ leaves inputs, Represents m s leaves ∧ TreeLeafSource p inputs ∧ TreePost m leaves inputs trees

structure Facts (m : Meaning) (s : State) (g : Nat) (raw : Branch.Input) (i : Input) : Prop where
  within : Deployment.Within s.profile (s.height + 1)
  window : s.headers.size = Deployment.required s.profile.consensus (s.height + 1)
  history : s.history = some i.parent
  time : raw.receivedAt < 2 ^ 64
  framing : Framing (s.deployment s.profile.consensus.nu8Stop) (scope s g raw).input i.flight
  commitment : Block.HeaderMatch Blake2b256.Model.hash i.flight.context.block i.block i.checked
  header : Header.Admissible m.equihash (scope s g raw) i.block i.header
  unchanged : s.sprout.valueBalance = i.proposal.economics.after.physical.sprout
  digests : Constructible m.sha (scope s g raw).input i.flight.plan i.block
  resolution : Resolution (scope s g raw) i.flight i.block i.checked i.proposal
  coinbase : RecoveryCoinbase ((i.retained s).view (scope s g raw))
  paid : Economics.Payouts (resolutionSchedule (scope s g raw)).required i.proposal.rows
  effects : EffectsAdmission s ((i.retained s).view (scope s g raw)) i.fresh
  cache : ∀ trees, Extension m s ((i.retained s).view (scope s g raw)) trees →
    History.CanonicalRequirements s i.block (i.proposal.rows.map events)
      (roots ((i.fill trees i.parent).after s).pools)

/-- The measured source domain gives the entire scoped premise; local time
eligibility and provider execution are not part of this implication. -/
theorem Facts.prepared {m s g raw i} (h : Facts m s g raw i)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (trees mmr) :
    PreparedSource m (scope s g raw) (i.fill trees mmr) := by
  have domain : Supported (scope s g raw) :=
    ⟨config,rfl,active,h.within,h.window,by change s.history.isSome = true; rw [h.history]; rfl,
      rfl,rfl,generation,h.time,Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨⟨domain,h.framing,h.commitment,h.header,h.unchanged⟩,h.digests,h.resolution,h.coinbase,h.paid⟩

def Canonical (m : Meaning) (s : State) (g : Nat) (raw : Branch.Input) (i : Input)
    (trees : TreesAt) (mmr : MMR) : Prop :=
  Extension m s ((i.retained s).view (scope s g raw)) trees ∧
  HistorySource s i.block (i.proposal.rows.map events) ((i.fill trees mmr).after s) mmr

/-- No prescribed output equality. Parent fidelity, bounded tree jobs and
representability at the canonical extension suffice to construct both caches. -/
theorem Facts.construct {m s g raw i} (h : Facts m s g raw i) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) (generation : g < 2 ^ 64) :
    ∃ trees mmr, Canonical m s g raw i trees mmr ∧
      ConstructibleState m (scope s g raw) (i.fill trees mmr) := by
  let sc : SaplingTreeStaged.Context := ⟨g,i.block.headerId,s.tip,i.block.fingerprint⟩
  let mc : NoteTreeStaged.Context := ⟨g,i.block.headerId,s.tip,i.block.fingerprint⟩
  obtain ⟨trees,leaves,inputs,parent,source,post,unique⟩ :=
    canonical_tree_source (q := scope s g raw) (x := i.retained s) h.effects prior
      initialS initialM sc mc generation generation
  have ext : Extension m s ((i.retained s).view (scope s g raw)) trees :=
    ⟨leaves,inputs,parent,source,post⟩
  obtain ⟨mmr,admissible⟩ := (h.cache trees ext).admissible parent.mmr
  obtain ⟨p,ls,_,activation,order,window,present,step⟩ := admissible.complete_source parent.mmr
  exact ⟨trees,mmr,⟨ext,p,ls,activation,order,window,present,step⟩,
    ⟨h.effects,unique,admissible⟩⟩

theorem Facts.admitted {m s g raw i build} (h : Facts m s g raw i)
    (source : SourceReplies.Source m (scope s g raw) (i.retained s) build)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) :
    ∃ trees mmr plan answers, Canonical m s g raw i trees mmr ∧
      Admitted m (scope s g raw) (i.fill trees mmr) plan build answers := by
  obtain ⟨trees,mmr,canonical,constructed⟩ := h.construct prior initialS initialM generation
  have bindings : SourceReplies.Source m (scope s g raw) (i.fill trees mmr) build :=
    ⟨source.transparent,source.rows,source.recovery⟩
  obtain ⟨plan,answers,ok⟩ := bindings.admitted (h.prepared config active generation _ _) constructed
  exact ⟨trees,mmr,plan,answers,canonical,ok⟩

/-- Use the constructed OP_TRUE transcript in the admitted bundle itself,
not merely as a parallel witness about the same block. -/
theorem active_admitted {m s g raw i build} (h : Facts m s g raw i)
    (activity : SourceReplies.Active m (scope s g raw) (i.retained s) build)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) :
    ∃ trees mmr plan answers, Admitted m (scope s g raw) (i.fill trees mmr) plan build answers ∧
      answers.old.records ≠ [] := by
  obtain ⟨ts,mmr,plan,r,_,a⟩ := h.admitted activity.source config active generation prior initialS initialM
  obtain ⟨old,rows,truth,nonempty⟩ := activity.transcript
  let o := a.obligations
  let t := o.truth.transparent
  exact ⟨ts,mmr,plan,{r with old := old},⟨a.toPreparedSource,a.construction,
    ⟨o.schedule,o.modern,o.resources,rows,o.shielded,o.addresses,o.actionAddresses,
      ⟨⟨t.legacy,truth,t.pq,t.refinement⟩,o.truth.shielded,o.truth.binding,o.truth.encoding,o.truth.recovery⟩,
      o.verdicts,o.recoveryOwner,o.recovery⟩⟩,nonempty⟩

/-- Nonempty, newest-first source history. The second input is justified at
the first canonical output only. No `Fidelity`, validation result, receipt or
backend is a premise of either step. This is not a retained-session liveness
claim: successful individual validator executions may use different backends. -/
theorem activation_and_spend {m pr path build i} (o : Origin m pr path) (first next : Branch.Input)
    (base : Facts m (embed path.state) 0 first i)
    (quiet : SourceReplies.Base m (scope (embed path.state) 0 first) (i.retained (embed path.state)) build)
    (firstTime : Header.Eligible (scope (embed path.state) 0 first) i.block)
    (successor : ∀ trees mmr, Canonical m (embed path.state) 0 first i trees mmr →
      let s := (i.fill trees mmr).after (embed path.state)
      ∃ j, Facts m s 1 next j ∧ SourceReplies.Active m (scope s 1 next) (j.retained s) build ∧
        Header.Eligible (scope s 1 next) j.block) :
    ∃ parent tip x plan r, Admitted m (scope parent 1 next) x plan build r ∧ r.old.records ≠ [] ∧
      tip = x.after parent ∧ OriginalSuffix m build (embed path.state) [next,first] tip ∧
      ValidatedSuffix m build (embed path.state) [next,first] tip ∧ Fidelity m tip ∧
      tip.profile = path.state.profile ∧ tip.height = path.state.height + 2 := by
  let start := embed path.state
  have activation : start.profile.consensus.activations.nu8.getD 0 = start.height + 1 := by
    rw [show start.profile.consensus.activations.nu8 = some (start.height + 1) from o.cut]; rfl
  obtain ⟨trees,mmr,plan,r,canonical,admitted⟩ := base.admitted quiet.source o.configuration
    (Nat.le_of_eq activation) (by decide) o.fidelity o.initialS o.initialM
  let s := (i.fill trees mmr).after start
  have one : OriginalSuffix m build start [first] s := .next .nil admitted firstTime
  have prior : Fidelity m s := (activation_history o one).2.1
  obtain ⟨j,facts,activity,time⟩ := successor trees mmr canonical
  have active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1 :=
    Nat.le_succ_of_le (Nat.le_of_eq activation)
  obtain ⟨ts,cache,p,a,admittedNext,nonempty⟩ := active_admitted facts activity o.configuration
    active (by decide) prior o.initialS o.initialM
  let tip := (j.fill ts cache).after s
  have two : OriginalSuffix m build start [next,first] tip := .next one admittedNext time
  obtain ⟨validated,represented,profile,_⟩ := activation_history o two
  exact ⟨s,tip,j.fill ts cache,p,a,admittedNext,nonempty,rfl,two,validated,represented,profile,rfl⟩

end Zcash.Experimental.NU8.Acceptance.SourceHistory

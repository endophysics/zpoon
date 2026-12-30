module

import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
import all Zcash.Experimental.NU8.Acceptance.SaplingLocal
public import Zcash.Experimental.NU8.Acceptance.SaplingLocal
public import Zcash.Experimental.NU8.Acceptance.LocalActionCheckFold

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ActionLocal

open Zcash.Primitives Zcash.Validation.Historical
open Authorization.Shielded (Call Receipt)
open MixedShielded (Job)

/-- The selected aggregate decision is about the entire ordered typed input.
    SpendAuth and Binding are interpreted with their distinct RedPallas bases. -/
def primitives (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (native : MixedShielded.Primitives) : MixedShielded.Primitives :=
  { (keys.elim native fun k => SaplingLocal.primitives k native) with
    actionProof := fun _ rows bytes => LocalActionCheck.ValidCall check ⟨.aggregateProof,.proof rows bytes⟩
    actionSignature := fun _ key msg sig => Zcash.Primitives.RedPallas.Valid .spendAuth key.toWireBytes msg.val sig
    actionBinding := fun _ key msg sig => Zcash.Primitives.RedPallas.Valid .binding key.toWireBytes msg.val sig }

def meaning (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys) (native : Meaning) : Meaning :=
  { native with shielded := primitives check keys native.shielded, group := Pallas.group }

/-- The boundary admits native observations only at Sapling jobs, and only
    when local Sapling was not selected. No Action proof, curve decoding,
    fold, SpendAuth or Binding predicate is assumed here. -/
structure Interpretation (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (native : MixedShielded.Primitives) (js : List Job) (es : List MixedShielded.Evidence) : Prop where
  selected : ∀ (i : Nat) (j : Job) (e : MixedShielded.Evidence) (a : MixedShielded.ActionEvidence),
    js[i]? = some j → es[i]? = some e → e.action? = some a → a.residual.checker = check
  sapling : ∀ (i : Nat) (j : Job) (a : LocalSaplingCheck.Evidence),
    js[i]? = some j → es[i]? = some (.localSapling a) → ∃ k, keys = some k
  native : ∀ (i : Nat) (j : Job) (key : Zcash.Types.Hash32) (receipts : List Receipt),
    js[i]? = some j → es[i]? = some (.mk key receipts) →
    keys = none ∧ j.pool = .sapling ∧ ∀ r : Receipt, r ∈ receipts → r.accepted = true → native.meaning j r.call

private theorem actionPool {j : Job} {a : LocalActionCheck.Residual} (site : a.associated j = true) :
    j.pool ≠ .sapling := by
  have covered := (LocalActionCheck.covers_iff j).2 ⟨a.site,a.selected site⟩
  intro eq
  simp [LocalActionCheck.covers,eq] at covered

private theorem validCall {check keys native j c} (pool : j.pool ≠ .sapling)
    (valid : LocalActionCheck.ValidCall check c) : (primitives check keys native).meaning j c := by
  obtain ⟨role,args⟩ := c
  cases hp : j.pool with
  | sapling => exact (pool hp).elim
  | orchard | ironwood =>
    cases role <;> cases args <;>
      simp_all [primitives,MixedShielded.Primitives.meaning,LocalActionCheck.ValidCall,
        LocalActionCheck.ValidSpend,LocalActionCheck.ValidBinding,Zcash.Primitives.RedPallas.verify_iff]

private theorem spendCall {check c} (h : LocalActionCheck.ValidSpend c) : LocalActionCheck.ValidCall check c := by
  obtain ⟨role,args⟩ := c
  cases role <;> cases args <;> simp_all [LocalActionCheck.ValidSpend,LocalActionCheck.ValidCall]

private theorem bindingCall (a : LocalActionCheck.Residual) :
    LocalActionCheck.ValidCall a.checker a.bindingCall := a.validBinding

private theorem saplingMeaning {check keys native j c} (pool : j.pool = .sapling) :
    (primitives check keys native).meaning j c =
      (keys.elim native fun k => SaplingLocal.primitives k native).meaning j c := by
  obtain ⟨role,args⟩ := c
  cases role <;> cases args <;> simp [primitives,MixedShielded.Primitives.meaning,pool]

private theorem saplingContext {j : Job} (pool : j.pool = .sapling) (key : Zcash.Types.Hash32) :
    j.KeyFold Pallas.group key ∧ j.EphemeralMeaning := by
  cases j with
  | old r p => cases p <;> simp_all [MixedShielded.Job.pool,MixedShielded.Job.KeyFold,MixedShielded.Job.EphemeralMeaning]
  | modern j =>
    cases h : j.bundle with
    | sapling => simp [MixedShielded.Job.KeyFold,MixedShielded.Job.EphemeralMeaning,h]
    | protocol b => cases hp : b.pool <;> simp_all [MixedShielded.Job.pool]

private theorem actionSite {p : Policy.Prepared} {js : List Job} {es : List MixedShielded.Evidence}
    {i : Nat} {j : Job} {e : MixedShielded.Evidence} {a : MixedShielded.ActionEvidence}
    (owners : MixedShielded.actionOwners p none MixedShielded.Evidence.action? 0 js es = true)
    (jobAt : js[i]? = some j) (replyAt : es[i]? = some e) (h : e.action? = some a) :
    a.residual.associated j = true := by
  have found := MixedShielded.actionOwners_at owners jobAt replyAt
  rw [h] at found
  exact (Bool.and_eq_true_iff.mp found).2

/-- Fold, encoding and all accepted role meanings come from the retained
    local decisions. The supplied interpretation concerns only other roles. -/
theorem interpreted {check keys} {m : Meaning} {build plan} {r : Answers}
    (done : MixedShielded.finish plan r.shielded = .ok ())
    (boundary : Interpretation check keys m.shielded (MixedShielded.jobs plan) r.shielded)
    (scripts : Transparent.Truthful m.transparent build r.scripts r.old)
    (recovery : Economics.truthful m.recovery r.recovery) : Evidence (meaning check keys m) build plan r := by
  have actions := MixedShielded.finish_actionOwners done
  have sapling := MixedShielded.finish_owners done
  refine ⟨scripts,?_,?_,?_,recovery⟩
  · intro i j e hj he receipt seen yes
    cases e with
    | mk key receipts =>
      obtain ⟨rfl,pool,native⟩ := boundary.native i j key receipts hj he
      exact (saplingMeaning pool).mpr (native receipt seen yes)
    | localSapling a =>
      obtain ⟨k,rfl⟩ := boundary.sapling i j a hj he
      have own := MixedShielded.owners_at sapling hj he
      have site := a.selected (Bool.and_eq_true_iff.mp own).2
      exact (saplingMeaning (SaplingLocal.selected_pool site)).mpr
        (SaplingLocal.interpretedLocal own k m.shielded seen)
    | localAction a =>
      have site := actionSite (a := .individual a) actions hj he rfl
      have same := boundary.selected i j (.localAction a) (.individual a) hj he rfl
      obtain ⟨c,mem,rfl⟩ := List.mem_map.mp seen
      exact validCall (actionPool site) (same ▸ a.validCall mem)
    | conditionalAction a spends sound =>
      have site := actionSite (a := .conditional a) actions hj he rfl
      have same := boundary.selected i j (.conditionalAction a spends sound) (.conditional a) hj he rfl
      apply validCall (actionPool site)
      simp only [MixedShielded.Evidence.receipts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at seen
      rcases seen with (rfl | mem) | rfl
      · exact same ▸ a.validProof
      · exact spendCall (sound receipt mem yes)
      · exact same ▸ bindingCall a
  · intro i j e hj he
    cases e with
    | mk key receipts => exact (saplingContext (boundary.native i j key receipts hj he).2.1 key).1
    | localSapling a =>
      have own := MixedShielded.owners_at sapling hj he
      exact (saplingContext (SaplingLocal.selected_pool (a.selected (Bool.and_eq_true_iff.mp own).2)) _).1
    | localAction a => exact LocalActionCheck.Residual.keyFold (actionSite (a := .individual a) actions hj he rfl)
    | conditionalAction a _ _ => exact LocalActionCheck.Residual.keyFold (actionSite (a := .conditional a) actions hj he rfl)
  · intro i j e hj he _ _
    cases e with
    | mk key receipts => exact (saplingContext (boundary.native i j key receipts hj he).2.1 key).2
    | localSapling a =>
      have own := MixedShielded.owners_at sapling hj he
      exact (saplingContext (SaplingLocal.selected_pool (a.selected (Bool.and_eq_true_iff.mp own).2))
        a.checked.bindingKey).2
    | localAction a => exact LocalActionCheck.Residual.ephemerals (actionSite (a := .individual a) actions hj he rfl)
    | conditionalAction a _ _ => exact LocalActionCheck.Residual.ephemerals (actionSite (a := .conditional a) actions hj he rfl)

/-- No counterfactual SpendAuth result is needed from the boundary. The
    conditional owner remains guarded by its retained bad-event exclusion. -/
theorem interpretedBatch {check keys} {m : Meaning} {build} {p : Parallel.Plan} {r : Batch.Answers p}
    (done : Batch.finish p r.shielded = .ok ())
    (safe : ¬ Parallel.SpendBatch.TranscriptBad r.observations)
    (boundary : Interpretation check keys m.shielded p.shielded (r.shielded.map Batch.Reply.observed))
    (scripts : Transparent.Truthful m.transparent build r.scripts r.old)
    (recovery : Economics.truthful m.recovery r.recovery) :
    Evidence (meaning check keys m) build p.mixed r.counterfactual := by
  apply interpreted (r := r.counterfactual) (Batch.finish_counterfactual done safe) _ scripts recovery
  constructor
  · intro i j e a hj he ha
    obtain ⟨reply,hr,rfl⟩ := Batch.reply_at he
    apply boundary.selected i j reply.observed a hj (Batch.observed_at hr)
    cases reply <;> exact ha
  · intro i j a hj he
    obtain ⟨reply,hr,same⟩ := Batch.reply_at he
    cases reply with
    | individual e _ => exact boundary.sapling i j a hj (same ▸ Batch.observed_at hr)
    | aggregate | localAggregate => cases same
  · intro i j key receipts hj he
    obtain ⟨reply,hr,same⟩ := Batch.reply_at he
    cases reply with
    | individual e _ => exact boundary.native i j key receipts hj (same ▸ Batch.observed_at hr)
    | localAggregate => cases same
    | aggregate g e cert =>
      have pool := Batch.aggregate_at done hj hr
      have contrad := (boundary.native i j e.derived [e.proof,e.binding] hj (Batch.observed_at hr)).2.1
      simp [pool,MixedShielded.Job.pool,g.bundleAt,g.ironwood] at contrad

end Zcash.Experimental.NU8.Acceptance.ActionLocal

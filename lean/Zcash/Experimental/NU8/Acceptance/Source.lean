module

public import Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Experimental.NU8.Acceptance.AssemblyProofs
public import Zcash.Experimental.NU8.Acceptance.DomainProofs
public import Zcash.Experimental.NU8.Acceptance.HeaderProofs
public import Zcash.Experimental.NU8.Acceptance.TransparentProofs
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedSource
public import Zcash.Experimental.NU8.Acceptance.HistoryProofs
public import Zcash.Experimental.NU8.Economics.History

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Pools Zcash.Validation.Historical
open ShieldedState

/-- Fixed throughout an accepted path. In particular Bonsai and the block
interpretation share SHA; no predicate accepts a block, schedule or append. -/
structure Meaning where
  transparent : Transparent.Meaning
  shielded : MixedShielded.Primitives
  group : Orchard.Statement.GroupOps
  recovery : Orchard.Recovery.Primitives
  pedersen : Sapling.NoteTree.Pedersen
  sinsemilla : Orchard.NoteTree.Sinsemilla
  equihash : Header.Request → Prop

abbrev Meaning.sha (m : Meaning) := m.transparent.sha

structure Evidence (m : Meaning) (build : Authorization.PQ.Build) (plan : MixedShielded.Plan)
    (r : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build r.scripts r.old
  shielded : MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs plan) r.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) r.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) r.shielded
  recovery : Economics.truthful m.recovery r.recovery

/-- No assumption about refusal, availability, unscheduled jobs, or results
from a foreign generation. The consumers check association themselves. -/
structure Faithful (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ c plan r, b.collect c plan = Except.ok r → Evidence m b.build plan r
  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : NoteTreeStaged.Truthful m.sinsemilla b.action

/-- An empty output list is possible, but an empty *dispatch* for an
original occurrence is not. All old-format rows use their historical common
message; modern rows use the full original per-site schedule. -/
structure Coverage (m : Meaning) (p : Policy.Prepared) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) : Prop where
  prepared : plan.prepared = p
  length : plan.rows.length = p.block.view.transactions.length
  original : ∀ (i : Nat) tx, p.block.view.transactions[i]? = some tx →
    ∃ b r sig row, p.block.rows[i]? = some b ∧ p.proposal.rows[i]? = some r ∧
      p.proposal.signatures[i]? = some sig ∧ plan.rows[i]? = some row ∧
      b.ordinal = i ∧ b.source = tx.source ∧ r.frame.request = ⟨i,tx.source,.all⟩ ∧
      r.frame.txid = b.txid ∧ Coins.Original p.request.parameters (Block.Resolver.occurrence b) r.frame ∧
      Coins.Aligned r.frame.inputs r.spent ∧
      MixedShielded.row p.request.parent.economics.cut i tx r sig = .ok row
  old : ∀ (i : Nat) (v : ActionAuthorization.TxView) (r : Coins.Resolved) body,
    p.block.view.transactions[i]? = some (.old v.supported) → p.proposal.rows[i]? = some r →
    r.frame.body = .old body → ∃ outputs message,
      MixedShielded.previous r = .ok outputs ∧ v.CommonMessage Blake2b256.Model.hash outputs message ∧
      plan.rows[i]? = some (.old ⟨i,r,v,outputs,message,MixedShielded.pools v⟩)
  modern : ∀ (i : Nat) tx (r : Coins.Resolved) view digests,
    p.block.view.transactions[i]? = some (.v7 tx) → p.proposal.rows[i]? = some r →
    r.frame.body = .modern view digests → ∃ x s bs,
      Authorization.Bound p.flight.context.profile p.request p.proposal i x r view digests s ∧
      Authorization.Shielded.Inventory (Authorization.Shielded.required view)
        (Authorization.Shielded.messages s) bs ∧
      plan.rows[i]? = some (.modern (bs.map (Authorization.Shielded.job p.request.parent.economics.cut s)))
  ordered : MixedShielded.Covered (MixedShielded.jobs plan) es
  verified : MixedShielded.Verified m.shielded.meaning (MixedShielded.jobs plan) es
  folds : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) es
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) es

structure Leaves where
  sapling : List Sapling.NoteTree.Node
  orchard : List Orchard.NoteTree.Node
  ironwood : List Orchard.NoteTree.Node

def Leaves.extend (l : Leaves) (p : ShieldedState.Prepared) : Leaves :=
  ⟨l.sapling ++ p.inputs.sapling.leaves,l.orchard ++ p.inputs.orchard.leaves,
    l.ironwood ++ p.inputs.ironwood.leaves⟩

structure Represents (m : Meaning) (s : State) (l : Leaves) : Prop where
  sapling : SaplingTreeValidation.TreeRepresents m.pedersen l.sapling s.sapling.current
  orchard : NoteTreeValidation.TreeRepresents m.sinsemilla l.orchard s.orchard.current
  ironwood : NoteTreeValidation.TreeRepresents m.sinsemilla l.ironwood s.ironwood.current
  mmr : History.Represented s

/-- Separate supplied-state premise. The activation/history consumer derives
it once from historical execution and carries it along the active path. -/
def Fidelity (m : Meaning) (s : State) := ∃ l, Represents m s l

/-- The selected cache, original leaf, frontier, root and exact epoch reset
are stated on the roots of the *installed* state. No native append oracle. -/
def HistorySource (s : State) (b : Block.Result) (rows : List Events) (next : State) (mmr : MMR) : Prop :=
  ∃ p : History.Prepared, ∃ leaves, s.profile.consensus.activations.nu8 = some p.start ∧
    p.start ≤ s.height + 1 ∧ History.parentWindow s p.start = some p.old ∧ s.history = some p.parent ∧
    History.SourceStep s b rows (roots next.pools) p leaves mmr

/-- Joint source interpretation. Component relations retain their own
readback witnesses; none of them can supply an accepted child. -/
structure Transition (m : Meaning) (q : Scope) (s : State) (build : Authorization.PQ.Build)
    (c : Economics.Candidate) (w : Work) (r : Answers) (a : Authorized) (trees : TreesAt) (mmr : MMR) : Prop where
  original : Original m.sha q c
  header : Header.Source m.equihash q c.prepared.block w.header
  transparent : Transparent.Source m.sha (q.request c.schedule.scope) m.transparent build r.scripts r.old
    c.prepared a.resources
  shielded : Coverage m c.prepared w.plan r.shielded
  economic : Economics.Source m.sha m.recovery q c r.recovery a.ledger
  contextual : Contextual q.before.asState (stateRequest q c.schedule.scope c.prepared) w.effects
  sameBlock : w.effects.block = c.prepared.block
  sameRows : w.effects.proposal = c.prepared.proposal
  events : w.effects.rows = c.prepared.proposal.rows.map ShieldedState.events
  inventory : Live q.before c.prepared.proposal.rows s
  consumed : (Coins.consumed c.prepared.proposal.rows).Nodup
  spent : ∀ row ∈ c.prepared.proposal.rows, ∀ coin ∈ row.spent,
    (coin.point,coin) ∈ q.before.entries ∨
    Coins.Earlier (q.before.height + 1) (Coins.Original c.prepared.request.parameters)
      (Block.Resolver.manifest c.prepared.block) c.prepared.proposal.rows row coin
  writes : Writes q c.prepared.block w.header w.effects a.ledger trees mmr s
  history : HistorySource q.before c.prepared.block w.effects.rows s mmr
  extendsTrees : ∀ l, Represents m q.before l → Represents m s (l.extend w.effects)
  empty : (w.effects.inputs.sapling.leaves = [] → s.sapling.current = q.before.sapling.current) ∧
    (w.effects.inputs.orchard.leaves = [] → s.orchard.current = q.before.orchard.current) ∧
    (w.effects.inputs.ironwood.leaves = [] → s.ironwood.current = q.before.ironwood.current)

/-- The accepted transition's recovered Ironwood occurrences and its funding
settlement belong to the same economic certificate. Recovery soundness uses
the non-hash meanings in `Evidence.recovery`; its hash facts are local. -/
theorem Transition.recovery_settlement {m q s build c w r a trees mmr}
    (t : Transition m q s build c w r a trees mmr) :
    Economics.RecoverySource m.recovery (Economics.recoveryJob c.prepared) r.recovery ∧
      Economics.Settlement q.before.profile q.before.parent.economics c.schedule
        c.prepared.proposal.rows c.prepared.proposal.economics :=
  ⟨t.economic.recovery, t.economic.settlement⟩

def Source (m : Meaning) (q : Scope) (s : State) : Prop :=
  ∃ build c w r a trees mmr, Transition m q s build c w r a trees mmr

end Zcash.Experimental.NU8.Acceptance

module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaAuthorization

public section

namespace Downstream.NU8ProtocolSinsemilla

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance ProtocolSinsemilla
open Zcash.Validation.Historical
open Zcash.Experimental.NU8.Authorization.Shielded (job)
open RedPallas (ModernSource ModernUses operations jobIndex MixedJob)

/-- The selected checker has exactly these four provider obligations. Construct
its witness explicitly so adding a hidden native premise breaks the client. -/
theorem checked {m : Meaning} {q : Scope} {b : Backend Id} {out : Ready q}
    (prior : Fidelity (meaning m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send))
    (header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner)
    (observations : ∀ c plan r, b.collect c plan = .ok r → RedPallas.Residual m b.build plan r)
    (sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling)
    (ok : ProtocolSinsemilla.validateM b q = .ok out) :
    Source (meaning m) q out.after ∧ NoteTreeValidation.InitialRootAgreement (meaning m).sinsemilla := by
  have providers : Providers m q b := {
    hashes := hashes, header := header, observations := observations, sapling := sapling
  }
  exact ⟨(validateM_installed prior providers ok).source,initial_root m⟩

/-- Binding and spend roles share this unconditional executable-to-protocol
interface, without a caller-supplied fixed-base agreement. -/
theorem checkedOperation (other : Zcash.Pools.Orchard.Statement.Primitives) (op : RedPallas.Operation) :
    op.verify = true ↔ Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
      op.key.toWireBytes op.message.val op.signature :=
  operation_protocol other op

/-- Freeze the full installed-state eliminator: original rows, per-pool
evidence and calls, binding fold, and each concrete role decision. -/
abbrev InstalledV7Contract : Prop :=
  ∀ {m q child} (_h : ProtocolSinsemilla.Installed m q child) (other : Zcash.Pools.Orchard.Statement.Primitives),
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        ∃ row v roots s bs, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern v roots ∧
          ModernSource c.prepared w.plan i tx row v s bs ∧
          ∀ (k : Nat) (b : Authorization.Shielded.ActionPlan),
            bs[k]? = some (Authorization.Shielded.Bundle.protocol b) →
            let n := jobIndex w.plan i k
            let j : MixedJob := .modern (job c.prepared.request.parent.economics.cut s (.protocol b))
            ∃ e x, r.shielded[n]? = some e ∧ (MixedShielded.jobs w.plan)[n]? = some j ∧
              ModernUses i tx row v s n j b x ∧
              (∃ points : List Zcash.Pools.Orchard.Statement.Point,
                MixedShielded.ActionCommitments (b.source.body.effects.actions.map (·.cv)) points ∧
                (Zcash.Primitives.Pallas.bindingKey points b.source.owner.balance).representation = x.derived ∧
                Zcash.Primitives.Pallas.toSW (Zcash.Primitives.Pallas.bindingKey points b.source.owner.balance) =
                  (points.map Zcash.Primitives.Pallas.toSW).sum -
                  b.source.owner.balance • Zcash.Primitives.Pallas.toSW ((primitives other).groupHash "z.cash:Orchard-cv" "v")) ∧
              ∀ (l : Nat) op, (operations n j x.calls)[l]? = some op →
                (RedPallas.checkJob n j e).observations[l]? = some ⟨op,true,true⟩ ∧
                Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
                  op.key.toWireBytes op.message.val op.signature

theorem checkedInstalledV7 : InstalledV7Contract := @installed_v7

end Downstream.NU8ProtocolSinsemilla

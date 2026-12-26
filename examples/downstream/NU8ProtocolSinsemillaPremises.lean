module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProofs

public section

namespace Downstream.NU8ProtocolSinsemilla

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance ProtocolSinsemilla
open Zcash.Validation.Historical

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

end Downstream.NU8ProtocolSinsemilla

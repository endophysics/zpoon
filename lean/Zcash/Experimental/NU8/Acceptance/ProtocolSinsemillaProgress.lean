module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProofs
public import Zcash.Experimental.NU8.Acceptance.Progress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Validation.Historical

/-- Availability at this exact demand, not an IO liveness claim. The local
RedPallas condition includes exact receipts and required native agreement;
there is no action-exchange condition because that channel is computed. -/
structure Available (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (r : Answers) (b : Backend Id) : Prop where
  send : b.send = Digest.send m.sha
  header : b.header (Header.request q x.block) = .result (Header.request q x.block) true
  collect : ∀ c, Demanded q x c → b.collect c plan = .ok r
  sapling : b.sapling = SaplingTreeStaged.idealExchange m.pedersen
  gate : (RedPallas.inspect plan r.shielded).result = .ok ()
  job : b.treeJob < 2 ^ 64
  compare : b.compare x.mmr = .ok none

theorem Available.realizes {m q x plan r b} (h : Available m q x plan r b) :
    Realizes (meaning m) q x plan r (backend b) :=
  ⟨h.send,h.header,fun c demand => (RedPallas.collect_iff (fun _ => ())).mpr ⟨h.collect c demand,h.gate⟩,
    h.sapling,funext ConcreteSinsemilla.exchange_eq,h.job,h.compare⟩

/-- The selected Action budget follows from original preparation and the
existing pool schedule limits. Qualification of the other channels is not
implied by pure termination. -/
theorem complete {m q x plan r b} (source : Admitted (meaning m) q x plan b.build r)
    (prior : Fidelity (meaning m) q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (time : Header.Eligible q x.block) (available : Available m q x plan r b) :
    ∃ out : Ready q, validateM b q = .ok out ∧ out.after = x.after q.before := by
  obtain ⟨out,_,staged,post⟩ := scoped_complete (b := backend b) source prior initialS
    (initial_root m) time available.realizes
  exact ⟨out,staged,post⟩

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

-- Opt in to the legacy Action verifier and historical setup proofs together.
import Zcash.Runtime.Historical.MonetaryPublication
import Zcash.Runtime.Historical.WorkerServed
import Zcash.Runtime.Historical.WorkerLocalExecution
import Zcash.Chain.Historical.SproutSelectedCircuit

namespace Zcash.Chain.Historical.Monetary

open Branch Selection Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical JoinSplitPlan

/-- The remaining Sprout knowledge assumption is restricted to *fresh*
proofs of this returned publication. Inherited openings remain fixed. -/
def ReplaySproutKnowledge (p : Interpreters) (c : CertifiedCircuit)
    (book : Book) (key : Ticket) (result : Result) : Prop :=
  ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
    ReplayScope book key result call.edge → call.row.Knowledge c.key c.artifact

/-- Specialize the existing returned worker theorem without changing its
choice of opening family, tree provider, signing adapter or receipt schedule. -/
theorem ReplaySproutKnowledge.extract {p c book key result}
    (h : ReplaySproutKnowledge p c book key result) :
    ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) (selectedCircuit c.artifact) call := by
  intro i j call reached
  obtain ⟨extract, correspondence⟩ := call.certifiedMeaning c (h call reached)
  exact ⟨extract, correspondence⟩

/-- Use the circuit of the offline result on the actual fresh local-proof
route. This leaves the incumbent assignment family and all opening laws to
the publication theorem; it does not rerun setup or ask for another circuit. -/
theorem ReplaySproutKnowledge.route {p providers realize limit book key result native sha512 c}
    (h : ReplaySproutKnowledge p c book key result)
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (trees : providers.localSprout = true)
    (ownsProof : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (replayBackend providers realize b))
    (hash : p.blake = Zcash.Primitives.Blake2b256.hash)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (signature : ReplaySproutSignature p sha512 book key result) :
    SproutReplayRoute p providers.script native (selectedCircuit c.artifact) sha512 book key result :=
  localGroth16SproutReplayRoute laws trees ownsProof hash ran success domain signature h.extract

end Zcash.Chain.Historical.Monetary

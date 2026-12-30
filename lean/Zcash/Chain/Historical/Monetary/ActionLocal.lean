import Zcash.Chain.Historical.Monetary.Action
import Zcash.Chain.Historical.Ironwood.LocalInstalled

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Primitives.Ironwood.Deployment
open Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Orchard.Historical (Bundle)
open Zcash.Chain.Historical.Ironwood
open ActionAuthorization

/-- Normalize the exact installed local opening, not an alleged verifier
receipt. The concrete proof row and original signature result were used by
`openFinishedAuthorizedBundle` before this projection. -/
theorem actionOpened_of_local {edge : Branch.Edge} {site : LocalSite edge.result}
    {f : Family (input site.source site.plan)} {p : Primitives} {rows : List AuxiliaryInputs}
    {tx : Transaction} {bundle : Bundle} {alg : Algorithms}
    (opened : LocalOpened edge.before edge.source.raw edge.source.receivedAt site alg f p rows tx bundle) :
    ActionOpened Zcash.Primitives.Pallas.group p Blake2b256.hash edge site.source.pool site.source.job.txIndex
      tx bundle site.source site.plan rows := by
  have balance := opened.net.publicBalance
  simp only [opened.present, Zcash.Pools.Orchard.Historical.balance] at balance
  exact ⟨opened.atTx, opened.present, rfl, rfl, opened.original, opened.inputs,
    site.postNu63.symm ▸ opened.extracted.ordered, balance⟩

end Zcash.Chain.Historical.Monetary

module

public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Validation.Historical.TransparentValue

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical (balance)

/-- Read the original coinbase claim from its signed public fields. The first
transaction is the coinbase in every admitted block. -/
def claimedValue (block : Block) : Int :=
  match block.transactions with
  | [] => 0
  | coinbase :: _ => (coinbase.outputs.map Output.value).sum - coinbase.saplingBalance -
      balance coinbase.orchard - balance coinbase.ironwood

/-- Permitted underclaim in the original block. Syntactically excluded
transparent outputs are *claimed* and do not enter this amount as a loss. -/
def claimLoss (e : Edge) : Int :=
  let consensus := e.before.profile.consensus
  let height := e.before.height + 1
  let subsidy := sourceTotalBlockSubsidy consensus height e.before.nsmValueBalance
  subsidy + sourceMinerFees consensus height e.result.prepared.feeTotal -
    claimedValue e.result.commitments.projection.block - sourceDeferredNetChange consensus height subsidy

/-- Skip totals follow serialized transaction/coinbase occurrences; the
current contents of the UTXO table play no role in this computation. -/
def skippedTransactionsValue : List Transaction → Int
  | [] => 0
  | tx :: txs => skippedOutputsValue tx.outputs + skippedTransactionsValue txs

def skippedOutputValue (block : Block) : Int := skippedTransactionsValue block.transactions

end Zcash.Chain.Historical.Monetary

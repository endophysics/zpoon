module

public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Validation.Historical.ConcreteBlakeExec

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalFinish

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Validation.Historical
open Zcash.Primitives.Historical (Receipt)

/-- The selected BLAKE and tree interpretations are fixed on the whole path.
This is the deterministic checked finish reference, not an IO availability claim. -/
def model (m : Meaning) (mode : MixedBlockValidation.ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Except MixedBlockValidation.Error MixedBlockValidation.Accepted :=
  MixedBlockValidation.finishForM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
    (NoteTreeStaged.idealExchange m.sinsemilla) (SaplingTreeStaged.idealExchange m.pedersen)
    job noteJob scope rows none

end Zcash.Runtime.NU8Capacity.HistoricalFinish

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
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (sprout : Option (MixedBlockValidation.SproutReady scope) := none) :
    Except MixedBlockValidation.Error MixedBlockValidation.Accepted :=
  MixedBlockValidation.finishForM (m := Id) mode ConcreteBlake.exchange ConcreteBlake.historyExchange
    (NoteTreeStaged.idealExchange m.sinsemilla) (SaplingTreeStaged.idealExchange m.pedersen)
    job noteJob scope rows sprout

/-- The selected Sprout construction is a consensus coordinate. Even an
empty append can serialize differently from the locally retained cache. -/
def sproutFor (selected : Bool) (scope : MixedBlockValidation.Prepared) :
    Except MixedBlockValidation.Error (Option (MixedBlockValidation.SproutReady scope)) :=
  if selected then some <$> MixedBlockValidation.prepareSprout scope else .ok none

end Zcash.Runtime.NU8Capacity.HistoricalFinish

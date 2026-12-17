module

public import Zcash.Transaction.Exec

@[expose] public section

/- The isolated mutation build replaces this file. Its only public definition
   keeps mutation sources out of the accepted proof closure. -/
namespace Tests.Controls.LayoutHook

def checkCoinbaseLayout : Zcash.Transaction.BlockView → Zcash.Transaction.LayoutResult :=
  Zcash.Transaction.checkCoinbaseLayout

end Tests.Controls.LayoutHook

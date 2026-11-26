import Tests.Controls.LayoutHook
import Zcash.Runtime.FileWorker

/-- Explicit native-only executable root for isolated semantic mutant builds. -/
def main (args : List String) : IO Unit :=
  Zcash.Runtime.FileWorker.mainWith Tests.Controls.LayoutHook.checkCoinbaseLayout args

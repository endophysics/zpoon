module

public import Zcash.Runtime.Historical.LocalSourceTrees
public import Zcash.Runtime.Historical.WorkerCompletionSource

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical

/-- Internal writer data agree exactly with Sprout's local compatibility
boundary, while installation restores the original cache and trace bytes. -/
theorem treeSproutAgreement {scope} (tree : LocalTrees.Result scope) (native : Completion)
    (writer : native.sprout = tree.sproutWriter) (trace : native.trace = tree.sprout.nativeTrace) :
    WorkerCompletion.SproutAgreement (some tree.sproutReady) native
      { native with sprout := tree.sprout.current, trace := tree.sprout.trace } :=
  ⟨tree.sproutWriterEq.trans (congrArg some writer.symm), trace, rfl⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource

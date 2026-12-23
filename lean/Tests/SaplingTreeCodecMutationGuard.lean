module

import Lean
import Zcash.Pools.Sapling.NoteTree.CodecSpec

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Zcash.Accounting.Amount
import all Zcash.Encoding.Fields.LittleEndian
import all Zcash.Encoding.Fields.Spec
import all Zcash.Pools.Orchard.Historical
import all Zcash.Pools.Orchard.NoteTree.Spec
import all Zcash.Pools.Orchard.Statement.Spec
import all Zcash.Pools.Sapling.NoteTree.CodecSpec
import all Zcash.Pools.Sapling.NoteTree.Spec
import all Zcash.Pools.Sapling.Statement.Spec
import all Zcash.Primitives.Blake2b
import all Zcash.Primitives.Blake2b256.Spec
import all Zcash.Types
-- END generated private audit imports

open Lean Elab Command
open Zcash.Pools.Sapling.NoteTree.Codec

/- The selected source grammar has exactly the absent-tag-zero and
present-tag-one constructors. An extra alternative weakens that grammar. -/
run_cmd do
  let some (.inductInfo info) := (← getEnv).find? ``OptionBytes
    | throwError "codec option source is not an inductive relation"
  unless info.ctors == [``OptionBytes.absent, ``OptionBytes.present] do
    throwError "codec option grammar admits an extra tag alternative"
  IO.println "codec option grammar: absent and present only"

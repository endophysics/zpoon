module

import Zcash.Runtime.NU8LocalSaplingPublication
import all Zcash.Validation.Historical.SaplingTreeStaged

/-! Private controls for the configured Sapling exchange, not a public client. -/

section OffPath

open Zcash.Runtime
open Zcash.Validation.Historical SaplingTreeStaged
open Zcash.Pools.Sapling.NoteTree (Node uncommitted)

/-- Change only the append path; every required reply still echoes the request. -/
private def changeAppend [Monad m]
    (send : SaplingTreeStaged.Request → m (Except Error (List Reply))) (replacement : Node) :
    SaplingTreeStaged.Request → m (Except Error (List Reply)) := fun req =>
  match req.call.role with
  | .append _ => pure (.ok [⟨req,replacement⟩])
  | _ => send req

private def singleRound (site : Site) : Program Node :=
  .call {role := site, level := ⟨0,by decide⟩, left := uncommitted, right := uncommitted} .done

-- Identical on the reached parent round, but a separately supplied append
-- can accept a different node. Association alone cannot separate the two.
example (context : Context) (fits : context.job < 2 ^ 64) (original replacement : Node)
    (different : replacement ≠ original) :
    let send : SaplingTreeStaged.Request → Except Error (List Reply) := fun req => .ok [⟨req,original⟩]
    let changed := changeAppend (m := Id) send replacement
    run (m := Id) changed context (singleRound (.parent 0)) = .ok original ∧
    run (m := Id) send context (singleRound (.append 0)) = .ok original ∧
    run (m := Id) changed context (singleRound (.append 0)) = .ok replacement ∧
    ¬ ∃ node, run (m := Id) changed context (singleRound (.append 0)) = .ok node ∧
      run (m := Id) send context (singleRound (.append 0)) = .ok node := by
  obtain ⟨fuel,positive⟩ : ∃ f, maxRounds = f + 1 := ⟨maxRounds - 1,by decide⟩
  have position : 0 < Zcash.Pools.Orchard.NoteTree.capacity Zcash.Pools.Sapling.NoteTree.depth := by decide
  simp [run,positive,TreeRounds.run,resolve,checkRequest,checkReply,singleRound,
    changeAppend,Site.position,fits,position,pure,bind,Except.bind,-Nat.reducePow]
  exact fun _ first second => different ((Except.ok.inj first).trans (Except.ok.inj second).symm)

-- Even if the worker's reached path is unaffected, a modified exchange
-- behind the same configuration and log cannot be its readback.
example {p session keys q out} (a : NU8LocalSapling.Entered p session keys q out)
    (probe : SaplingTreeStaged.Request) (pos : Nat) (append : probe.call.role = .append pos) (replacement : Node)
    (different : (pure (.ok [⟨probe,replacement⟩]) : IO _) ≠ a.backend.sapling probe) :
    ¬ ∃ b : NU8LocalSapling.Entered p session keys q out,
      b.saplingLog = a.saplingLog ∧ b.backend.sapling = changeAppend a.backend.sapling replacement := by
  rintro ⟨b,log,changed⟩
  have same : b.backend.sapling = a.backend.sapling := b.sapling.trans (log ▸ a.sapling.symm)
  apply different
  simpa only [changeAppend,append] using congrFun (changed.symm.trans same) probe

end OffPath

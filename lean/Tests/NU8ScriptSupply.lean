module

import all Zcash.Runtime.NU8ScriptSupply
import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8OldScript
import all Zcash.Runtime.NU8Compact
import all Zcash.Runtime.NU8Framing

open Zcash.Experimental.NU8 Acceptance Authorization Zcash.Runtime NU8AttemptCapacity NU8ScriptSupply
open NU8ParallelScriptOwnership (LocalTask positive)

/-- The selected old quota is a byte debit, including when a single byte is
missing. Zero is not confused with an insufficient positive quota. -/
example (old : OldScript.Transcript) (nontrivial : 1 < oldNeed old) :
    let rows := old.records.map fun r => NU8OldScript.observation r.events
    NU8Framing.retained 0 0 rows = some (oldNeed old) ∧
      NU8Framing.retained (oldNeed old) 0 rows = some (oldNeed old) ∧
      NU8Framing.retained (oldNeed old - 1) 0 rows = none := by
  have short : ¬(oldNeed old - 1 = 0 ∨ oldNeed old ≤ oldNeed old - 1) := by omega
  simp [oldQuota_exact,short]

/-- Check the production parallel fold where the second successful reply
does not fit, followed by the same input at its exact old quota. -/
example (binding : Authorization.Legacy.Binding) :
    let first : OldScript.Record := ⟨0,0,[]⟩
    let second : OldScript.Record := ⟨0,1,[]⟩
    let old : OldScript.Transcript := ⟨binding,[first,second]⟩
    let observe (r : OldScript.Record) := NU8OldScript.observation r.events
    let outcomes := [positive observe first,positive observe second]
    NU8ParallelVM.oldPrefix binding (oldNeed old - 1) outcomes =
      .error (.oldResource "script resource: old-script transcript limit") ∧
    NU8ParallelVM.oldPrefix binding (oldNeed old) outcomes = .ok old := by
  dsimp only
  have measured : NU8ScriptSupply.bytes (.arr #[]) = 2 := by
    simp [NU8ScriptSupply.bytes,NU8Compact.render,NU8Compact.depthLimit,NU8Compact.supported,
      NU8Compact.core,NU8Compact.join] <;> decide
  change (NU8Compact.render (.arr #[])).utf8ByteSize = 2 at measured
  constructor <;> simp [NU8ParallelVM.oldPrefix,NU8ParallelVM.retainedPrefix,NU8ParallelVM.retain,
    positive,NU8Framing.debit,oldNeed,NU8ScriptSupply.bytes,NU8OldScript.observation,measured,Except.map]

/-- The exact reached cap and original context determine the typed replies
and the readback guard, without taking whole-collector success as a law. -/
example {live a p check session c plan r entry coins pool cap s}
    (inputs : Inputs live a p check session c plan r entry coins) (started : live entry)
    (frames : Contexts (collectorId session c) (collectorOrigin session c) c.prepared r)
    (reached : ScriptsAt a p session c plan entry pool coins cap s) (healthy : live s) :
    ∃ scripts t, a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap s =
      .ok (.ok scripts) t ∧ scripts.answers = r.scripts ∧ scripts.old = r.old ∧ live t ∧
        Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true := by
  let supply := inputs.supplied started frames
  obtain ⟨_,t,ran,rfl,ready⟩ := supply.scriptDelivery pool cap s reached healthy
  exact ⟨supply.scripts,t,ran,supply.scriptRows.1,supply.scriptRows.2,ready,supply.scriptReadback⟩

/-- Both issued singleton callbacks derive their rows from the same supported
old input. Spending one byte less refuses the prefix, not the VM; a healthy
next run retains the exact row at the original session's source binding. -/
example {live id origin prepared r path profile pool j row prim s} {binding : Legacy.Binding}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok [j])
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (scope : binding = Legacy.binding prepared.flight.context.profile prepared.request)
    (width : 0 < pool.plan.owner.limits.workers) (hs : live s)
    (nontrivial : 1 < oldNeed ⟨binding,[row]⟩)
    (services : ∀ cap, cap = oldNeed ⟨binding,[row]⟩ - 1 ∨ cap = oldNeed ⟨binding,[row]⟩ →
      ∃ (wave : Wave live pool "old" [j] oldPosition
          (fun j => NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) cap)
        (owner : LocalTask path profile (wave.ready j)),
        ∀ backend observed, owner.Opened backend observed → ∀ i e, row.events[i]? = some e →
          FramedPrimitive (owner.owned backend observed) backend
            (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e) :
    let old : OldScript.Transcript := ⟨binding,[row]⟩
    let need := oldNeed old
    let launch := fun cap => NU8ParallelPool.run pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldTask path origin prepared.request.parameters.job j profile) cap
    ∃ w t first retry,
      launch (need - 1) s = .ok (.ok first) w ∧ launch need w = .ok (.ok retry) t ∧
      NU8ParallelVM.oldPrefix (Legacy.binding prepared.flight.context.profile prepared.request) (need - 1) first =
        .error (.oldResource "script resource: old-script transcript limit") ∧
      NU8ParallelVM.oldPrefix (Legacy.binding prepared.flight.context.profile prepared.request) need retry = .ok old ∧
      live t := by
  let need := oldNeed ⟨binding,[row]⟩
  obtain ⟨first,owner,turn⟩ := services (need - 1) (.inl rfl)
  obtain ⟨_,w,ran,rfl,hw⟩ := old_singleton ctx planned source first owner turn width hs
  obtain ⟨retry,owner,turn⟩ := services need (.inr rfl)
  obtain ⟨_,t,again,rfl,ht⟩ := old_singleton ctx planned source retry owner turn width hw
  change 1 < need at nontrivial
  have short : ¬(need - 1 = 0 ∨ need ≤ need - 1) := by omega
  have full : need = 0 ∨ need ≤ need := .inr (Nat.le_refl _)
  refine ⟨w,t,_,_,ran,again,?_,?_,ht⟩
  · rw [← scope,old_singleton_prefix]
    split
    · rename_i h
      exact (short h).elim
    · rfl
  · rw [← scope,old_singleton_prefix]
    split
    · rfl
    · rename_i h
      exact (h full).elim

#print axioms NU8ScriptSupply.Inputs.supplied
#print axioms NU8ScriptSupply.BatchInputs.delivery
#print axioms NU8ScriptSupply.old_singleton
#print axioms NU8ScriptSupply.old_singleton_prefix

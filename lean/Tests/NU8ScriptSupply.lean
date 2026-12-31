module

import all Zcash.Runtime.NU8ScriptSupply
import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8OldScript
import all Zcash.Runtime.NU8Compact
import all Zcash.Runtime.NU8Framing

open Zcash.Experimental.NU8 Acceptance Zcash.Runtime NU8AttemptCapacity NU8ScriptSupply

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
  constructor <;> simp [NU8ParallelVM.oldPrefix,NU8ParallelVM.retainedPrefix,NU8ParallelVM.retain,
    positive,NU8Framing.debit,oldNeed,NU8OldScript.observation,measured,Except.map]

/-- The exact reached cap and original context determine the typed replies
and the readback guard, without taking whole-collector success as a law. -/
example {live a p check session c plan r entry coins pool cap s}
    (inputs : Inputs live a p check session c plan r entry coins) (started : live entry)
    (reached : ScriptsAt a p session c plan entry pool coins cap s) (healthy : live s) :
    ∃ scripts t, a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap s =
      .ok (.ok scripts) t ∧ scripts.answers = r.scripts ∧ scripts.old = r.old ∧ live t ∧
        Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true := by
  let supply := inputs.supplied started
  obtain ⟨_,t,ran,rfl,ready⟩ := supply.scriptDelivery pool cap s reached healthy
  exact ⟨supply.scripts,t,ran,supply.scriptRows.1,supply.scriptRows.2,ready,supply.scriptReadback⟩

#print axioms NU8ScriptSupply.Inputs.supplied
#print axioms NU8ScriptSupply.oldQuota_exact

module

import Zcash.Runtime.NU8LocalSaplingOwner

open Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime NU8LocalSapling

private theorem exact_site {q out plan rows i j} (used : @SaplingLocal.Used q out plan rows)
    (owners : ∀ e ∈ out.localSapling, e.owner.session = session)
    (jobAt : (MixedShielded.jobs plan)[i]? = some j) (pool : j.pool = .sapling) :
    ∃ e, rows[i]? = some (.localSapling e) ∧ e ∈ out.localSapling ∧
      e.owner = LocalSaplingCheck.owner session plan.prepared i ∧
      LocalSaplingCheck.select j = .ok (some e.site) := by
  obtain ⟨e,row,kept,owner,site⟩ := used.at jobAt pool
  exact ⟨e,row,kept,by simpa only [owners e kept] using owner,site⟩

example {p session h q out keys plan rows i j} (a : NU8BatchPublication.BatchReadback p session h q out)
    (mode : p.localSapling = some keys) (used : SaplingLocal.Used out plan rows)
    (jobAt : (MixedShielded.jobs plan)[i]? = some j) (pool : j.pool = .sapling) :
    ∃ e, rows[i]? = some (.localSapling e) ∧ e ∈ out.localSapling ∧
      e.owner = LocalSaplingCheck.owner session plan.prepared i ∧
      LocalSaplingCheck.select j = .ok (some e.site) :=
  exact_site used (batch_owners a mode) jobAt pool

-- Only the session changes. The shared site check still passes, but neither
-- specialized consumer can certify a result containing it for this session.
example {p session h q out keys plan rows i j} (a : Entered p session keys q out)
    (mode : p.localSapling = some keys) (used : SaplingLocal.Used out plan rows)
    (jobAt : (MixedShielded.jobs plan)[i]? = some j) (pool : j.pool = .sapling) :
    ∃ e, rows[i]? = some (.localSapling e) ∧ e ∈ out.localSapling ∧
      e.owner = LocalSaplingCheck.owner session plan.prepared i ∧
      let foreign := {e with owner := {e.owner with session := session + 1}}
      MixedShielded.owned plan.prepared i j (some foreign) = true ∧
      ∀ bad : Ready q, foreign ∈ bad.localSapling →
        ¬ Nonempty (Entered p session keys q bad) ∧
        ¬ Nonempty (NU8BatchPublication.BatchReadback p session h q bad) := by
  obtain ⟨e,row,kept,owner,site⟩ := exact_site used (ordinary_owners a) jobAt pool
  refine ⟨e,row,kept,owner,?_,?_⟩
  · simp [MixedShielded.owned,LocalSaplingCheck.Evidence.associated,site,owner,LocalSaplingCheck.owner]
  · intro bad seen
    have different : session + 1 ≠ session := Nat.succ_ne_self _
    constructor
    · rintro ⟨ordinary⟩
      exact different (ordinary_owners ordinary _ seen)
    · rintro ⟨batch⟩
      exact different (batch_owners batch mode _ seen)

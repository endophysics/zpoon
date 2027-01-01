module

import Zcash.Runtime.NU8StrictAdapters

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime NU8StrictAdapters NU8StrictVerdicts

/-- The selected collector is obtained by the public configuration lemma.
The client does not supply a collection/validation comparison as a premise. -/
example {audit normal : NU8BatchPublication.Configuration} {p h session ref q past s o t u a b}
    (nativeSapling : p.localSapling = none)
    (shared : SharedIO (audit.backend p session h).ordinary (selectedBackend normal p session h ref) q past)
    (primitives : PreparedSelected audit p h session normal.log (configuredObservers normal p)
      (selectedBackend normal p session h ref) q past s o)
    (frame : CollectorFrame (audit.backend p session h)
      (selectedCollect p session normal.log (configuredObservers normal p) (NU8RedPallas.observe ref)) past)
    (start : past s o)
    (auditRun : validateBatchM (audit.backend p session h) q s = .ok (.ok a) t)
    (normalRun : validateM (selectedBackend normal p session h ref) q o = .ok (.ok b) u) :
    a.after = b.after :=
  (validateIO_strict_selected nativeSapling (configured_selected nativeSapling) shared primitives frame start auditRun normalRun).state_eq

private def localWorkers (p : NU8Acceptance.Providers) : NU8Acceptance.Providers :=
  { p with workers := some 2, localRedJubjub := true, localSinsemilla := true, localSapling := none }

/-- An eligible negative can be reported by the audit wire as an authorization
error and by the local-signature join as an input error. In the parallel
local-RedJubjub and local-Sinsemilla combination, these are distinct retained
diagnostics, not a byte-for-byte result equality or a provider refusal. -/
example {audit normal : NU8BatchPublication.Configuration} {p h session ref q past s o t u ordinal}
    (shared : SharedIO (audit.backend (localWorkers p) session h).ordinary
      (selectedBackend normal (localWorkers p) session h ref) q past)
    (primitives : PreparedSelected audit (localWorkers p) h session normal.log (configuredObservers normal (localWorkers p))
      (selectedBackend normal (localWorkers p) session h ref) q past s o)
    (frame : CollectorFrame (audit.backend (localWorkers p) session h)
      (selectedCollect (localWorkers p) session normal.log (configuredObservers normal (localWorkers p))
        (NU8RedPallas.observe ref)) past)
    (start : past s o)
    (auditRun : validateBatchM (audit.backend (localWorkers p) session h) q s =
      .ok (.error (.rejected (.shieldedAuthorization ordinal))) t)
    (normalRun : validateM (selectedBackend normal (localWorkers p) session h ref) q o =
      .ok (.error (.rejected .shieldedInput)) u) :
    ValidationVerdict (validateBatchM (audit.backend (localWorkers p) session h) q)
      (validateM (selectedBackend normal (localWorkers p) session h ref) q) s o t u
      (.error (.rejected (.shieldedAuthorization ordinal))) (.error (.rejected .shieldedInput)) ∧
    verdict (.rejected (.shieldedAuthorization ordinal)) ≠ verdict (.rejected .shieldedInput) :=
  ⟨validateIO_strict_selected rfl (configured_selected rfl) shared primitives frame start auditRun normalRun, by simp [verdict]⟩

#print axioms Zcash.Runtime.NU8StrictAdapters.selected_collectors
#print axioms Zcash.Runtime.NU8StrictAdapters.validateIO_strict_selected

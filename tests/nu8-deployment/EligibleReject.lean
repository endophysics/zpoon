module
import all Zcash.Experimental.NU8.Acceptance.Ready

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

-- A semantic discriminator for the staged mutation, conditional on reaching
-- the successful cheap-header branch. No source-admissibility is assumed here.
example (b : Backend Id) (q : Scope) (c : Economics.Candidate) (w : Work)
    (domain : Supported q) (prepared : Economics.staged b.send q = .ok c)
    (opened : beginWithHeader q c (Header.checkM (m := Id) b.header q c.prepared.block) = .ok w) :
    validateM b q = .error (.rejected .payout) := by
  simp [validateM, validateWithM, admit, domain, prepared, opened, bind, pure]

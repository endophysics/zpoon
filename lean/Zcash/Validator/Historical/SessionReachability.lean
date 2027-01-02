import Zcash.Validator.Historical.Session

namespace Zcash.Validator.Historical.Proofs.Session

/-- The only persistent premise is tied to the immutable root. An unopened
session has no root; neither does a disposed owner. -/
def Owner.Founded : Owner → Prop
  | .live root _ _ | .cut root _ _ => Proofs.Founded root
  | _ => True

/-- At every live or suspended owner the active and all retained parents are
interpreted, including tips which were not selected for publication. -/
def Owner.Interpreted : Owner → Prop
  | .live _ _ i | .cut _ _ i => RegistryRead i
  | _ => True

theorem Owns.interpreted {memory sdk owner s} (owned : Owns memory sdk owner s)
    (initial : owner.Founded) : owner.Interpreted := by
  cases owner with
  | live => exact LiveAt.registryRead owned initial
  | cut => exact CutAt.registryRead owned initial
  | _ => exact True.intro

/-- Genesis creates the root certificate from the source opening and the
actual opened state. Every other command preserves that root, transfers it
to the new owner, or releases it. This includes all refusal and denial arms. -/
theorem Supply.founded {memory sdk owner s α} {command : IO (Except Error α)} {effect out next t}
    (supply : Supply memory sdk s owner command effect) (initial : owner.Founded)
    (result : effect out next t) : next.Founded := by
  cases supply with
  | openGenesis_complete source =>
    obtain ⟨_,_,_,_,_,_,_,genesis,_,_,_,_,_,rfl,_⟩ := result
    exact founded_of_opening source genesis
  | _ =>
    -- All the remaining effects locate their successor by a concrete owner equality.
    repeat' first | (subst next; first | exact initial | exact True.intro)
                  | obtain ⟨_,result⟩ := result

/-- Apply to any finite prefix, including one ending between checkpoint and
reopen. The caller does not have to supply a parent certificate at a bind. -/
theorem Trace.interpretation {memory sdk owner s β} {program : IO β} {a final t}
    (trace : Trace memory sdk owner s program a final t) (initial : owner.Founded) :
    final.Founded ∧ final.Interpreted := by
  induction trace with
  | done owned => exact ⟨initial, owned.interpreted initial⟩
  | step _ supply _ result _ ih => exact ih (supply.founded initial result)

end Zcash.Validator.Historical.Proofs.Session

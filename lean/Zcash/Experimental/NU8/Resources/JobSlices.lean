module

public import Zcash.Experimental.NU8.Resources.Collector

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.JobSlices
open Authorization Zcash.Transaction.V7 Zcash.Transaction.Digest.V7

/-- Constructing the job list is eager, even when the first event aborts.
Select the envelope from original sites before zipping with the resolved
coins or signatures; a short vector cannot increase the slice volume. -/
def backing (site : Transparent.Site) : Nat := site.owner.envelope.cursor.bytes.size

theorem extract (site : Transparent.Site) :
    (site.record.scriptSig.extract site.owner.envelope.cursor.bytes).size ≤ backing site := by
  simp only [Zcash.Encoding.Fields.Span.extract,ByteArray.size_extract,backing]
  omega

private theorem zipped {α β γ : Type} (make : Transparent.Site → α → β → γ) (len : γ → Nat)
    (one : ∀ site c m, len (make site c m) ≤ backing site)
    (sites : List Transparent.Site) (pairs : List (α × β)) :
    (((sites.zip pairs).map fun (s,c,m) => make s c m).map len).sum ≤ (sites.map backing).sum := by
  induction sites generalizing pairs with
  | nil => simp
  | cons s ss ih =>
    cases pairs with
    | nil => simp
    | cons cm rest =>
      obtain ⟨c,m⟩ := cm
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (one s c m) (ih rest)

def sites (r : Coins.Resolved) (pq : Bool) : List Transparent.Site :=
  match r.frame.body with
  | .old _ => []
  | .modern v _ => match v.transparent with
    | none => []
    | some t => if pq then Transparent.sites t .pq else Transparent.sites t .legacy

private theorem legacy (r : Coins.Resolved) (s : Option Computed) :
    ((Legacy.jobsFor r s).map (·.unlock.size)).sum ≤ ((sites r false).map backing).sum := by
  unfold Legacy.jobsFor sites
  cases r.frame.body with
  | old => simp
  | modern v roots =>
    cases s with
    | none => simp
    | some signed =>
      cases h : v.transparent with
      | none => simp [h]
      | some t =>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact zipped (Legacy.job r.frame.request.ordinal t) (fun j => j.unlock.size)
          (fun site _ _ => extract site) _ _

private theorem pq (r : Coins.Resolved) (s : Option Computed) :
    ((PQ.jobsFor r s).map (·.script.size)).sum ≤ ((sites r true).map backing).sum := by
  unfold PQ.jobsFor sites
  cases r.frame.body with
  | old => simp
  | modern v roots =>
    cases s with
    | none => simp
    | some signed =>
      cases h : v.transparent with
      | none => simp [h]
      | some t =>
        simp only [h, ↓reduceIte]
        exact zipped (PQ.job r.frame.request.ordinal t) (fun j => j.script.size)
          (fun site _ _ => extract site) _ _

def budget (pq : Bool) (out : Coins.Proposal) :=
  (out.rows.map fun r => ((sites r pq).map backing).sum).sum

private theorem rows {α : Type} (jobs : Coins.Resolved → Option Computed → List α) (len : α → Nat)
    (flag : Bool) (one : ∀ r s, ((jobs r s).map len).sum ≤ ((sites r flag).map backing).sum)
    (rs : List Coins.Resolved) (ss : List (Option Computed)) :
    ((((rs.zip ss).map fun (r,s) => jobs r s).flatten).map len).sum ≤
      (rs.map fun r => ((sites r flag).map backing).sum).sum := by
  induction rs generalizing ss with
  | nil => simp
  | cons r rs ih =>
    cases ss with
    | nil => simp
    | cons s ss =>
      simp only [List.zip_cons_cons,List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons]
      exact Nat.add_le_add (one r s) (ih ss)

theorem legacy_bound (out : Coins.Proposal) :
    ((Legacy.jobs out).map (·.unlock.size)).sum ≤ budget false out :=
  rows Legacy.jobsFor (fun j => j.unlock.size) false legacy out.rows out.signatures

theorem pq_bound (out : Coins.Proposal) :
    ((PQ.jobs out).map (·.script.size)).sum ≤ budget true out :=
  rows PQ.jobsFor (fun j => j.script.size) true pq out.rows out.signatures

end Zcash.Experimental.NU8.Resources.JobSlices

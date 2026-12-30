module

public import Zcash.Experimental.NU8.Acceptance.SourceArguments
public import Zcash.Experimental.NU8.Acceptance.SourceRecovery

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open SourceArguments AuthorizationProgress
open MixedShielded (Job jobs Verified NativeMeaning NativeFoldMeaning NativeEncodingMeaning)

/-- Source representations and true primitive propositions, demanded only at
jobs of the derived inventory. The key fold depends on the raw commitments
and the key, never the receipt list. No provider or verdict is quantified. -/
def PrimitiveSource (m : Meaning) (j : Job) : Prop :=
  ∃ k cs, Layout j k cs ∧ j.KeyFold m.group k ∧ j.EphemeralMeaning ∧
    ∀ c ∈ cs, m.shielded.meaning j c

def ShieldedSource (m : Meaning) (p : Policy.Prepared) (rows : List MixedShielded.Row) : Prop :=
  ∀ j ∈ jobs ⟨p,rows⟩, PrimitiveSource m j

private def AtJob (m : Meaning) (j : Job) (e : MixedShielded.Evidence) : Prop :=
  TruthfulReceipt m.shielded.meaning j e ∧ j.BindingFold m.group e ∧ j.EphemeralMeaning ∧
    (∀ r ∈ e.receipts, m.shielded.meaning j r.call) ∧ e.local? = none ∧ e.action? = none

private theorem realizeJobs {m : Meaning} (js : List Job) (s : ∀ j ∈ js, PrimitiveSource m j) :
    ∃ es : List MixedShielded.Evidence, Verified m.shielded.meaning js es ∧
      ∀ (i : Nat) j e, js[i]? = some j → es[i]? = some e → AtJob m j e := by
  induction js with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons j js ih =>
    obtain ⟨k,cs,args,fold,ephemeral,valid⟩ := s j (by simp)
    obtain ⟨es,verified,atTail⟩ := ih (fun job mem => s job (List.mem_cons_of_mem _ mem))
    let e : MixedShielded.Evidence := .mk k (render cs)
    have all : ∀ r ∈ e.receipts, m.shielded.meaning j r.call := by
      intro r member
      obtain ⟨c,mem,rfl⟩ := List.mem_map.mp member
      exact valid c mem
    refine ⟨e :: es, .cons args.readback all verified, ?_⟩
    intro i job answer atJob atAnswer
    cases i with
    | succ i => exact atTail i job answer (by simpa using atJob) (by simpa using atAnswer)
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atJob atAnswer
      subst job answer
      refine ⟨?_, ?_, ephemeral, all, rfl, rfl⟩
      · intro r mem
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
        exact ⟨fun _ => valid c hc, fun _ => rfl⟩
      · exact fold

theorem ShieldedSource.realize {m p rows} (s : ShieldedSource m p rows) :
    ∃ es : List MixedShielded.Evidence, Verified m.shielded.meaning (jobs ⟨p,rows⟩) es ∧
      MixedShielded.Addresses ⟨p,rows⟩ es ∧
      MixedShielded.actionOwners p none MixedShielded.Evidence.action? 0 (jobs ⟨p,rows⟩) es = true ∧
      (∀ (i : Nat) j e, (jobs ⟨p,rows⟩)[i]? = some j → es[i]? = some e →
        TruthfulReceipt m.shielded.meaning j e) ∧
      NativeMeaning m.shielded.meaning (jobs ⟨p,rows⟩) es ∧
      NativeFoldMeaning m.group (jobs ⟨p,rows⟩) es ∧ NativeEncodingMeaning (jobs ⟨p,rows⟩) es := by
  obtain ⟨es, verified, h⟩ := realizeJobs (m := m) (jobs ⟨p,rows⟩) s
  refine ⟨es, verified, ?_, MixedShielded.actionOwners_complete ?_, fun i j e a b => (h i j e a b).1,
    fun i j e a b r mem _ => (h i j e a b).2.2.2.1 r mem,
    fun i j e a b => (h i j e a b).2.1, fun i j e a b _ _ => (h i j e a b).2.2.1⟩
  · intro i j a atJob atEvidence
    have wrong := (h i j (.localSapling a) atJob atEvidence).2.2.2.2.1
    contradiction
  · intro i j e atJob atEvidence
    rw [(h i j e atJob atEvidence).2.2.2.2.2]
    rfl

end Zcash.Experimental.NU8.Acceptance

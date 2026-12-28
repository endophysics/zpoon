module

public import Zcash.Validation.Historical.ScriptLocal
public import Zcash.Validation.Historical.ScriptHashesProofs
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptLocal

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open ScriptExecution

/-- Exactly the reached calls on either side of the digest schedule. -/
def OnRows (p : VM.Event → Prop) (receipts : List Receipt) : Prop :=
  ∀ r ∈ receipts, ∀ t, r.scriptExecution = some t → ∀ row ∈ t.inputs,
    (∀ e ∈ row.events, p e) ∧ ∀ e ∈ row.signing, p e

/-- Nothing about hashes is assumed in the hashes-only installation. -/
def ForeignVerify (verify : Verify) : VM.Event → Prop
  | .verify trial digest answer => answer = verify trial.candidate.key trial.der digest
  | _ => True

/-- In particular, no verification or standalone SHA assumption. -/
structure ForeignHashes where
  ripemd160 : ByteArray → { bytes : ByteArray // bytes.size = 20 }
  sha1 : ByteArray → { bytes : ByteArray // bytes.size = 20 }

def ForeignHashes.meaning (p : ForeignHashes) : VM.Primitives :=
  ScriptSha.primitives ⟨p.ripemd160, p.sha1, ScriptEcdsa.verify⟩

def ForeignHashes.required (p : ForeignHashes) : VM.Event → Prop
  | .hash _ .ripemd160 input output => output = (p.ripemd160 input).val
  | .hash _ .sha1 input output => output = (p.sha1 input).val
  | .hash _ .hash160 input output => output = (p.ripemd160 (Zcash.Primitives.Sha256.hash input).val).val
  | _ => True

private theorem realize {s : Profile} {p : VM.Primitives} {residual : VM.Event → Prop}
    {receipts : List Receipt} (enabled : s.enabled = true) (check : s.check receipts = true)
    (external : OnRows residual receipts)
    (meaning : ∀ e, s.eventCheck e = true → residual e → VM.Meaning p e) : Truthful p receipts := by
  simp only [Profile.check, enabled, Bool.not_true, Bool.false_or] at check
  intro r member t trace row present
  have rc : (match r.scriptExecution with
      | none => true
      | some u => u.inputs.all fun x => x.events.all s.eventCheck && x.signing.all s.eventCheck) = true :=
    List.all_eq_true.mp check r member
  rw [trace] at rc
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp rc row present)
  obtain ⟨ea,eb⟩ := external r member t trace row present
  exact ⟨fun e h => meaning e (List.all_eq_true.mp a e h) (ea e h),
    fun e h => meaning e (List.all_eq_true.mp b e h) (eb e h)⟩

theorem hashes_truth {verify : Verify} {receipts : List Receipt} (check : hashes.check receipts = true)
    (external : OnRows (ForeignVerify verify) receipts) : Truthful (ScriptHashes.primitives verify) receipts := by
  refine realize rfl check external ?_
  intro e good residual
  cases e with
  | attempt => trivial
  | verify => exact residual
  | hash site a input output => exact (ScriptHashes.hash_event_meaning_iff verify site a input output).mpr good

theorem ecdsa_truth {p : ForeignHashes} {receipts : List Receipt} (check : ecdsa.check receipts = true)
    (external : OnRows p.required receipts) : Truthful p.meaning receipts := by
  refine realize rfl check external ?_
  intro e good residual
  cases e with
  | attempt => trivial
  | verify trial digest result =>
    change (digest.size == 32 && result == ScriptEcdsa.verify trial.candidate.key trial.der digest) = true at good
    exact eq_of_beq ((Bool.and_eq_true ..).mp good).2
  | hash site a input output =>
    cases a <;> first | exact residual | exact eq_of_beq good

theorem combined_event {e : VM.Event} (good : combined.eventCheck e = true) : VM.Meaning primitives e := by
  cases e with
  | attempt => trivial
  | verify trial digest result =>
    change (digest.size == 32 && result == ScriptEcdsa.verify trial.candidate.key trial.der digest) = true at good
    exact eq_of_beq ((Bool.and_eq_true ..).mp good).2
  | hash site a input output =>
    exact (ScriptHashes.hash_event_meaning_iff ScriptEcdsa.verify site a input output).mpr good

theorem combined_truth {receipts : List Receipt} (check : combined.check receipts = true) :
    Truthful primitives receipts :=
  realize (residual := fun _ => True) rfl check (fun _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (fun _ good _ => combined_event good)

/-- Lift the check on actual input rows through both arms of `failedPrefix`.
A successful earlier transaction contributes its exact inspected rows;
the last transaction contributes only the rows accepted by failed replay. -/
private theorem prefix_truth {p projection prepared receipts} (truth : Truthful p receipts) :
    ∀ w ∈ failedPrefix projection prepared receipts,
      (∀ e ∈ w.events, VM.Meaning p e) ∧ ∀ e ∈ w.signing, VM.Meaning p e := by
  induction receipts with
  | nil => simp [failedPrefix]
  | cons r rs ih =>
    have tail := ih (fun q h => truth q (List.mem_cons_of_mem _ h))
    have rows {tx : ScriptDigest.TxView} {t} (trace : r.scriptExecution = some t)
        {w : ScriptExecution.Work} (mem : w ∈ t.inputs.map (ScriptExecution.workFor tx r.job)) :
        (∀ e ∈ w.events, VM.Meaning p e) ∧ ∀ e ∈ w.signing, VM.Meaning p e := by
      obtain ⟨row,present,rfl⟩ := List.mem_map.mp mem
      exact truth r (by simp) t trace row present
    intro w h
    rw [failedPrefix] at h
    cases inspected : inspect projection prepared r with
    | error err =>
      cases err <;> simp only [inspected] at h <;> try contradiction
      split at h <;> first | contradiction | exact rows (by assumption) h
    | ok inputs =>
      simp only [inspected, List.mem_append] at h
      rcases h with mem | later
      · unfold inspect at inspected
        split at inspected <;> repeat' first | contradiction | split at inspected
        all_goals cases inspected
        all_goals first | contradiction | exact rows (by assumption) mem
      · exact tail _ later

/-- An operational veto is not a Script failure. For an actual VM rejection,
recover the exact failed occurrence, including every negative trial. -/
theorem failed {hash projection prepared receipts}
    {exchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply}
    (batch : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful hash req (exchange req))
    (gate : combined.check receipts = true) {job txIndex input : Nat} {cause : VM.Failure}
    (rejected : checkM (m := Id) exchange job projection prepared receipts = .error (.script txIndex input cause))
    (original : ∀ r ∈ receipts, ∀ tx, selected projection prepared r.job = some tx → tx.Wire) :
    ∃ r ∈ receipts, ∃ t tx wire coin events signing,
      r.scriptExecution = some t ∧ selected projection prepared r.job = some tx ∧
      t.job = r.job ∧ t.version = version tx ∧ t.branch = tx.branch ∧ admitted prepared tx = true ∧
      r.job.txIndex = txIndex ∧ t.inputs[input]? = some ⟨input, events, signing⟩ ∧ t.inputs.length = input + 1 ∧
      FailedInputSource hash primitives tx r.job.previousOutputs input wire coin events cause :=
  failed_outcome batch (prefix_truth (combined_truth gate)) rejected original

end Zcash.Validation.Historical.ScriptLocal

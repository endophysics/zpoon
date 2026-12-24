module

public import Zcash.Experimental.NU8.Acceptance.SourceArguments

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Shielded

open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical.SaplingAuthorization

/-- Counts of requested proof and signature primitives, respectively. These
count typed calls, not native execution or successful provider replies. -/
def proofs (cs : List Call) : Nat :=
  (cs.filter fun c => match c.args with | .proof .. => true | _ => false).length

def signatures (cs : List Call) : Nat :=
  (cs.filter fun c => match c.args with | .signature .. => true | _ => false).length

@[simp] theorem proofs_append (a b : List Call) : proofs (a ++ b) = proofs a + proofs b := by
  simp [proofs]

@[simp] theorem signatures_append (a b : List Call) :
    signatures (a ++ b) = signatures a + signatures b := by
  simp [signatures]

theorem counts_total (cs : List Call) : proofs cs + signatures cs = cs.length := by
  induction cs with
  | nil => simp [proofs, signatures]
  | cons c cs ih =>
    cases h : c.args <;>
      simp only [proofs, signatures] at ih ⊢ <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

theorem spends_counts {raw msg anchor i ss ps sigs ins cs}
    (h : SourceArguments.Spends raw msg anchor i ss ps sigs ins cs) :
    proofs cs = ss.length ∧ signatures cs = ss.length := by
  induction h with
  | nil => simp [proofs, signatures]
  | cons x point tail ih =>
    simp only [proofs, signatures] at ih ⊢
    simp only [List.filter_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]
    omega

theorem outputs_counts {raw i os ps ins cs}
    (h : SourceArguments.Outputs raw i os ps ins cs) :
    proofs cs = os.length ∧ signatures cs = 0 := by
  induction h with
  | nil => simp [proofs, signatures]
  | cons x point tail ih =>
    simp only [proofs, signatures] at ih ⊢
    simp only [List.filter_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Old Sapling charges every physical spend and output, plus the binding
signature, including dummy entries. -/
theorem oldSapling_counts {r k cs} (h : SourceArguments.oldSapling r k cs) :
    proofs cs = (componentOf r.view).spends.length + (componentOf r.view).outputs.length ∧
    signatures cs = (componentOf r.view).spends.length + 1 := by
  obtain ⟨b, span, binding, si, oi, sc, oc, bal, sig, spends, outputs, key, rfl⟩ := h
  have hs := spends_counts spends
  have ho := outputs_counts outputs
  rw [proofs_append, proofs_append, signatures_append, signatures_append, hs.1, hs.2, ho.1, ho.2]
  simp [proofs, signatures]

/-- One aggregate proof, every physical Action signature and one binding
signature, irrespective of disabled flags or dummy Actions. -/
theorem oldAction_counts {r iron k cs} (h : SourceArguments.oldAction r iron k cs) :
    ∃ c, r.view.region (if iron then .ironwood else .orchard) = some c ∧
      proofs cs = 1 ∧ signatures cs = c.actions.length + 1 := by
  obtain ⟨c,t,rows,region,tail,count,pos,bound,flags,points,rfl⟩ := h
  refine ⟨c, region, ?_, ?_⟩
  · simp [proofs, List.filter_map, Function.comp_def]
  · have allTrue {α} (xs : List α) : (xs.filter fun _ => true).length = xs.length := by
      induction xs <;> simp_all
    simp only [signatures, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
      List.filter_append, List.filter_map, Function.comp_def, List.length_append,
      List.length_cons, List.length_map]
    rw [allTrue]
    simp [count]

private theorem proofs_flatMap {α} (xs : List α) (f : α → List Call) (n : Nat)
    (h : ∀ x ∈ xs, proofs (f x) = n) : proofs (xs.flatMap f) = xs.length * n := by
  induction xs with
  | nil => simp [proofs]
  | cons x xs ih =>
    simp only [List.flatMap_cons, proofs_append, List.length_cons, Nat.succ_mul]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    omega

private theorem signatures_flatMap {α} (xs : List α) (f : α → List Call) (n : Nat)
    (h : ∀ x ∈ xs, signatures (f x) = n) :
    signatures (xs.flatMap f) = xs.length * n := by
  induction xs with
  | nil => simp [signatures]
  | cons x xs ih =>
    simp only [List.flatMap_cons, signatures_append, List.length_cons, Nat.succ_mul]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    omega

private theorem proofs_map {α} (xs : List α) (f : α → Call) (n : Nat)
    (h : ∀ x ∈ xs, proofs [f x] = n) : proofs (xs.map f) = xs.length * n := by
  induction xs with
  | nil => simp [proofs]
  | cons x xs ih =>
    change proofs ([f x] ++ xs.map f) = (xs.length + 1) * n
    rw [proofs_append, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

private theorem signatures_map {α} (xs : List α) (f : α → Call) (n : Nat)
    (h : ∀ x ∈ xs, signatures [f x] = n) :
    signatures (xs.map f) = xs.length * n := by
  induction xs with
  | nil => simp [signatures]
  | cons x xs ih =>
    change signatures ([f x] ++ xs.map f) = (xs.length + 1) * n
    rw [signatures_append, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

theorem sapling_calls_counts (p : SaplingPlan) (r : SaplingRepresentation) :
    proofs (saplingCalls Zcash.Pools.Sapling.Statement.Coordinates.group p r) =
      p.spends.length + p.outputs.length ∧
    signatures (saplingCalls Zcash.Pools.Sapling.Statement.Coordinates.group p r) =
      p.spends.length + 1 := by
  unfold saplingCalls saplingCallsWithKey
  rw [proofs_append, proofs_append, signatures_append, signatures_append]
  rw [proofs_flatMap _ _ 1 (by intro x hx; cases x; simp [proofs, saplingSpendProof, saplingSpendSignature]),
    signatures_flatMap _ _ 1 (by intro x hx; cases x; simp [signatures, saplingSpendProof, saplingSpendSignature]),
    proofs_map _ _ 1 (by intro x hx; cases x; simp [proofs, saplingOutputProof]),
    signatures_map _ _ 0 (by intro x hx; cases x; simp [signatures, saplingOutputProof])]
  simp [proofs, signatures, saplingBindingCallWithKey]

theorem modernSapling_counts {p k cs} (h : SourceArguments.modernSapling p k cs) :
    proofs cs = p.spends.length + p.outputs.length ∧
    signatures cs = p.spends.length + 1 := by
  obtain ⟨hints, _, _, _, _, rfl⟩ := h
  exact sapling_calls_counts p _

theorem checked_modernSapling_counts {p k receipts}
    (checked : checkSapling k p receipts = true) :
    proofs (receipts.map Receipt.call) = p.spends.length + p.outputs.length ∧
    signatures (receipts.map Receipt.call) = p.spends.length + 1 := by
  obtain ⟨r, calls, _, _, _⟩ := checkSapling_sound k p receipts checked
  rw [calls]
  exact sapling_calls_counts p r

theorem checked_modernSapling_prefix {p k receipts before after}
    (checked : checkSapling k p receipts = true)
    (split : receipts.map Receipt.call = before ++ after) :
    proofs before ≤ p.spends.length + p.outputs.length ∧
    signatures before ≤ p.spends.length + 1 := by
  have counts := checked_modernSapling_counts checked
  rw [split, proofs_append, signatures_append] at counts
  omega

theorem modernAction_counts {p k cs} (h : SourceArguments.modernAction p k cs) :
    proofs cs = 1 ∧ signatures cs = p.actions.length + 1 := by
  obtain ⟨flags, rows, _, _, _, _, rfl⟩ := h
  unfold ActionPlan.callsWith
  have hp := proofs_map p.actions.zipIdx
    (fun (a, i) => Call.mk (.actionSignature i) (.signature a.effect.rk a.auth.message a.auth.signature))
    0 (by intro x hx; cases x; simp [proofs])
  have hs := signatures_map p.actions.zipIdx
    (fun (a, i) => Call.mk (.actionSignature i) (.signature a.effect.rk a.auth.message a.auth.signature))
    1 (by intro x hx; cases x; simp [signatures])
  change proofs ([_] ++ _ ++ [_]) = 1 ∧ signatures ([_] ++ _ ++ [_]) = _
  rw [proofs_append, proofs_append, signatures_append, signatures_append, hp, hs]
  simp [proofs, signatures]

/-- Source-sized primitive demand. Missing old Action regions have zero
budget; no associated Action layout can use that branch. -/
def budget : MixedShielded.Job → Nat × Nat
  | .old r .sapling =>
    ((componentOf r.view).spends.length + (componentOf r.view).outputs.length,
      (componentOf r.view).spends.length + 1)
  | .old r .orchard =>
    match r.view.region .orchard with
    | none => (0, 0)
    | some c => (1, c.actions.length + 1)
  | .old r .ironwood =>
    match r.view.region .ironwood with
    | none => (0, 0)
    | some c => (1, c.actions.length + 1)
  | .modern j => match j.bundle with
    | .sapling p => (p.spends.length + p.outputs.length, p.spends.length + 1)
    | .protocol p => (1, p.actions.length + 1)

theorem layout_counts {j k cs} (h : SourceArguments.Layout j k cs) :
    proofs cs = (budget j).1 ∧ signatures cs = (budget j).2 := by
  cases j with
  | old r pool =>
    cases pool with
    | sapling => exact oldSapling_counts h
    | orchard =>
      obtain ⟨c, region, hp, hs⟩ := oldAction_counts (iron := false) h
      change r.view.region .orchard = some c at region
      simpa [budget, region] using And.intro hp hs
    | ironwood =>
      obtain ⟨c, region, hp, hs⟩ := oldAction_counts (iron := true) h
      change r.view.region .ironwood = some c at region
      simpa [budget, region] using And.intro hp hs
  | modern j =>
    cases eq : j.bundle with
    | sapling p =>
      have x := modernSapling_counts (by simpa [SourceArguments.Layout, eq] using h)
      simpa [budget, eq] using x
    | protocol p =>
      have x := modernAction_counts (by simpa [SourceArguments.Layout, eq] using h)
      simpa [budget, eq] using x

/-- Ordered association of every source layout with its actual receipt
calls. Verdicts are deliberately unrestricted. -/
inductive Layouts : List MixedShielded.Job → List MixedShielded.Evidence → Prop where
  | nil : Layouts [] []
  | cons : SourceArguments.Layout j e.derived (e.receipts.map Receipt.call) →
      Layouts js es → Layouts (j :: js) (e :: es)

theorem aggregate_counts {js es} (h : Layouts js es) :
    (es.map (fun e => proofs (e.receipts.map Receipt.call))).sum =
        (js.map (fun j => (budget j).1)).sum ∧
    (es.map (fun e => signatures (e.receipts.map Receipt.call))).sum =
        (js.map (fun j => (budget j).2)).sum := by
  induction h with
  | nil => simp
  | cons layout tail ih =>
    have head := layout_counts layout
    simp [head.1, head.2, ih.1, ih.2]

theorem scheduled_counts {p es} (h : Layouts (MixedShielded.jobs p) es) :
    (es.map (fun e => proofs (e.receipts.map Receipt.call))).sum =
        ((MixedShielded.jobs p).map (fun j => (budget j).1)).sum ∧
    (es.map (fun e => signatures (e.receipts.map Receipt.call))).sum =
        ((MixedShielded.jobs p).map (fun j => (budget j).2)).sum :=
  aggregate_counts h

/-- Any prefix of an associated call layout is bounded, including a prefix
ending at a refused or failed primitive. No later provider response is assumed. -/
theorem prefix_counts {j k cs before after}
    (h : SourceArguments.Layout j k cs) (split : cs = before ++ after) :
    proofs before ≤ (budget j).1 ∧ signatures before ≤ (budget j).2 := by
  have counts := layout_counts h
  rw [split, proofs_append] at counts
  rw [signatures_append] at counts
  omega

/-- Completed jobs and any prefix of the current scheduled layout are bounded
without assuming that the remaining jobs or provider calls complete. -/
theorem scheduled_prefix_counts {p done current remaining es k cs before after}
    (schedule : MixedShielded.jobs p = done ++ current :: remaining)
    (completed : Layouts done es)
    (layout : SourceArguments.Layout current k cs)
    (split : cs = before ++ after) :
    (es.map (fun e => proofs (e.receipts.map Receipt.call))).sum + proofs before ≤
        (done.map (fun j => (budget j).1)).sum + (budget current).1 ∧
    (es.map (fun e => signatures (e.receipts.map Receipt.call))).sum + signatures before ≤
        (done.map (fun j => (budget j).2)).sum + (budget current).2 := by
  have _scheduled := schedule
  have full := aggregate_counts completed
  have part := prefix_counts layout split
  constructor <;> omega

theorem checked_oldAction_counts {r iron k receipts}
    (checked : MixedShielded.checkOldAction r iron k receipts = true) :
    ∃ c, r.view.region (if iron then .ironwood else .orchard) = some c ∧
      proofs (receipts.map Receipt.call) = 1 ∧
      signatures (receipts.map Receipt.call) = c.actions.length + 1 := by
  obtain ⟨c, t, rows, region, tail, count, valid, rowCount, calls⟩ :=
    MixedShielded.checkOldAction_source checked
  refine ⟨c, region, ?_, ?_⟩
  · rw [calls]
    have hp := proofs_map (c.actions.zip t.actionSigs).zipIdx
      (fun ((a, sig), i) => Call.mk (.actionSignature i)
        (.signature a.rk r.message (sig.extract r.view.bytes)))
      0 (by intro x hx; rcases x with ⟨⟨a, sig⟩, i⟩; simp [proofs])
    change proofs ([_] ++ _ ++ [_]) = _
    rw [proofs_append, proofs_append, hp]
    simp [proofs]
  · rw [calls]
    have hs := signatures_map (c.actions.zip t.actionSigs).zipIdx
      (fun ((a, sig), i) => Call.mk (.actionSignature i)
        (.signature a.rk r.message (sig.extract r.view.bytes)))
      1 (by intro x hx; rcases x with ⟨⟨a, sig⟩, i⟩; simp [signatures])
    change signatures ([_] ++ _ ++ [_]) = _
    rw [signatures_append, signatures_append, hs]
    simp [signatures, count]

theorem checked_oldAction_prefix {r iron k receipts before after}
    (checked : MixedShielded.checkOldAction r iron k receipts = true)
    (split : receipts.map Receipt.call = before ++ after) :
    ∃ c, r.view.region (if iron then .ironwood else .orchard) = some c ∧
      proofs before ≤ 1 ∧ signatures before ≤ c.actions.length + 1 := by
  obtain ⟨c, region, hp, hs⟩ := checked_oldAction_counts checked
  rw [split, proofs_append] at hp
  rw [split, signatures_append] at hs
  exact ⟨c, region, by omega, by omega⟩

/-- The Action checker's own association suffices even for negative
receipts; no accepted verdict or native availability is required. -/
theorem checked_modernAction_layout {p k receipts}
    (checked : checkAction k p receipts = true) :
    SourceArguments.modernAction p k (receipts.map Receipt.call) := by
  obtain ⟨flags, rows, atFlags, atRows, shape, valid, calls⟩ := checkAction_iff.mp checked
  obtain ⟨flags', rows', flagsAt', rowsAt', _, indexed⟩ := checkAction_matrix checked
  have sameRows : rows' = rows := by rw [atRows] at rowsAt'; exact (Option.some.inj rowsAt').symm
  subst rows'
  refine ⟨flags, rows, atFlags, shape, valid, indexed, ?_⟩
  rw [ActionPlan.calls, indexed] at calls
  exact calls

theorem checked_modernAction_prefix {p k receipts before after}
    (checked : checkAction k p receipts = true)
    (split : receipts.map Receipt.call = before ++ after) :
    proofs before ≤ 1 ∧ signatures before ≤ p.actions.length + 1 := by
  have counts := modernAction_counts (checked_modernAction_layout checked)
  rw [split, proofs_append, signatures_append] at counts
  omega

/-- Sapling rows have the seven and five field elements mandated by their
source representation; these are elements, not native execution costs. -/
theorem sapling_spend_width (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (s : Spend) :
    ∃ row, (saplingSpendProof p r i s).args =
      .proof [row] (s.proof.extract p.source.owner.authCursor.bytes) ∧ row.length = 7 :=
  saplingSpendProof_shape p r i s

theorem sapling_output_width (p : SaplingPlan) (r : SaplingRepresentation) (i : Nat) (o : Output) :
    ∃ row, (saplingOutputProof p r i o).args =
      .proof [row] (o.proof.extract p.source.owner.authCursor.bytes) ∧ row.length = 5 :=
  saplingOutputProof_shape p r i o

/-- The ten-field Action row follows from the separately checked native
representation, not from an invented verifier implementation. -/
theorem action_row_width {group adapter p inputs anchor flags}
    (source : ActionSource group adapter p inputs anchor flags)
    {i : Nat} {a : Action} (selected : p.actions[i]? = some a) :
    (adapter.row p i a).length = 10 :=
  source.row_length selected

end Zcash.Experimental.NU8.Resources.Shielded

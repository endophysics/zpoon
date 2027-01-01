module

public import Zcash.Chain.Historical.SproutLifecycle.Retained

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation (JoinSplitProvider)
open Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512} {path : Path}

/-- The existing assignment family restricted at its domain, so a certified
PHGR cut need not supply assignments to every inherited proof. -/
abbrev SproutAssignmentsFrom (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel)
    (sha512 : Ed25519.Sha512) (blake : Blake2b256.Interpretation) (path : Path) (start : Nat) : Type :=
  ∀ i j, start ≤ i → SproutOriginalAt path i j → SproutAssignment native circuit sha512 blake path i j

def SproutAssignmentsFrom.restrict {blake base : _} {added start}
    (selected : SproutAssignmentsFrom native circuit sha512 blake path start) (cut : Suffix base added path) :
    SproutAssignmentsFrom native circuit sha512 blake base start := fun i j scope original =>
  let entry := selected i j scope (cut.sproutOriginalInTip original)
  entry.onPath (by
    obtain ⟨_, _, edgeAt, _⟩ := original
    have lt := (List.getElem?_eq_some_iff.mp edgeAt).1
    have atTip := entry.call.edgeAt
    rwa [cut.sproutChronology, List.getElem?_append_left lt] at atTip)

def SproutAssignmentsFrom.extend {blake base : _} {added start}
    (selected : SproutAssignmentsFrom native circuit sha512 blake base start) (cut : Suffix base added path)
    (fresh : ∀ i j, base.records.reverse.length ≤ i → SproutOriginalAt path i j →
      SproutAssignment native circuit sha512 blake path i j) :
    SproutAssignmentsFrom native circuit sha512 blake path start := fun i j scope original =>
  if lt : i < base.records.reverse.length then
    let entry := selected i j scope (cut.sproutOriginalInBase lt original)
    entry.onPath (by rw [cut.sproutChronology, List.getElem?_append_left lt]; exact entry.call.edgeAt)
  else fresh i j (Nat.le_of_not_gt lt) original

theorem SproutAssignmentsFrom.extend_retained {blake base : _} {added start}
    (selected : SproutAssignmentsFrom native circuit sha512 blake base start) (cut : Suffix base added path)
    (fresh : ∀ i j, base.records.reverse.length ≤ i → SproutOriginalAt path i j →
      SproutAssignment native circuit sha512 blake path i j) {i j} (scope : start ≤ i)
    (original : SproutOriginalAt base i j) :
    let entry := selected.extend cut fresh i j scope (cut.sproutOriginalInTip original)
    entry.call.row = (selected i j scope original).call.row ∧
      entry.assignment = (selected i j scope original).assignment ∧ entry.witness = (selected i j scope original).witness := by
  have lt : i < base.records.reverse.length := by
    obtain ⟨_, _, edgeAt, _⟩ := original
    exact (List.getElem?_eq_some_iff.mp edgeAt).1
  simp only [SproutAssignmentsFrom.extend, dite_eq_left lt, SproutAssignment.onPath, and_self]

structure SproutInventoryContext (p : Interpreters) (script : ScriptLocal.Profile)
    (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel)
    (sha512 : Ed25519.Sha512) (path : Path) where
  start : Nat
  history : SproutHistory p script path
  assignments : SproutAssignmentsFrom native circuit sha512 p.blake path start

def SproutLifecycle.inventoryContext (ctx : SproutLifecycle p script native circuit sha512 path)
    (start : Nat) : SproutInventoryContext p script native circuit sha512 path :=
  ⟨start, ctx.history, fun i j _ => ctx.assignments i j⟩

variable (ctx : SproutInventoryContext p script native circuit sha512 path)

structure SproutInventoryContext.EdgeAt (i : Nat) (edge : Edge) : Prop where
  indexed : path.records.reverse[i]? = some edge
  inScope : ctx.start ≤ i

/-- Select once per reached original coordinate in the opened suffix,
keeping the caller's full predicate in the choice. No meaning for the
certified prefix is needed. -/
noncomputable def SproutInventoryContext.ofMeaning (start : Nat) (history : SproutHistory p script path)
    (meaning : ∀ {i j}, SproutProofAt p.blake path i j →
      SproutAssignment native circuit sha512 p.blake path i j → Prop)
    (assign : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt p.blake path i j,
      ∃ selected, meaning call selected) :
    SproutInventoryContext p script native circuit sha512 path :=
  ⟨start, history, fun _ _ scope original =>
    Classical.choose (assign scope (Classical.choice (history.proofAt original)))⟩

/-- The neutral source boundary for choosing one row assignment. The native
route uses the reached provider; the local route supplies concrete Groth16
verification for the exact call and never fabricates a native verdict. -/
inductive SproutInventoryMeaning (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel)
    (sha512 : Ed25519.Sha512) {i j : Nat} (call : SproutProofAt p.blake path i j) : Prop where
  | native {adapter : JoinSplitPlan.Ed25519Adapter} :
      JoinSplitProvider native call.edge.before call.edge.source.raw call.edge.result →
      call.tx.authorization.AdapterMeaning native adapter sha512 →
      call.row.Extracts native circuit → call.row.CircuitCorrespondence circuit →
      SproutInventoryMeaning native circuit sha512 call
  | groth16 {adapter : JoinSplitPlan.Ed25519Adapter} :
      call.row.LocalGroth16 → call.row.LocalExtracts circuit → call.row.CircuitCorrespondence circuit →
      adapter.Valid sha512 call.tx.authorization.input → SproutInventoryMeaning native circuit sha512 call

theorem SproutInventoryMeaning.assignment {i j : Nat} {call : SproutProofAt p.blake path i j}
    (meaning : SproutInventoryMeaning native circuit sha512 call) (history : SproutHistory p script path) :
    ∃ selected : SproutAssignment native circuit sha512 p.blake path i j, selected.call = call := by
  cases meaning with
  | native provider authorization extraction correspondence =>
    exact call.assignFromAdapter history provider authorization extraction correspondence
  | groth16 accepted extraction correspondence signature =>
    obtain ⟨selected, same, _⟩ := call.assignFromGroth16 accepted extraction correspondence signature
    exact ⟨selected, same⟩

noncomputable def SproutInventoryContext.fromAccepted (start : Nat) (history : SproutHistory p script path)
    (meaning : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt p.blake path i j,
      SproutInventoryMeaning native circuit sha512 call) :
    SproutInventoryContext p script native circuit sha512 path :=
  SproutInventoryContext.ofMeaning start history (fun call selected => selected.call = call)
    (fun scope call => (meaning scope call).assignment history)

/-- Read the fixed family at the physical manifest coordinate. The proof of
membership is irrelevant, but the original edge and source row are not. -/
def SproutInventoryContext.selection {edge : Edge} {i j : Nat} {site : SproutSource.Occurrence}
    (edgeAt : ctx.EdgeAt i edge) (siteAt : edge.sproutSites[j]? = some site) :
    SproutAssignment native circuit sha512 p.blake path i j :=
  ctx.assignments i j edgeAt.inScope ⟨edge, site, edgeAt.indexed, siteAt⟩

theorem SproutInventoryContext.selection_edge {edge : Edge} {i j : Nat} {site : SproutSource.Occurrence}
    (edgeAt : ctx.EdgeAt i edge) (siteAt : edge.sproutSites[j]? = some site) :
    (ctx.selection edgeAt siteAt).call.edge = edge :=
  Option.some.inj ((ctx.selection edgeAt siteAt).call.edgeAt.symm.trans edgeAt.indexed)

theorem SproutInventoryContext.selection_site {edge : Edge} {i j : Nat} {site : SproutSource.Occurrence}
    (edgeAt : ctx.EdgeAt i edge) (siteAt : edge.sproutSites[j]? = some site) :
    (ctx.selection edgeAt siteAt).call.row.site = site := by
  have atRow := (ctx.selection edgeAt siteAt).call.rowAt
  rw [ctx.selection_edge edgeAt siteAt] at atRow
  exact Option.some.inj (atRow.symm.trans siteAt)

def Edge.outputTag (edge : Edge) (rowIndex : Nat) (site : SproutSource.Occurrence) (slot : Slot) : TaggedLeaf :=
  ⟨edge, site, slot, edge.before.sprout.current.leafCount + 2 * rowIndex + slot.val⟩

/-- Even on paths with only a cut-scoped assignment family, two distinct
selected inputs for one tag imply a concrete bad event relative to the
carried opening. The opening may be certified at the cut or projected from
the post-cut creator; no separate extraction for an inherited proof. -/
theorem SproutAssignment.repeat_event {i j k l}
    (first : SproutAssignment native circuit sha512 p.blake path i j)
    (second : SproutAssignment native circuit sha512 p.blake path k l)
    (history : SproutHistory p script path) (a b : Slot) (tag : TaggedLeaf) (carried : Note)
    {left : SelectedLineage path i first.call.edge j first.call.row.site}
    {right : SelectedLineage path k second.call.edge l second.call.row.site}
    (firstAt : SproutCreatorAt left (first.witness.old a) tag)
    (secondAt : SproutCreatorAt right (second.witness.old b) tag)
    (opening : carried.commitment = tag.commitment) (distinct : (i, j, a) ≠ (k, l, b)) :
    SameCreatorCollision (first.witness.old a) (second.witness.old b) carried := by
  rcases Note.eq_or_commitment_collision (firstAt.commitment.trans opening.symm) with firstEq | event
  · rcases Note.eq_or_commitment_collision (secondAt.commitment.trans opening.symm) with secondEq | event
    · rcases first.holds.secret_eq_or_collision second.holds a b
        (congrArg Note.addressKey (firstEq.trans secondEq.symm)) with same | event
      · exact (first.no_repeat second history a b distinct same
          (congrArg Note.rho (firstEq.trans secondEq.symm))).elim
      · exact .inr (.inr event)
    · exact .inr (.inl event)
  · exact .inl event

/-- Rebind a particular occurrence to a new path only by an exact edge
lookup there. Neither commitment bytes nor a matching height suffices. -/
theorem TaggedLeaf.Created.onPath {tag : TaggedLeaf} {other : Path} {i : Nat}
    (created : tag.Created path) (history : SproutHistory p script other)
    (atEdge : other.records.reverse[i]? = some tag.edge) : tag.Created other := by
  obtain ⟨_, j, _, atRow, coordinate⟩ := created.original
  have shape : tag.edge.outputTag j tag.site tag.slot = tag := by
    cases tag
    simp_all [Edge.outputTag]
  exact shape ▸ history.createdTag atEdge atRow tag.slot

theorem Path.sproutEq {first other : Path} (state : first.state = other.state)
    (records : first.records.reverse = other.records.reverse) : first = other := by
  cases first
  cases other
  simp only [List.reverse_inj] at records
  cases state
  cases records
  rfl

def SelectedLineage.castSource {edge otherEdge : Edge} {site otherSite : SproutSource.Occurrence} {i j : Nat}
    (lineage : SelectedLineage path i edge j site) (sameEdge : edge = otherEdge) (sameSite : site = otherSite) :
    SelectedLineage path i otherEdge j otherSite :=
  sameEdge ▸ sameSite ▸ lineage

@[simp] theorem SelectedLineage.castSource_tags {edge otherEdge : Edge}
    {site otherSite : SproutSource.Occurrence} {i j : Nat} (lineage : SelectedLineage path i edge j site)
    (sameEdge : edge = otherEdge) (sameSite : site = otherSite) :
    (lineage.castSource sameEdge sameSite).tags = lineage.tags := by
  cases sameEdge
  cases sameSite
  rfl

/-- Transport the exact selected old ancestry through an unchanged source
prefix. The anchor registration and transaction trace (including local tag
positions) stay intact; branch membership is rederived on the destination. -/
def SelectedLineage.onPrefix {edge : Edge} {site : SproutSource.Occurrence} {i j : Nat} {other : Path}
    (cert : SelectedLineage path i edge j site) (history : SproutHistory p script other)
    (edgeAt : other.records.reverse[i]? = some edge)
    (prefixEq : other.records.reverse.take i = path.records.reverse.take i) :
    SelectedLineage other i edge j site where
  built := cert.built
  row := cert.row
  tags := cert.tags
  parent := cert.parent
  edgeAt := edgeAt
  parentState := cert.parentState
  parentRecords := cert.parentRecords.trans prefixEq.symm
  model := cert.model
  installedCurrent := cert.installedCurrent
  comparedTrace := cert.comparedTrace
  atRow := cert.atRow
  source := cert.source
  lineage := cert.lineage
  origins := by
    intro tag member
    obtain ⟨created, provenance⟩ := cert.origins member
    rcases provenance with ⟨older, lt, atOlder⟩ | ⟨producer, lt, sameEdge, atRow, sameTx, earlier⟩
    · have indexed : other.records.reverse[older]? = some tag.edge := by
        have same := congrArg (fun (rows : List Edge) => rows[older]?) prefixEq
        simpa [List.getElem?_take, lt] using same.trans (by simpa [List.getElem?_take, lt] using atOlder)
      exact ⟨created.onPath history indexed, .inl ⟨older, lt, indexed⟩⟩
    · exact ⟨created.onPath history (sameEdge.symm ▸ edgeAt),
        .inr ⟨producer, lt, sameEdge, atRow, sameTx, earlier⟩⟩

theorem Suffix.sproutTake {base tip : Path} {added : List Edge} (suffix : Suffix base added tip)
    {i : Nat} (within : i ≤ base.records.reverse.length) :
    tip.records.reverse.take i = base.records.reverse.take i := by
  rw [suffix.sproutChronology, List.take_append_of_le_length within]

theorem Suffix.sproutAppend {base middle tip : Path} {earlier later : List Edge}
    (left : Suffix base earlier middle) (right : Suffix middle later tip) :
    Suffix base (earlier ++ later) tip := by
  induction right with
  | here => simpa using left
  | next _ ih => simpa [List.append_assoc] using Suffix.next ih

theorem Suffix.sproutLastAt {parent tip : Path} {added : List Edge} {issued source result}
    (suffix : Suffix ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ added tip) :
    tip.records.reverse[parent.records.reverse.length]? = some ⟨issued, source, parent.state, result⟩ := by
  rw [suffix.sproutChronology, List.reverse_cons, List.append_assoc]
  simp

theorem Suffix.sproutLength {base tip : Path} {added : List Edge} (suffix : Suffix base added tip) :
    tip.records.reverse.length = base.records.reverse.length + added.length := by
  rw [suffix.sproutChronology, List.length_append]

private theorem Suffix.sproutHead {base tip : Path} {added : List Edge}
    (suffix : Suffix base added tip) : match added.head? with
      | none => tip.state = base.state
      | some first => first.before = base.state := by
  induction suffix with
  | here => rfl
  | @next earlier middle issued source result prev ih =>
    cases earlier with
    | nil => exact ih
    | cons hd tl => exact ih

/-- Two decompositions at the same ordinal of the same installed spine
have the same actual parent state, not just equal root coordinates. -/
theorem Suffix.sproutSameCut {base other tip : Path} {added fresh : List Edge}
    (old : Suffix base added tip) (new : Suffix other fresh tip)
    (same : base.records.reverse.length = other.records.reverse.length) : base = other := by
  have left : tip.records.reverse.take base.records.reverse.length = base.records.reverse := by
    rw [old.sproutChronology, List.take_left]
  have right : tip.records.reverse.take base.records.reverse.length = other.records.reverse := by
    rw [same, new.sproutChronology, List.take_left]
  have records := List.reverse_inj.mp (left.symm.trans right)
  have rest : added = fresh := by
    exact List.append_cancel_left (old.sproutChronology.symm.trans (by rw [new.sproutChronology, records]))
  have state := old.sproutHead
  have state' := new.sproutHead
  rw [← rest] at state'
  have eq : base.state = other.state := by
    cases added <;> exact state.symm.trans state'
  cases base
  cases other
  cases records
  cases eq
  rfl

/-- Restrict the history together with its one family. Nothing is selected
again on the retained path. -/
def SproutInventoryContext.restrict {base : Path} {added : List Edge}
    (suffix : Suffix base added path) (history : SproutHistory p script base) :
    SproutInventoryContext p script native circuit sha512 base :=
  ⟨ctx.start, history, ctx.assignments.restrict suffix⟩

theorem SproutInventoryContext.restrict_selection {base : Path} {added : List Edge}
    (suffix : Suffix base added path) (history : SproutHistory p script base)
    {edge : Edge} {i j : Nat} {site : SproutSource.Occurrence}
    (edgeAt : (ctx.restrict suffix history).EdgeAt i edge) (siteAt : edge.sproutSites[j]? = some site)
    (tipAt : ctx.EdgeAt i edge) :
    let picked := (ctx.restrict suffix history).selection edgeAt siteAt
    let original := ctx.selection tipAt siteAt
    picked.call.row = original.call.row ∧ picked.assignment = original.assignment ∧ picked.witness = original.witness :=
  ⟨rfl, rfl, rfl⟩

end Zcash.Chain.Historical.Branch

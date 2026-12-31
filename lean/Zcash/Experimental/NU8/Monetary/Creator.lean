module

public import Zcash.Experimental.NU8.Monetary.Opening
public import Zcash.Experimental.NU8.Acceptance.Lifecycle.Creators
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Origin
public import Zcash.Chain.Historical.Monetary.CreatorInventory

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Types Zcash.Chain.Historical.Monetary
open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs PublicInputs ActionRelation)
open Acceptance (Meaning)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open ShieldedState (Bundle Field Events)

/-- Original source window on its owning branch and deployment. The issued
ticket, receipt list, wall-clock observation and replay generation are not
part of this identity. In particular a fresh validation of the same block
does not get a fresh ghost opening. -/
structure OriginalIdentity where
  profile : Zcash.Network.Historical.Profile
  parent : Hash32
  parentHeight : Nat
  source : Zcash.Encoding.Fields.Cursor

def originalIdentity (e : SuffixOccurrence) : OriginalIdentity :=
  ⟨e.request.before.profile, e.request.before.tip, e.request.before.height, e.request.input.cursor⟩

/-- Raw choices belong to original occurrences. Historical openings are
carried by the particular certified ancestry, not by this global family. -/
structure OpeningChoices (p : Primitives) where
  boundary : List Note
  openings : OriginalIdentity → Nat → ChosenOpenings
  origins : OriginalIdentity → ShieldedPool → Hash32 → Option Occurrence

def OpeningChoices.atOccurrence {p} (choice : OpeningChoices p) (e : SuffixOccurrence) :=
  choice.openings (originalIdentity e)

def OpeningChoices.originAt {p} (choice : OpeningChoices p) (e : SuffixOccurrence) :=
  choice.origins (originalIdentity e)

def OpeningChoices.values {p} (choice : OpeningChoices p) (e : SuffixOccurrence)
    (pool : ShieldedPool) (i : Nat) : PoolValues :=
  (e.rows[i]?).elim PoolValues.empty (fun r => (choice.atOccurrence e i).values (ShieldedState.events r) pool)

def OpeningChoices.rows {p} (choice : OpeningChoices p) (e : SuffixOccurrence) (pool : ShieldedPool) : PoolValues :=
  PoolValues.concat (valuesFrom (choice.values e pool) 0 (e.rows.map ShieldedState.events))

def OpeningChoices.batch {p} (choice : OpeningChoices p) (e : SuffixOccurrence) : Batch :=
  Monetary.batch e.request.before e.block.headerId (choice.rows e) (choice.originAt e)

/-- Exactly the already fixed choices were justified on this accepted edge.
A family is not required on malformed or rejected rows. -/
def OpeningChoices.Realized {p} (choice : OpeningChoices p) (e : SuffixOccurrence)
    (family : OpeningFamily p e.rows) : Prop :=
  ∀ i r hit, (family.selected i r hit).toChosenOpenings = choice.atOccurrence e i

theorem OpeningChoices.realized_rows {p} {choice : OpeningChoices p} {e family}
    (fixed : choice.Realized e family) : family.rows = choice.rows e := by
  funext pool
  unfold OpeningFamily.rows rows
  apply congrArg (fun select => PoolValues.concat (valuesFrom select 0 (e.rows.map ShieldedState.events)))
  funext i
  cases hit : e.rows[i]? with
  | none =>
    simp only [values, hit, Option.elim_none]
    unfold OpeningFamily.values
    split
    · rfl
    · rename_i r atR
      rw [hit] at atR
      contradiction
  | some r =>
    rw [family.values_at pool hit, TxOpening.values, fixed i r hit]
    simp [values, hit]

/-- Assemble the exact readbacks at resolver ordinals. The choice at each
ordinal is already fixed; this selects only a proof of its readback. -/
theorem OpeningChoices.certify {p} {choice : OpeningChoices p} {e : SuffixOccurrence}
    (read : ∀ i r, e.rows[i]? = some r →
      ∃ opening : TxOpening r p, opening.toChosenOpenings = choice.atOccurrence e i) :
    ∃ family, choice.Realized e family := by
  classical
  exact ⟨⟨fun i r hit => (read i r hit).choose⟩, fun i r hit => (read i r hit).choose_spec⟩

/-- The selected creator occupies this absolute position of the original
pool stream. `local` counts structural commitments, not positive outputs. -/
structure ModernSite (note : Note) (e : SuffixOccurrence) (localIndex : Nat) : Prop where
  label : note.occurrence.creator = e.block.headerId
  position : note.occurrence.position = leafCount note.occurrence.pool e.request.before + localIndex
  word : ((ShieldedState.commitments (statePool note.occurrence.pool) e.events).map (·.field.value))[localIndex]? =
    some note.commitment

inductive CreatorLane where
  | historical
  | modern (e : SuffixOccurrence)

inductive AtCut (note : Note) (old : List CheckedHistory.AcceptedOccurrence)
    (suffix : List SuffixOccurrence) : CreatorLane → Prop where
  | historical : CreationAt old note → AtCut note old suffix .historical
  | modern {e i} : e ∈ suffix → ModernSite note e i → AtCut note old suffix (.modern e)

/-- An eligible recorded parent anchor and a creator at that cut. The
Sapling and Action histories keep their own tree primitives and eligibility
policies. No assertion about a member of the current, later tip suffices. -/
inductive AtAnchor (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence)
    (word : Hash32) (note : Note) (lane : CreatorLane) : Prop where
  | sapling {old suffix} : note.occurrence.pool = .sapling →
      Acceptance.SaplingLifecycle.AnchorCut m past recent word old suffix →
      AtCut note old suffix lane → AtAnchor m past recent word note lane
  | action {pool : ActionAuthorization.Pool} {old suffix} : note.occurrence.pool = actionPool pool →
      Acceptance.Lifecycle.AnchorCut m past (recent.map SuffixOccurrence.toOccurrence) pool word old
        (suffix.map SuffixOccurrence.toOccurrence) → suffix <:+ recent → AtCut note old suffix lane →
      AtAnchor m past recent word note lane

/-- Read the same raw creator witness selected for accounting. These are
source transaction and shielded ordinals, not lookup by cmu/cmx alone. -/
inductive ModernOpening {p : Primitives} (choice : OpeningChoices p) (e : SuffixOccurrence)
    (note : Note) : InitialWitness → Prop where
  | sapling {i j localIndex : Nat} {r b f ws output registered oi canonical}
      (atRow : e.rows[i]? = some r)
      (atBundle : (ShieldedState.events r).sapling = some b)
      (atField : b.commitments[j]? = some f)
      (atOpening : (choice.atOccurrence e i).sapling = some ws)
      (atOutput : ws.outputs[j]? = some output)
      (site : ModernSite note e localIndex)
      (offset : localIndex = (ShieldedState.commitments .sapling (e.events.take i)).length + j)
      (pool : note.occurrence.pool = .sapling) (word : note.commitment = f.value)
      (value : note.value = output.value.toNat)
      (opening : SaplingAuthorityMatches output registered) :
      ModernOpening choice e note (.sapling registered oi canonical)
  | action {i j localIndex : Nat} {r pool b f out ws input aux opening nk cm}
      (atRow : e.rows[i]? = some r)
      (atBundle : (ShieldedState.events r).bundle (statePool (actionPool pool)) = some b)
      (chosen : match pool with
        | .orchard => (choice.atOccurrence e i).orchard = some ws
        | .ironwood => (choice.atOccurrence e i).ironwood = some ws)
      (atSpend : b.nullifiers[j]? = some f) (atField : b.commitments[j]? = some out)
      (atWitness : ws[j]? = some aux)
      (relation : ActionRelation Zcash.Primitives.Pallas.group p .postNu63 input aux)
      (nf : Zcash.Pools.Orchard.Statement.decodeBase f.value = some input.nullifier)
      (cmx : Zcash.Pools.Orchard.Statement.decodeBase out.value = some input.cmx)
      (site : ModernSite note e localIndex)
      (offset : localIndex = (ShieldedState.commitments (statePool (actionPool pool)) (e.events.take i)).length + j)
      (poolEq : note.occurrence.pool = actionPool pool) (word : note.commitment = out.value)
      (value : note.value = aux.newValue.toNat)
      (openingEq : opening = Zcash.Chain.Historical.Lifecycle.created input aux) :
      ModernOpening choice e note (.action opening nk cm)

private theorem ModernSite.label_eq {note e i} (site : ModernSite note e i)
    {pool : ShieldedPool} (samePool : note.occurrence.pool = pool) :
    note.occurrence = ⟨pool,e.block.headerId,leafCount pool e.request.before + i⟩ := by
  calc
    note.occurrence = ⟨note.occurrence.pool,note.occurrence.creator,note.occurrence.position⟩ := by
      cases note.occurrence; rfl
    _ = _ := by rw [site.label, site.position, samePool]

private theorem declared_creation {p : Primitives} {choice : OpeningChoices p} {e note}
    {pool : ShieldedPool} {i : Nat} {item : Hash32 × Nat}
    (hit : (choice.rows e pool).outputs[i]? = some item)
    (label : note.occurrence = ⟨pool, e.block.headerId, leafCount pool e.request.before + i⟩)
    (wire : note.commitment = item.1) (value : note.value = item.2) : note ∈ (choice.batch e).creations := by
  have one : note ∈ ((choice.rows e pool).batch pool e.block.headerId
      (leafCount pool e.request.before) (choice.originAt e pool)).creations := by
    apply List.mem_of_getElem? (i := i)
    simp only [PoolValues.batch, List.getElem?_mapIdx, hit, Option.map_some]
    cases note
    simp_all
  cases pool <;> simp only [OpeningChoices.batch, batch, Batch.append, List.mem_append]
  · exact .inl one
  · exact .inr (.inl one)
  · exact .inr (.inr one)

theorem ModernOpening.allocated {p : Primitives} {choice : OpeningChoices p} {e note w}
    (opened : ModernOpening choice e note w) (events : e.events = e.rows.map ShieldedState.events)
    (family : OpeningFamily p e.rows) (fixed : choice.Realized e family) :
    note ∈ (choice.batch e).creations := by
  cases opened with
  | @sapling i j pos r b f ws output _ _ _ atRow atBundle atField chosen atOutput site offset pool word value _ =>
    have wordAt : (outputWords .sapling (ShieldedState.events r))[j]? = some f.value := by
      simp [outputWords,statePool,Events.bundle,atBundle,List.getElem?_map,atField]
    have weightAt : (ws.outputs.map (·.value.toNat))[j]? = some output.value.toNat := by
      simp [List.getElem?_map,atOutput]
    have item : ((family.selected i r atRow).values .sapling).outputs[j]? =
        some (f.value,output.value.toNat) := by
      simpa only [TxOpening.values, fixed i r atRow, ChosenOpenings.values,chosen,Option.elim_some,eventValues]
        using zip_at wordAt weightAt
    have weighted := family.output_at .sapling atRow item
    rw [OpeningChoices.realized_rows fixed] at weighted
    change pos = (ShieldedState.commitments (statePool .sapling) (e.events.take i)).length + j at offset
    rw [← events, ← offset] at weighted
    exact declared_creation weighted (site.label_eq pool) word value
  | @action i j pos r pool b _ out ws _ aux _ _ _ atRow atBundle chosen _ atField atWitness _ _ _ site offset
      poolEq word value _ =>
    have wordAt : (outputWords (actionPool pool) (ShieldedState.events r))[j]? = some out.value := by
      simp [outputWords,atBundle,List.getElem?_map,atField]
    have weightAt : (ws.map (·.newValue.toNat))[j]? = some aux.newValue.toNat := by
      simp [List.getElem?_map,atWitness]
    have item : ((family.selected i r atRow).values (actionPool pool)).outputs[j]? =
        some (out.value, aux.newValue.toNat) := by
      cases pool <;> simpa only [TxOpening.values,fixed i r atRow,ChosenOpenings.values,actionPool,chosen,
        Option.elim_some,eventValues] using zip_at wordAt weightAt
    have weighted := family.output_at (actionPool pool) atRow item
    rw [OpeningChoices.realized_rows fixed] at weighted
    rw [← events, ← offset] at weighted
    exact declared_creation weighted (site.label_eq poolEq) word value

/-- The historical creator is either one of the certified boundary notes
or the exact fixed opening in the historical suffix. A modern creator uses
only its previously counted family and its allocated original position. -/
inductive CreatorOpening {p : Primitives} (choice : OpeningChoices p)
    (past : Branch.Path) (recent : List SuffixOccurrence)
    (boundary : List Note) (historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash)
    (note : Note) : CreatorLane → InitialWitness → Prop where
  | initial {w} : note ∈ boundary → CreationAt (Branch.occurrences past) note →
      CreatorOpening choice past recent boundary historic note .historical w
  | history {w} : SelectedCreation historic note w → CreationAt (Branch.occurrences past) note →
      CreatorOpening choice past recent boundary historic note .historical w
  | modern {e w} : e ∈ recent → ModernOpening choice e note w →
      CreatorOpening choice past recent boundary historic note (.modern e) w

/-- A positive use opens the actual statement at an original spend ordinal.
It is matched to the retained creator at the witness's own anchor and to a
single nullifier authority for that occurrence. The premises do not say
that the note is live or that its amount and nullifier match. -/
inductive SpendLink {p : Primitives} (m : Meaning) (past : Branch.Path) (recent : List SuffixOccurrence)
    (choice : OpeningChoices p) (boundary : List Note)
    (historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash)
    (authority : Occurrence → InitialWitness) (e : SuffixOccurrence) (x : Spend) (note : Note) : Prop where
  | sapling {i j : Nat} {r b f ws input w output canonicalInput canonical anchor lane}
      (atRow : e.rows[i]? = some r)
      (bundle : (ShieldedState.events r).sapling = some b)
      (atField : b.nullifiers[j]? = some f)
      (selected : (choice.atOccurrence e i).sapling = some ws)
      (atWitness : ws.spends[j]? = some w)
      (meaning : Zcash.Pools.Sapling.Statement.SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group
        Zcash.Pools.Sapling.Statement.Concrete.primitives input w)
      (anchorWord : b.anchor.map Prod.fst = some anchor)
      (decoded : Zcash.Pools.Sapling.Statement.decodeBase anchor = some input.anchor)
      (derived : f.value = (Zcash.Pools.Sapling.Statement.Concrete.derive w).nullifier)
      (wire : x.nullifier = f.value) (pool : x.pool = .sapling) (weight : x.value = w.value.toNat)
      (origin : x.origin = some note.occurrence) (position : w.path.position.toNat = note.occurrence.position)
      (eligible : AtAnchor m past recent anchor note lane)
      (owner : authority note.occurrence = .sapling output canonicalInput canonical)
      (created : CreatorOpening choice past recent boundary historic note lane (.sapling output canonicalInput canonical))
      (certified : InitialOpening p note (.sapling output canonicalInput canonical))
      (agrees : UtxoProvenance.SaplingOpening.Agrees output w)
      (key : UtxoProvenance.SaplingNullifier.KeyConsistent w canonical) :
      SpendLink m past recent choice boundary historic authority e x note
  | action {i j : Nat} {r b f ws pool input w opening nk cm anchor lane}
      (atRow : e.rows[i]? = some r)
      (bundle : (ShieldedState.events r).bundle (statePool (actionPool pool)) = some b)
      (atField : b.nullifiers[j]? = some f)
      (selected : match pool with
        | .orchard => (choice.atOccurrence e i).orchard = some ws
        | .ironwood => (choice.atOccurrence e i).ironwood = some ws)
      (atWitness : ws[j]? = some w)
      (meaning : ActionRelation Zcash.Primitives.Pallas.group p .postNu63 input w)
      (anchorWord : b.anchor.map Prod.fst = some anchor)
      (decoded : Zcash.Pools.Orchard.Statement.decodeBase anchor = some input.anchor)
      (wire : x.nullifier = f.value) (nf : Zcash.Pools.Orchard.Statement.decodeBase f.value = some input.nullifier)
      (samePool : x.pool = actionPool pool) (creatorPool : note.occurrence.pool = actionPool pool)
      (weight : x.value = w.oldValue.toNat)
      (origin : x.origin = some note.occurrence) (position : w.path.position.toNat = note.occurrence.position)
      (eligible : AtAnchor m past recent anchor note lane)
      (owner : authority note.occurrence = .action opening nk cm)
      (created : CreatorOpening choice past recent boundary historic note lane (.action opening nk cm))
      (certified : InitialOpening p note (.action opening nk cm))
      (agrees : Zcash.Chain.Historical.Lifecycle.old w = opening) (defined : w.oldCommitment p ≠ none)
      (key : w.nk = nk) : SpendLink m past recent choice boundary historic authority e x note

theorem SpendLink.opened {p m past recent choice boundary historic authority e x note}
    (link : @SpendLink p m past recent choice boundary historic authority e x note) :
    OpenedConsumption (fun id => (authority id).key p) x note := by
  cases link with
  | sapling _ _ _ _ _ _ _ _ derived wire pool weight origin position _ owner _ certified agrees key =>
    obtain ⟨creatorPool, value, nf⟩ := SaplingMatch.initial certified agrees position key (wire.trans derived)
    exact ⟨⟨origin, pool.trans creatorPool.symm, weight.trans value⟩, by simpa only [owner] using nf⟩
  | action _ _ _ _ _ meaning _ _ wire nf pool creatorPool weight origin _ _ owner _ certified agrees defined key =>
    obtain ⟨value, valueKey⟩ := ActionMatch.initial certified meaning (wire ▸ nf) agrees defined key
    exact ⟨⟨origin, pool.trans creatorPool.symm, weight.trans value⟩, by simpa only [owner] using valueKey⟩

theorem SpendLink.creator {p m past recent choice boundary historic authority e x note}
    (link : @SpendLink p m past recent choice boundary historic authority e x note) :
    ∃ lane w, CreatorOpening choice past recent boundary historic note lane w := by
  cases link with
  | sapling _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ creator _ _ _ => exact ⟨_,_,creator⟩
  | action _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ creator _ _ _ _ => exact ⟨_,_,creator⟩

end Zcash.Experimental.NU8.Monetary

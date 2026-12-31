module

public import Zcash.Chain.Historical.Monetary.CreatorPaths
public import Zcash.Chain.Historical.Monetary.CreatorRows

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open UtxoProvenance ShieldedInventory
open Zcash.Pools.Orchard.Statement (Primitives AuxiliaryInputs encodeBase decodeBase)
open Zcash.Pools.Sapling.Statement (SpendInputs SpendWitness OutputWitness SpendMeaning)

/-- The possible boundary gap is confined to positive paths pointing into
pre-cut history. Membership is by pool and allocated position, not amount,
creator bytes, or the spender's claimed authority. -/
def CutPositionCovered (notes : List Note) (pool : ShieldedPool) (position : Nat) : Prop :=
  ∃ n ∈ notes, n.occurrence.pool = pool ∧ n.occurrence.position = position

private abbrev SC := Zcash.Pools.Sapling.Statement.encodeBase

section CreatorSites

variable {h : Branch.Interpreters} {p : Primitives} {base parent : Branch.Path}
  {notes : List Note} {witnesses authority : Occurrence → InitialWitness} {current : Inventory}

/-- The site must refer to the witness actually retained at that original
creator index, not another valid witness for the same public commitment. -/
def SelectedSaplingOutput (history : CreatorInventory h p base notes witnesses authority parent current)
    (n : Note) (o : OutputWitness) : Prop :=
  ∃ idx edge f i w, history.openingAt idx = some ⟨edge, f⟩ ∧ CreationAuthority f n (.sapling o i w)

/-- Both Action inputs and auxiliary are the exact chosen creator row. -/
def SelectedActionOutput (history : CreatorInventory h p base notes witnesses authority parent current)
    (n : Note) (use : ActionAuthorization.ActionUse) (o : AuxiliaryInputs) : Prop :=
  ∃ (idx : Nat) (pool : ActionAuthorization.Pool) (creator : Branch.Edge) (site : Lifecycle.Site creator pool)
    (f : BlockOpenings creator Pallas.group p h.blake) (src : ActionAuthorization.Occurrence)
    (plan : ActionAuthorization.Plan) (ws : List AuxiliaryInputs),
    history.openingAt idx = some ⟨creator, f⟩ ∧
    f.actions.selected pool site.txIndex = some (src, plan, ws) ∧
    plan.actions[site.index]? = some use ∧ ws[site.index]? = some o ∧
    n.occurrence = ⟨actionPool pool, creator.result.commitments.projection.block.hash,
      (actionPool pool).leafCount creator.before +
        ((creator.result.commitments.projection.block.transactions.take site.txIndex).flatMap (PoolOutputKeys (actionPool pool))).length +
        site.index⟩ ∧ n.commitment = site.action.commitment ∧ n.value = o.newValue.toNat

end CreatorSites

/-- Exclusions for the selected extraction, its actual path checks, and
opening/authority checks after locating a leaf. Unknown initial openings
stay an explicit boundary; no post-cut creator hit is an input. -/
structure OpeningSecurity (h : Branch.Interpreters) (p : Primitives) (base : Branch.Path)
    (notes : List Note) (witnesses authority : Occurrence → InitialWitness) (parent : Branch.Path)
    (current : Inventory) (inventory : CreatorInventory h p base notes witnesses authority parent current)
    {e : Branch.Edge} (family : BlockOpenings e Pallas.group p h.blake) : Prop where
  compression : Lifecycle.CompressionAgreement h.sinsemilla p
  saplingPath : ∀ {s i w k anchor}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor →
    Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor →
    ¬ SaplingPathCollision ((Branch.occurrences parent).take k) w
  actionPath : ∀ {pool s r i w k anchor}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    Lifecycle.AnchorPolicy parent pool anchor k → decodeBase anchor = some i.anchor → ¬ Lifecycle.OriginFailure h p parent pool k w
  saplingBoundary : ∀ {s i w k site}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    SaplingOutputAt h.sha h.blake ((Branch.occurrences parent).take k) w.path.position.toNat w.oldCommitment.u site →
    site.blockIndex < base.records.length → CutPositionCovered notes .sapling w.path.position.toNat
  actionBoundary : ∀ {pool s r i w k creator}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    Lifecycle.Located h parent pool k w creator → creator.blockIndex < base.records.length →
    CutPositionCovered notes (actionPool pool) w.path.position.toNat
  saplingBinding : ∀ {s i w n o}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    (SelectedSaplingOutput inventory n o ∨ ∃ oi canonical, n ∈ notes ∧
      authority n.occurrence = .sapling o oi canonical ∧ InitialOpening p n (.sapling o oi canonical)) →
    SaplingCreatorAtAnchor parent i n → w.path.position.toNat = n.occurrence.position →
    (SaplingOpening.outputCommitment o).u = w.oldCommitment.u →
    ¬ SaplingOpening.ExtractionAmbiguity o w ∧ ¬ SaplingOpening.BindingFailure o w
  saplingKey : ∀ {s i w n o oi canonical}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    ((∃ selected, SelectedSaplingOutput inventory n selected ∧ SaplingAuthorityMatches selected o) ∨ n ∈ notes) →
    SaplingCreatorAtAnchor parent i n →
    authority n.occurrence = .sapling o oi canonical →
    SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group Zcash.Pools.Sapling.Statement.Concrete.primitives oi canonical →
    SaplingOpening.Agrees o w → SaplingOpening.Agrees o canonical →
    w.path.position.toNat = n.occurrence.position → canonical.path.position.toNat = n.occurrence.position →
    SaplingNullifier.KeyConsistent w canonical
  /-- The canonical Sapling authority is an additional witness to the key of
  this already selected creation. Its registered Output represents the
  same note opening, and its path position compares nullifier preimages
  without choosing the creation. -/
  saplingAuthority : ∀ {s i w n o}, SaplingSpendSource family.sapling s i w → w.value ≠ 0 →
    SelectedSaplingOutput inventory n o → SaplingCreatorAtAnchor parent i n → w.path.position.toNat = n.occurrence.position →
    SaplingOpening.Agrees o w → ∃ registered oi canonical, authority n.occurrence = .sapling registered oi canonical ∧
      SaplingAuthorityMatches o registered ∧
      SpendMeaning Zcash.Pools.Sapling.Statement.Coordinates.group Zcash.Pools.Sapling.Statement.Concrete.primitives oi canonical ∧
      SaplingOpening.Agrees registered canonical ∧
      canonical.path.position.toNat = n.occurrence.position
  actionBinding : ∀ {pool s r i w n use aux}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    SelectedActionOutput inventory n use aux → ActionCreatorAtAnchor parent pool i n →
    n.occurrence.pool = actionPool pool → w.path.position.toNat = n.occurrence.position →
    use.inputs.cmx = w.cmOld.extract → ¬ Lifecycle.OpeningFailure p use.inputs aux w
  actionInitialBinding : ∀ {pool s r i w n opening nk cm}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    n ∈ notes → authority n.occurrence = .action opening nk cm → InitialOpening p n (.action opening nk cm) →
    ActionCreatorAtAnchor parent pool i n → w.path.position.toNat = n.occurrence.position → cm.extract = w.cmOld.extract →
    ¬ (cm ≠ w.cmOld) ∧ ¬ (opening.commit p = some w.cmOld ∧ opening ≠ Lifecycle.old w)
  actionInitialKey : ∀ {pool s r i w n opening nk cm}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    n ∈ notes → authority n.occurrence = .action opening nk cm → InitialOpening p n (.action opening nk cm) →
    ActionCreatorAtAnchor parent pool i n → w.path.position.toNat = n.occurrence.position →
    Lifecycle.old w = opening → w.nk = nk
  actionAuthority : ∀ {pool s r i w n use aux}, ActionSpendSource family.actions pool s r i w → w.oldValue ≠ 0 →
    SelectedActionOutput inventory n use aux → ActionCreatorAtAnchor parent pool i n →
    n.occurrence.pool = actionPool pool → w.path.position.toNat = n.occurrence.position →
    Lifecycle.created use.inputs aux = Lifecycle.old w → w.oldCommitment p = some w.cmOld →
    authority n.occurrence = .action (Lifecycle.created use.inputs aux) w.nk w.cmOld ∧ w.incomingViewingKey p ≠ none

private theorem CreationAt.relabel {blocks note other} (h : CreationAt blocks note)
    (same : note.occurrence = other.occurrence) (wire : note.commitment = other.commitment) : CreationAt blocks other := by
  obtain ⟨early, block, late, idx, split, creator, pos, item⟩ := h
  exact ⟨early, block, late, idx, split, by rwa [← same], by rwa [← same], by rwa [← same, ← wire]⟩

private theorem CreationAt.parent {parent : Branch.Path} {k note}
    (h : CreationAt ((Branch.occurrences parent).take k) note) : CreationAt (Branch.occurrences parent) note := by
  simpa only [List.take_append_drop] using h.extend ((Branch.occurrences parent).drop k)

private theorem CreatorInventory.resolveInitial {h p base notes witnesses authority parent current}
    (history : CreatorInventory h p base notes witnesses authority parent current)
    {k candidate} (located : CreationAt ((Branch.occurrences parent).take k) candidate)
    (covered : CutPositionCovered notes candidate.occurrence.pool candidate.occurrence.position) :
    ∃ n ∈ current.creations, n ∈ notes ∧ n.occurrence = candidate.occurrence ∧ n.commitment = candidate.commitment ∧
      CreationAt ((Branch.occurrences parent).take k) n ∧ InitialOpening p n (authority n.occurrence) := by
  obtain ⟨n, mem, pool, pos⟩ := covered
  obtain ⟨member, created, certified⟩ := history.initialOpening mem
  obtain ⟨later, eq⟩ := history.basePrefix
  have actual : CreationAt (Branch.occurrences parent) n := by simpa only [eq] using created.extend later
  obtain ⟨same, wire⟩ := actual.sameSite located.parent pool pos
  exact ⟨n, member, mem, same, wire, located.relabel same.symm wire.symm, certified⟩

private theorem SaplingSpendSource.relabel {e : Branch.Edge} {f : SaplingFamily e} {s : Spend} {i w}
    (h : SaplingSpendSource f s i w) (origin : Option Occurrence) : SaplingSpendSource f {s with origin} i w :=
  ⟨h.selected, h.pool, h.value⟩

private theorem ActionSpendSource.relabel {e : Branch.Edge} {p hash} {f : ActionFamily e Pallas.group p hash}
    {pool} {s : Spend} {r i w} (h : ActionSpendSource f pool s r i w) (origin : Option Occurrence) :
    ActionSpendSource f pool {s with origin} r i w := ⟨h.selected, h.pool_eq, h.value⟩

private theorem saplingAgree {o : OutputWitness} {w : SpendWitness}
    (same : (SaplingOpening.outputCommitment o).u = w.oldCommitment.u)
    (ex : ¬ SaplingOpening.ExtractionAmbiguity o w ∧ ¬ SaplingOpening.BindingFailure o w) : SaplingOpening.Agrees o w := by
  have point : SaplingOpening.outputCommitment o = w.oldCommitment := by
    by_contra no
    exact ex.1 ⟨same, no⟩
  have opening : SaplingOpening.outputOpening o = SaplingOpening.spendOpening w := by
    by_contra no
    exact ex.2 ⟨point, no⟩
  exact ⟨opening, point⟩

private theorem saplingWire {cm : Hash32} {o : OutputWitness} {oi : Zcash.Pools.Sapling.Statement.OutputInputs}
    (rel : Zcash.Pools.Sapling.Statement.OutputMeaning Zcash.Pools.Sapling.Statement.Coordinates.group
      Zcash.Pools.Sapling.Statement.Concrete.primitives oi o)
    (decode : Zcash.Pools.Sapling.Statement.decodeBase cm = some oi.cmu) :
    cm = SC (SaplingOpening.outputCommitment o).u := by
  apply BitVec.eq_of_toNat_eq
  rw [← SaplingOpening.outputEquation rel]
  exact ((Zcash.Pools.Sapling.Statement.decodeBase_eq_some_iff _ _).mp decode).trans
    (Zcash.Pools.Sapling.Statement.encodeBase_value _).symm

private theorem saplingPoint {a b : Zcash.Pools.Sapling.Statement.BaseField} (wire : SC a = SC b) : a = b := by
  have eq := congrArg Zcash.Pools.Sapling.Statement.decodeBase wire
  simpa only [Zcash.Pools.Sapling.Statement.decodeBase_encodeBase, Option.some.injEq] using eq

private theorem actionPoint {a b : Zcash.Pools.Orchard.Statement.BaseField} (wire : encodeBase a = encodeBase b) : a = b := by
  have eq := congrArg decodeBase wire
  simpa only [Zcash.Pools.Orchard.Statement.decodeBase_encodeBase, Option.some.injEq] using eq

variable {h : Branch.Interpreters} {p : Primitives} {base parent : Branch.Path}
  {notes : List Note} {witnesses authority : Occurrence → InitialWitness} {current : Inventory}
  {e : Branch.Edge} {family : BlockOpenings e Pallas.group p h.blake}

private theorem CreatorInventory.resolveSapling (history : CreatorInventory h p base notes witnesses authority parent current)
    (trees : RegisteredTrees h parent) (parent_eq : parent.state = e.before) (installed : Installation e)
    (security : OpeningSecurity h p base notes witnesses authority parent current history family)
    {s i w} (source : SaplingSpendSource family.sapling s i w) (positive : w.value ≠ 0) :
    ∃ n ∈ current.creations,
      SelectedConsumption history.openingAt base notes family parent authority {s with origin := some n.occurrence} n := by
  obtain ⟨k, anchor, site, registered, decoded, origin⟩ := source.registeredOrigin trees parent_eq installed positive
    (security.saplingPath source positive)
  obtain ⟨beforeAnchor, original⟩ := take_index origin.atBlock
  let id : Occurrence := ⟨.sapling, site.block.block.hash, w.path.position.toNat⟩
  by_cases earlier : site.blockIndex < base.records.length
  · obtain ⟨n, member, initial, same, wire, atCut, certified⟩ := history.resolveInitial (saplingCreationAt origin 0)
      (security.saplingBoundary source positive origin earlier)
    have anchored : SaplingCreatorAtAnchor parent i n := ⟨k, anchor, registered, decoded, atCut⟩
    have pos : w.path.position.toNat = n.occurrence.position := (congrArg Occurrence.position same).symm
    cases sel : authority n.occurrence with
    | action opening nk cm => rw [sel] at certified; cases certified with | action pool => simp [same] at pool
    | sapling o oi canonical =>
      rw [sel] at certified
      cases certified with
      | sapling pool cm value agrees canonicalPos authRel =>
        have extraction := saplingPoint (cm.symm.trans (wire.trans origin.encoded))
        have certified : InitialOpening p n (.sapling o oi canonical) := .sapling pool cm value agrees canonicalPos authRel
        have matched := saplingAgree extraction (security.saplingBinding source positive
          (.inr ⟨oi, canonical, initial, sel, certified⟩) anchored pos extraction)
        refine ⟨n, member, .sapling parent_eq anchored (source.relabel _) rfl pos sel certified matched
          (security.saplingKey source positive (.inr initial) anchored sel authRel matched agrees pos canonicalPos), .inl ?_⟩
        exact ⟨initial, (history.initialOpening initial).2.1⟩
  · obtain ⟨edge, hit, block⟩ := occurrence_edge original
    obtain ⟨prior, retained⟩ := history.read (Nat.le_of_not_gt earlier) hit
    have atTx : edge.result.commitments.projection.block.transactions[site.ordinal]? = some site.tx := by
      change (Branch.occurrence edge).block.transactions[site.ordinal]? = some site.tx
      simpa only [block] using origin.atTx
    have present : semanticHasSaplingBundle site.tx = true := by
      have item := origin.atOutput
      cases hs : site.tx.saplingCommitments with
      | nil => simp [hs] at item
      | cons => simp [semanticHasSaplingBundle, hs]
    have seen := prior.family.sapling.valid atTx
    cases selected : prior.family.sapling.selected site.ordinal with
    | none => simp [selected, present] at seen
    | some ws =>
      rw [selected, present] at seen
      obtain ⟨oi, o, atOpening, output, decode⟩ := seen.outputAt origin.atOutput
      let n : Note := ⟨id, site.cmu, o.value.toNat⟩
      have anchored : SaplingCreatorAtAnchor parent i n := .ofOutput _ registered decoded origin
      have fromFamily := prior.family.saplingCreation prior.installed atTx origin.atOutput selected atOpening (fun _ _ => none)
      have count := prior.counts .sapling
      have position := origin.positionEq
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt beforeAnchor)] at position
      change (SaplingHistory.commitments ((Branch.occurrences parent).take site.blockIndex)).length +
        ((site.block.block.transactions.take site.ordinal).flatMap Transaction.saplingCommitments).length + site.index =
        w.path.position.toNat at position
      have sameBlock : edge.result.commitments.projection.block = site.block.block := congrArg (·.block) block
      have identity : n.occurrence = ⟨.sapling, edge.result.commitments.projection.block.hash,
          ShieldedPool.sapling.leafCount edge.before +
            ((edge.result.commitments.projection.block.transactions.take site.ordinal).flatMap (PoolOutputKeys .sapling)).length +
            site.index⟩ := by
        rw [sameBlock, count]
        exact congrArg (Occurrence.mk .sapling site.block.block.hash) position.symm
      have noteEq := congrArg (fun id : Occurrence => (⟨id, site.cmu, o.value.toNat⟩ : Note)) identity
      have member : n ∈ current.creations := prior.creations n
        (Eq.mp (congrArg (· ∈ (openedBatch edge prior.family.rows (fun _ _ => none)).creations) noteEq.symm) fromFamily)
      have actual : SelectedSaplingOutput history n o :=
        ⟨site.blockIndex, edge, prior.family, i, w, retained,
          .sapling atTx origin.atOutput selected atOpening identity rfl⟩
      have wire := saplingWire output decode
      have ex := saplingPoint (wire.symm.trans origin.encoded)
      have exclusions := security.saplingBinding source positive (.inl actual) anchored rfl ex
      have agrees := saplingAgree ex exclusions
      obtain ⟨registeredOutput, inputs, canonical, owner, same, canonicalRel, canonicalAgrees, pos⟩ :=
        security.saplingAuthority source positive actual anchored rfl agrees
      have registeredWire : n.commitment = SC (SaplingOpening.outputCommitment registeredOutput).u :=
        wire.trans (congrArg (fun pt : Zcash.Pools.Sapling.Statement.Point => SC pt.u) same.point)
      have certified : InitialOpening p n (.sapling registeredOutput inputs canonical) :=
        .sapling rfl registeredWire same.value canonicalAgrees pos canonicalRel
      have key := security.saplingKey source positive (.inl ⟨o, actual, same⟩) anchored owner canonicalRel
        (same.agrees agrees) canonicalAgrees rfl pos
      refine ⟨n, member, .sapling parent_eq anchored (source.relabel _) rfl rfl owner certified
        (same.agrees agrees) key, .inr ?_⟩
      rw [owner]
      exact .sapling retained (.sapling atTx origin.atOutput selected atOpening identity rfl) same

private theorem CreatorInventory.resolveAction (history : CreatorInventory h p base notes witnesses authority parent current)
    (trees : RegisteredTrees h parent) (parent_eq : parent.state = e.before) (installed : Installation e)
    (security : OpeningSecurity h p base notes witnesses authority parent current history family)
    {pool s r i w} (source : ActionSpendSource family.actions pool s r i w) (positive : w.oldValue ≠ 0) :
    ∃ n ∈ current.creations,
      SelectedConsumption history.openingAt base notes family parent authority {s with origin := some n.occurrence} n := by
  obtain ⟨k, anchor, creator, policy, decoded, location⟩ := source.registeredOrigin trees parent_eq installed security.compression
    positive (security.actionPath source positive)
  have defined : w.oldCommitment p ≠ none := fun bad => security.actionPath source positive policy decoded (.inl bad)
  let id : Occurrence := ⟨actionPool pool, creator.edge.result.commitments.projection.block.hash, w.path.position.toNat⟩
  obtain ⟨position, atCut⟩ := locatedCreationAt location trees 0
  by_cases earlier : creator.blockIndex < base.records.length
  · obtain ⟨n, member, initial, same, wire, atCut', certified⟩ := history.resolveInitial atCut
      (security.actionBoundary source positive location earlier)
    have anchored : ActionCreatorAtAnchor parent pool i n := ⟨k, anchor, policy, decoded, atCut'⟩
    have pos : w.path.position.toNat = n.occurrence.position := (congrArg Occurrence.position same).symm
    have poolEq : n.occurrence.pool = actionPool pool := congrArg Occurrence.pool same
    cases sel : authority n.occurrence with
    | sapling o oi canonical =>
      rw [sel] at certified
      cases certified with
      | sapling wrong => cases pool <;> simp [actionPool, poolEq] at wrong
    | action opening nk cm =>
      rw [sel] at certified
      have code : n.commitment = encodeBase cm.extract := by cases certified; assumption
      have commit : opening.commit p = some cm := by cases certified; assumption
      have extraction := actionPoint (code.symm.trans (wire.trans location.commitment))
      obtain ⟨point, noOpening⟩ := security.actionInitialBinding source positive initial sel certified anchored pos extraction
      have full : cm = w.cmOld := Classical.byContradiction point
      have sameOpening : Lifecycle.old w = opening := by
        by_contra apart
        exact noOpening ⟨commit.trans (congrArg some full), Ne.symm apart⟩
      exact ⟨n, member, .action parent_eq anchored (source.relabel _) poolEq rfl pos sel certified
        sameOpening defined (security.actionInitialKey source positive initial sel certified anchored pos sameOpening),
        .inl ⟨initial, (history.initialOpening initial).2.1⟩⟩
  · obtain ⟨prior, retained⟩ := history.read (Nat.le_of_not_gt earlier) location.owned
    have valid := prior.family.actions.valid (pool := pool) creator.site.atTx
    cases selected : prior.family.actions.selected pool creator.site.txIndex with
    | none => simp [selected, creator.site.selected] at valid
    | some choice =>
      obtain ⟨src, plan, ws⟩ := choice
      rw [selected, creator.site.selected] at valid
      obtain ⟨use, o, atUse, atW, creation, _, cm, _, _, _⟩ := valid.row prior.projection creator.site.atAction
      let n : Note := ⟨id, creator.site.action.commitment, o.newValue.toNat⟩
      have anchored : ActionCreatorAtAnchor parent pool i n :=
        ⟨k, anchor, policy, decoded, (locatedCreationAt location trees o.newValue.toNat).2⟩
      have fromFamily := prior.family.actionCreation prior.installed creator.site.atTx creator.site.selected
        creator.site.atAction selected atW (fun _ _ => none)
      have identity : n.occurrence = ⟨actionPool pool, creator.edge.result.commitments.projection.block.hash,
          (actionPool pool).leafCount creator.edge.before +
            ((creator.edge.result.commitments.projection.block.transactions.take creator.site.txIndex).flatMap
              (PoolOutputKeys (actionPool pool))).length + creator.site.index⟩ := by
        rw [prior.counts]
        exact congrArg (Occurrence.mk (actionPool pool) creator.edge.result.commitments.projection.block.hash)
          (by simpa only [Nat.add_assoc, Branch.occurrence] using position)
      have member : n ∈ current.creations := prior.creations n (by rwa [← identity] at fromFamily)
      have actual : SelectedActionOutput history n use o :=
        ⟨creator.blockIndex, pool, creator.edge, creator.site, prior.family, src, plan, ws,
          retained, selected, atUse, atW, identity, rfl, rfl⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, relation, _, _, _⟩ := source.selected
      rw [location.commitment, Zcash.Pools.Orchard.Statement.decodeBase_encodeBase] at cm
      obtain ⟨opened, full, _⟩ := (Lifecycle.opening_or_failure creation relation (Option.some.inj cm).symm).resolve_right
        (security.actionBinding source positive actual anchored rfl rfl (Option.some.inj cm).symm)
      obtain ⟨owner, receiver⟩ := security.actionAuthority source positive actual anchored rfl rfl opened full
      rw [opened] at owner
      have pools : n.occurrence.pool = .orchard ∨ n.occurrence.pool = .ironwood := by cases pool <;> simp [n, id, actionPool]
      have auth : InitialOpening p n (.action (Lifecycle.old w) w.nk w.cmOld) := by
        refine .action pools location.commitment ?_ full ?_
        · exact congrArg (fun x : Lifecycle.Opening => x.value.toNat) opened
        · obtain ⟨ivk, defined, key⟩ := relation.receiver_of_nonexceptional receiver
          exact ⟨w.ak, w.rivk, ivk, defined, key⟩
      refine ⟨n, member, .action parent_eq anchored (source.relabel _) rfl rfl rfl owner auth rfl defined rfl, .inr ?_⟩
      rw [owner, ← opened]
      exact .action retained (.action creator.site.atTx creator.site.selected creator.site.atAction rfl
        selected atUse atW identity rfl) (opened.symm ▸ full)

private theorem row_eq_of_key {xs : List (Hash32 × Nat)} (unique : (xs.map Prod.fst).Nodup)
    {x y : Hash32 × Nat} (hx : x ∈ xs) (hy : y ∈ xs) (key : x.1 = y.1) : x = y := by
  obtain ⟨i, atX⟩ := List.getElem?_of_mem hx
  obtain ⟨j, atY⟩ := List.getElem?_of_mem hy
  have ki : (xs.map Prod.fst)[i]? = some x.1 := by simp [atX]
  have kj : (xs.map Prod.fst)[j]? = some x.1 := by simp [atY, key]
  have same := (unique.getElem?_inj (List.getElem?_eq_some_iff.mp ki).1).mp (ki.trans kj.symm)
  exact Option.some.inj (atX.symm.trans (same.symm ▸ atY))

/-- Construct the positive-spend obligation of the very batch used for
accounting. First find each creator by its original anchor/position, then
use the fresh wire key solely to install the resulting label in the batch.
A zero-valued row neither requests an opening nor consumes a creation. -/
theorem BlockOpenings.openedObligation (family : BlockOpenings e Pallas.group p h.blake)
    (inventory : CreatorInventory h p base notes witnesses authority parent current)
    (trees : RegisteredTrees h parent) (installed : Installation e) (era : ActionEra e.result.prepared)
    (projection : MixedBlockProjection.Source h.sha h.blake ⟨e.source.raw, 0, e.source.raw.size⟩ e.result.commitments.projection)
    (security : OpeningSecurity h p base notes witnesses authority parent current inventory family)
    (parent_eq : parent.state = e.before) :
    ∃ origins, ∀ s ∈ (openedBatch e family.rows origins).spends, 0 < s.value →
      ∃ n ∈ current.creations, SelectedConsumption inventory.openingAt base notes family parent authority s n := by
  classical
  have chosen (pool : ShieldedPool) (x : Hash32 × Nat) (member : x ∈ (family.rows pool).spends) (positive : 0 < x.2) :
      ∃ n ∈ current.creations,
        SelectedConsumption inventory.openingAt base notes family parent authority ⟨pool, x.1, x.2, some n.occurrence⟩ n := by
    cases pool with
    | sapling =>
      obtain ⟨i, w, source⟩ := family.saplingSpend member none
      exact inventory.resolveSapling trees parent_eq installed security source (by
        intro zero; exact (Nat.ne_of_gt positive) (source.value.trans (by simp [zero])))
    | orchard =>
      obtain ⟨r, i, w, source⟩ := family.actionSpend .orchard projection member none
      exact inventory.resolveAction trees parent_eq installed security source (by
        intro zero; exact (Nat.ne_of_gt positive) (source.value.trans (by simp [zero])))
    | ironwood =>
      obtain ⟨r, i, w, source⟩ := family.actionSpend .ironwood projection member none
      exact inventory.resolveAction trees parent_eq installed security source (by
        intro zero; exact (Nat.ne_of_gt positive) (source.value.trans (by simp [zero])))
  have priorKeys : ParentNullifiers e.before := parent_eq ▸ trees.parentKeys
  have unique (pool : ShieldedPool) : ((family.rows pool).spends.map Prod.fst).Nodup := by
    have h := installedFreshEntries era installed.binding installed.admission installed.fold installed.completed pool
    obtain ⟨ks, exact, priorUnique⟩ := priorKeys pool
    rw [(family.readback installed.transactions pool).nullifiers_eq]
    exact (List.nodup_append.mp (fresh_exact_nodup h exact priorUnique).2).2.1
  let find (pool : ShieldedPool) (key : Hash32) : Option Occurrence :=
    if hit : ∃ x ∈ (family.rows pool).spends, x.1 = key ∧ 0 < x.2 then
      some ((chosen pool hit.choose hit.choose_spec.1 hit.choose_spec.2.2).choose).occurrence
    else none
  refine ⟨find, ?_⟩
  have one (pool : ShieldedPool) (s : Spend)
      (member : s ∈ ((family.rows pool).batch pool e.result.commitments.projection.block.hash
        (pool.leafCount e.before) (find pool)).spends) (positive : 0 < s.value) :
      ∃ n ∈ current.creations, SelectedConsumption inventory.openingAt base notes family parent authority s n := by
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    change 0 < x.2 at positive
    have found : ∃ y ∈ (family.rows pool).spends, y.1 = x.1 ∧ 0 < y.2 := ⟨x, hit, rfl, positive⟩
    have eq := row_eq_of_key (unique pool) found.choose_spec.1 hit found.choose_spec.2.1
    let chose := chosen pool found.choose found.choose_spec.1 found.choose_spec.2.2
    refine ⟨chose.choose, chose.choose_spec.1, ?_⟩
    have fact := chose.choose_spec.2
    rw [show find pool x.1 = some chose.choose.occurrence by simp only [find, dite_eq_left found]]
    simpa only [ite_eq_right (Nat.ne_of_gt positive), eq] using fact
  intro s member positive
  simp only [openedBatch, Batch.append, List.mem_append] at member
  exact member.elim (fun sap => one .sapling _ sap positive)
    (fun modern => modern.elim (fun orch => one .orchard _ orch positive) (fun iron => one .ironwood _ iron positive))

end Zcash.Chain.Historical.Monetary

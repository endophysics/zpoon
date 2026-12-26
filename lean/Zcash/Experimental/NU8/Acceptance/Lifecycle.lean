import Zcash.Experimental.NU8.Acceptance.Lifecycle.Creators
import Zcash.Experimental.NU8.Acceptance.Lifecycle.Selection
import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Knowledge
import Zcash.Chain.Historical.Lifecycle.Adapters
import Zcash.Chain.Historical.Lifecycle.Path
import Zcash.Pools.Orchard.Statement.Ironwood.Poseidon

namespace Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Experimental.NU8.Authorization.Shielded (ActionSemanticAlgorithms)
open ActionAuthorization (Pool)
open Zcash.Chain.Historical.Lifecycle (CompressionAgreement PathFailure path_origin preimage old
  created OpeningFailure opening_or_failure same_preimage Call localModel)

/-- Canonical compression for the same realization as the nullifier and the
Action circuit. Noncanonical queries still occur in the permissive relation. -/
theorem protocol_compression (other : Primitives) :
    CompressionAgreement Sinsemilla.tree (Nullifier.primitives other) := by
  intro level left right
  exact Sinsemilla.canonical (Pallas.GroupHash.specialize {other with poseidon := Poseidon.hash}) level left right

/-- No implication from matching `cmx` to a note opening. This is only the
indexed source occurrence of the serialized Action commitment. -/
inductive Creation (pool : Pool) (past : List CheckedHistory.AcceptedOccurrence) :
    List Acceptance.Occurrence → Nat → Hash32 → Prop where
  | historical {recent index word}
      (event : ShieldedEvents.Event)
      (atPosition : (ShieldedHistory.events pool past)[index]? = some event)
      (owner : Witness.Counterexample pool past 0 past.length event.action.nullifier)
      (identity : owner.event = event) (key : event.action.commitment = word) :
      Creation pool past recent index word
  | modern {recent newer occurrence earlier index word} (site : ShieldedState.Site) (localIndex : Nat)
      (atBlock : recent = newer ++ occurrence :: earlier)
      (atPosition : index = (commitments pool past earlier).length + localIndex)
      (atSite : (ShieldedState.commitments (statePool pool) occurrence.events)[localIndex]? = some site)
      (key : site.field.value = word) :
      Creation pool past recent index word

/-- Invert the chronological stream at the exact position. No search by a
commitment value can substitute another occurrence. -/
theorem creation_at {pool past recent index word}
    (hit : (commitments pool past recent)[index]? = some word) : Creation pool past recent index word := by
  induction recent generalizing index with
  | nil =>
    change ((ShieldedHistory.events pool past).map (·.action.commitment))[index]? = some word at hit
    rw [List.getElem?_map] at hit
    obtain ⟨event, found, key⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨block, member, eventAt⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
    obtain ⟨ordinal, atBlock⟩ := List.getElem?_of_mem member
    let counter : Witness.Counterexample pool past 0 past.length event.action.nullifier :=
      ⟨ordinal,block,event,Nat.zero_le _,(List.getElem?_eq_some_iff.mp atBlock).1,atBlock,eventAt,rfl⟩
    exact .historical event found counter rfl key
  | cons occurrence earlier ih =>
    change ((commitments pool past earlier) ++ newCommitments pool occurrence)[index]? = some word at hit
    by_cases inside : index < (commitments pool past earlier).length
    · rw [List.getElem?_append_left inside] at hit
      cases ih hit with
      | historical event atPosition owner identity key => exact .historical event atPosition owner identity key
      | modern site localIndex atBlock atPosition atSite key =>
        rename_i newer _ _
        exact .modern (newer := occurrence :: newer) site localIndex (congrArg (occurrence :: ·) atBlock)
          atPosition atSite key
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at hit
      rw [newCommitments, List.getElem?_map] at hit
      obtain ⟨site, atSite, key⟩ := Option.map_eq_some_iff.mp hit
      exact .modern (newer := []) site _ rfl (by omega) atSite key

/-- The historical branch uses its existing source readback; the modern
branch keeps the actual original transition and typed transaction. -/
theorem Creation.source {m past before s pool anchor old suffix index word}
    (parent : Parent m past before s) (cut : AnchorCut m past before pool anchor old suffix)
    (createdAt : Creation pool old suffix index word) :
    (∃ (event : ShieldedEvents.Event)
       (owner : Witness.Counterexample pool old 0 old.length event.action.nullifier),
       (ShieldedHistory.events pool old)[index]? = some event ∧ owner.event = event ∧
       event.action.commitment = word ∧
       ∃ projection tx bundle txView plan view tail row,
         projection.block = owner.occurrence.block ∧
         MixedBlockProjection.Source m.sha Zcash.Primitives.Blake2b256.Model.hash
           ⟨owner.occurrence.raw,0,owner.occurrence.raw.size⟩ projection ∧
         projection.block.transactions[event.transactionIndex]? = some tx ∧
         projection.view.transactions[event.transactionIndex]? = some txView ∧ plan.view = txView ∧
         MixedBlockProjection.TransactionSource m.sha Zcash.Primitives.Blake2b256.Model.hash
           event.transactionIndex [plan] [tx] ∧
         pool.projected tx = some bundle ∧ bundle.actions[event.actionIndex]? = some event.action ∧
         ShieldedEvents.component plan pool = some view ∧ view.tail = some tail ∧
         view.actions[event.actionIndex]? = some row ∧ row.nullifier = event.action.nullifier ∧
         row.cmx = word ∧ tail.anchor = bundle.anchor) ∨
    (∃ newer e earlier site pos, suffix = newer ++ e :: earlier ∧
       index = (commitments pool old earlier).length + pos ∧ site.field.value = word ∧
       ∃ build c w r a trees mmr, Transition m e.request e.child build c w r a trees mmr ∧
       e.rows = c.prepared.proposal.rows ∧ e.events = w.effects.rows ∧ e.block = c.prepared.block ∧
       ∃ i j effect resolved, CreationRow pool e pos site i j effect resolved) := by
  cases createdAt with
  | historical event atPosition owner identity key =>
    have inhabited : old ≠ [] := by intro nil; simp [ShieldedHistory.events,nil] at atPosition
    obtain ⟨_, history⟩ := cut.historical_trace parent inhabited
    obtain ⟨_,projection,tx,bundle,txView,plan,view,tail,row,proof⟩ := owner.sourceReadback history
    rw [identity, key] at proof
    exact .inl ⟨event,owner,atPosition,identity,key,projection,tx,bundle,txView,plan,view,tail,row,proof⟩
  | modern site pos atBlock atPosition atSite key =>
    rename_i newer occurrence earlier
    have active : suffix ≠ [] := by rw [atBlock]; simp
    obtain ⟨_,trace⟩ := cut.modern_trace active
    have mem : occurrence ∈ suffix := by rw [atBlock]; exact List.mem_append_right _ List.mem_cons_self
    exact .inr ⟨_,_,_,site,pos,atBlock,atPosition,key,creator_row trace mem atSite⟩

/-- The selected spend's *actual* finite path exceptions and padding case.
`PathFailure` classifies the exact zero, noncanonical or differing ordered
query with equal nonzero result, at one specified circuit level. -/
def OriginFailure (s : NoteTree.Sinsemilla) (p : Primitives) (pool : Pool)
    (past : List CheckedHistory.AcceptedOccurrence) (recent : List Acceptance.Occurrence)
    (w : AuxiliaryInputs) : Prop :=
  w.oldCommitment p = none ∨
    ∃ leaves : List NoteTree.Node, leaves.map encodeBase = commitments pool past recent ∧
      ((w.cmOld.extract = NoteTree.uncommitted ∧ leaves.length ≤ w.path.position.toNat) ∨
        PathFailure s p leaves w.path w.cmOld.extract)

/-- Reuse the permissive path comparison kernel. The anchor cut is the only
lookup premise; the requested Merkle position need not be occupied. -/
theorem origin_or_failure {m past before pool i w old suffix g p revision}
    (cut : AnchorCut m past before pool (encodeBase i.anchor) old suffix)
    (compatible : CompressionAgreement m.sinsemilla p)
    (rel : ActionRelation g p revision i w) (positive : w.oldValue ≠ 0) :
    Creation pool old suffix w.path.position.toNat (encodeBase w.cmOld.extract) ∨
      OriginFailure m.sinsemilla p pool old suffix w := by
  obtain ⟨leaves, enc, cap, root⟩ := cut.tree
  have same := congrArg decodeBase root
  simp only [decodeBase_encodeBase, Option.some.injEq] at same
  have valid := rel.path_of_nonzero positive
  rw [← same] at valid
  rcases rel.oldNoteCommitmentIntegrity with _ | escaped
  · rcases path_origin compatible cap valid with found | failure
    · refine Or.inl (creation_at ?_)
      rw [← enc, List.getElem?_map, found, Option.map_some]
    · exact .inr (.inr ⟨leaves, enc, failure⟩)
  · exact .inr (.inl escaped)

/-- Concrete original word equality; no Pallas point is replaced by its x
coordinate before the addition. This theorem consumes a relation, not bytes
or a native verifier bit claiming witness extraction. -/
theorem RowAt.concreteNullifier {m p plan es u} {use : AcceptedUse m p plan es u}
    {j effect action row w other} (scope : RowAt use j effect action row)
    (rel : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w) :
    effect.nullifier = encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld) := by
  have nf := scope.fields.nullifier
  rw [scope.effect_eq, rel.nullifierIntegrity, Nullifier.derive_eq] at nf
  apply BitVec.eq_of_toNat_eq
  exact ((decodeBase_eq_some_iff _ _).mp nf).trans (encodeBase_value _).symm

def concreteKey (w : AuxiliaryInputs) : Hash32 := encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld)

theorem RowAt.concreteBytes {m p plan es u} {use : AcceptedUse m p plan es u}
    {j effect action row w other} (scope : RowAt use j effect action row)
    (rel : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w) :
    (nullifierSite u.ordinal j effect).field.span.extract u.tx.cursor.bytes = (concreteKey w).toWireBytes := by
  rw [scope.nullifier_wire, scope.concreteNullifier rel]
  rfl

/-- Positional lookup at an insertion in one owning connected trace. -/
def InsertedAt (pool : Pool) (past : Branch.Path) (recent : List Acceptance.Occurrence)
    (position : Nat) (w : AuxiliaryInputs) : Prop :=
  (keys pool (Branch.occurrences past) recent)[position]? = some (concreteKey w)

theorem InsertedAt.extend {pool past recent position w} (atPosition : InsertedAt pool past recent position w)
    (later : List Acceptance.Occurrence) : InsertedAt pool past (later ++ recent) position w := by
  unfold InsertedAt keys at *
  rw [extend_append]
  induction later with
  | nil => exact atPosition
  | cons head tail ih =>
    change ((Lifecycle.extend (newKeys pool) (Lifecycle.extend (newKeys pool) (oldKeys pool (Branch.occurrences past)) recent) tail) ++
      newKeys pool head)[position]? = _
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1]

/-- Identical actual preimages cannot occupy different insertion positions.
The comparison is only inside a single certified pool history. -/
theorem exclude_repeat {m pool past recent s pos pos' w w'}
    (parent : Parent m past recent s) (a : InsertedAt pool past recent pos w)
    (b : InsertedAt pool past recent pos' w') (same : preimage w = preimage w') : pos = pos' := by
  have eq := congrArg (fun x : Zcash.Chain.Historical.Lifecycle.Preimage =>
    encodeBase (Nullifier.derive x.nk x.rho x.psi x.cm)) same
  change concreteKey w = concreteKey w' at eq
  change _ = some (concreteKey w) at a
  rw [eq] at a
  exact ((parent.inventory pool).2.getElem?_inj (List.getElem?_eq_some_iff.mp a).1).mp (a.trans b.symm)

/-- Opening equality does not imply equality of the secret key. Keep it,
and defined note commitment, as independent hypotheses. -/
theorem exclude_same_note {m pool past recent s pos pos' w w' i i' other rev rev'}
    (parent : Parent m past recent s) (a : InsertedAt pool past recent pos w)
    (b : InsertedAt pool past recent pos' w')
    (first : ActionRelation Pallas.group (Nullifier.primitives other) rev i w)
    (second : ActionRelation Pallas.group (Nullifier.primitives other) rev' i' w')
    (defined : w.oldCommitment (Nullifier.primitives other) ≠ none) (note : old w = old w')
    (authority : w.nk = w'.nk) : pos = pos' :=
  exclude_repeat parent a b (same_preimage first second defined note authority)

variable {m q child build c work replies authorized trees mmr past recent u j effect action row}
  {parent : Parent m past recent q.before} {step : Transition m q child build c work replies authorized trees mmr}
  {use : AcceptedUse m c.prepared work.plan replies.shielded u}

/-- Even the model-only theorem uses the actual selected public row, and
retains the physical nullifier, commitment and authorization of disabled Actions. -/
theorem ScopeAt.relation (selected : ScopeAt parent step use j effect action row)
    {other w} (rel : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w) :
    let pool := historicalPool u.action.pool
    let pos := candidateIndex pool work.effects.rows u.ordinal j
    let occurrence : Acceptance.Occurrence := ⟨q,c.prepared.proposal.rows,work.effects.rows,c.prepared.block,child⟩
    effect.nullifier = concreteKey w ∧
    Insertion pool q.before child (keys pool (Branch.occurrences past) recent) work.effects.rows pos (concreteKey w) ∧
    InsertedAt pool past (occurrence :: recent) ((keys pool (Branch.occurrences past) recent).length + pos) w ∧
    (Zcash.Transaction.V7.Shielded.Protocol.enableSpends use.rows.flags = false → w.oldValue = 0) ∧
    (Zcash.Transaction.V7.Shielded.Protocol.enableOutputs use.rows.flags = false → w.newValue = 0) ∧
    (restriction u.action.pool use.rows.flags = true → w.SameReceiver) := by
  intro pool pos occurrence
  have key := selected.selection.concreteNullifier rel
  change effect.nullifier = concreteKey w at key
  refine ⟨key,key ▸ selected.insert,?_,?_,?_,?_⟩
  · change ((keys pool (Branch.occurrences past) recent) ++ newKeys pool occurrence)[
      (keys pool (Branch.occurrences past) recent).length + pos]? = some (concreteKey w)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    change (ShieldedState.Inventory.keys (statePool pool) work.effects.rows)[pos]? = _
    simp only [ShieldedState.Inventory.keys, List.getElem?_map]
    rw [selected.nullifier, Option.map_some]
    exact congrArg some key
  · rw [← selected.selection.fields.spend]
    exact rel.oldValue_of_disabled
  · rw [← selected.selection.fields.output]
    exact rel.newValue_of_disabled
  · intro yes
    exact rel.sameReceiver_of_restricted rfl (selected.selection.fields.cross.trans (congrArg some yes))

private theorem ordered_at {α β : Type} {rel : α → β → Prop} {xs ys} (ordered : OrderedActions rel xs ys)
    {j : Nat} {row : α} (atRow : xs[j]? = some row) : ∃ w, ys[j]? = some w ∧ rel row w := by
  induction ordered generalizing j with
  | nil => simp at atRow
  | cons head _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj atRow
      exact ⟨_,rfl,head⟩
    | succ j => exact ih atRow

/-- Zero value waives membership, not public effects. For a spend the source
cut is the one justified by the same accepted-use scope; no present-leaf
condition is accepted as input. -/
theorem ScopeAt.origin (selected : ScopeAt parent step use j effect action row)
    {other w} (rel : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w)
    (compatible : CompressionAgreement m.sinsemilla (Nullifier.primitives other)) :
    w.oldValue = 0 ∨
      ∃ old suffix, AnchorCut m past recent (historicalPool u.action.pool) (encodeBase row.anchor) old suffix ∧
        (Creation (historicalPool u.action.pool) old suffix w.path.position.toNat (encodeBase w.cmOld.extract) ∨
          OriginFailure m.sinsemilla (Nullifier.primitives other) (historicalPool u.action.pool) old suffix w) := by
  by_cases zero : w.oldValue = 0
  · exact .inl zero
  · obtain ⟨old,suffix,cut⟩ := selected.anchor
    exact .inr ⟨old,suffix,cut,origin_or_failure cut compatible rel zero⟩

/-- Preserve the actual returned list and the classified failure of *this*
producer. A proof checker on any other instance or same-length bundle is not enough. -/
theorem ScopeAt.alternatives (selected : ScopeAt parent step use j effect action row)
    (ok : FormalUse use) {f : Family use.input} {other : Primitives} (linked : Matches use.supported f) :
    (∃ ws, Extracted use.input f (Nullifier.primitives other) ws ∧
      ∃ w, ws[j]? = some w ∧ ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w ∧
        effect.nullifier = concreteKey w) ∨ Zcash.Primitives.Ironwood.Deployment.Failure f := by
  rcases linked.alternatives ok.formal (poseidonCompatible other) with ⟨ws, extracted⟩ | failure
  · obtain ⟨w, atWitness, rel⟩ := ordered_at extracted.ordered selected.selection.publicAt
    exact .inl ⟨ws,extracted,w,atWitness,rel,selected.selection.concreteNullifier rel⟩
  · exact .inr failure

/-- Opt-in application to an installed protocol-derived Action. The hashed
arguments, exact original bytes, actual installed insertion, and origin
alternative are consequences of the *one* witness selected from the formal
producer's ordered output. Local verification stays public and deterministic. -/
theorem consume {protocol : Meaning} {q child build c work replies authorized trees mmr past recent u j effect action row}
    {parent : Parent (ProtocolSinsemilla.meaning protocol) past recent q.before}
    {step : Transition (ProtocolSinsemilla.meaning protocol) q child build c work replies authorized trees mmr}
    {use : AcceptedUse (ProtocolSinsemilla.meaning protocol) c.prepared work.plan replies.shielded u}
    (selected : ScopeAt parent step use j effect action row)
    (passed : use.input.check use.supported postNu63 = true)
    {f : Family use.input} {other : Primitives} (linked : Matches use.supported f) :
    let pool := historicalPool u.action.pool
    (∃ ws, Extracted use.input f (Nullifier.primitives other) ws ∧
      ∃ w, ws[j]? = some w ∧
        ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w ∧
        (nullifierSite u.ordinal j effect).field.span.extract u.tx.cursor.bytes = (concreteKey w).toWireBytes ∧
        Insertion pool q.before child (keys pool (Branch.occurrences past) recent) work.effects.rows
          (candidateIndex pool work.effects.rows u.ordinal j) (concreteKey w) ∧
        (w.oldValue = 0 ∨
          ∃ old suffix, AnchorCut (ProtocolSinsemilla.meaning protocol) past recent pool (encodeBase row.anchor) old suffix ∧
            (Creation pool old suffix w.path.position.toNat (encodeBase w.cmOld.extract) ∨
              OriginFailure Sinsemilla.tree (Nullifier.primitives other) pool old suffix w))) ∨
      Zcash.Primitives.Ironwood.Deployment.Failure f := by
  intro pool
  rcases selected.alternatives (use.check_iff.mp passed) linked with ⟨ws,extracted,w,atWitness,rel,_⟩ | failure
  · exact .inl ⟨ws,extracted,w,atWitness,rel,selected.selection.concreteBytes rel,
      (selected.relation rel).2.1,selected.origin rel (protocol_compression other)⟩
  · exact .inr failure

/-- A modern creator's intended relation is tied to a separate actual
resolved Action at the identified position. The creator and spender retain
distinct inputs and auxiliary witnesses. -/
theorem CreationRow.modern_opening
    {pool e index site i j effect resolved m p plan es u creatorEffect creatorAction creatorInput creatorAux spendInput w other}
    {creatorUse : AcceptedUse m p plan es u}
    (creation : CreationRow pool e index site i j effect resolved)
    (original : e.rows = p.proposal.rows)
    (ordinal : u.ordinal = i) (owner : historicalPool u.action.pool = pool)
    (body : u.resolved.frame.body = .modern u.view u.roots)
    (creatorRow : RowAt creatorUse j creatorEffect creatorAction creatorInput)
    (oldLeaf : site.field.value = encodeBase w.cmOld.extract)
    (creator : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 creatorInput creatorAux)
    (spender : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 spendInput w) :
    (created creatorInput creatorAux = old w ∧ w.oldCommitment (Nullifier.primitives other) = some w.cmOld ∧
      w.rhoOld = creatorInput.nullifier) ∨ OpeningFailure (Nullifier.primitives other) creatorInput creatorAux w := by
  have resolvedAt := creation.transaction
  rw [original, ← ordinal, creatorUse.resolvedAt] at resolvedAt
  have same := Option.some.inj resolvedAt
  have physical := creation.original
  rw [← same, ← owner] at physical
  have atEffect : (originalActions (historicalPool u.action.pool) u.resolved)[j]? = some creatorEffect := by
    unfold originalActions
    rw [body]
    cases hp : u.action.pool with
    | orchard =>
      have region := creatorUse.source.region
      rw [hp] at region
      change u.view.shielded.orchard = some u.action.source at region
      simpa [historicalPool, region] using creatorRow.effectAt
    | ironwood =>
      have region := creatorUse.source.region
      rw [hp] at region
      change u.view.shielded.ironwood = some u.action.source at region
      simpa [historicalPool, region] using creatorRow.effectAt
  have sameEffect := Option.some.inj (atEffect.symm.trans physical)
  have field := creatorRow.fields.cmx
  rw [creatorRow.effect_eq, sameEffect] at field
  have cmx : effect.cmx = encodeBase w.cmOld.extract := by
    simpa only [creation.interval, commitmentSite, ShieldedState.fieldAt] using oldLeaf
  rw [cmx, decodeBase_encodeBase, Option.some.injEq] at field
  exact opening_or_failure creator spender field.symm

/-- A historical creator must be the same indexed original accepted Action
and have its own revision's intended ordered relation. This theorem does not
offer extraction for the insecure historical circuit. -/
theorem historical_opening {h past pool oldBlocks event w spendInput other edge proof} {call : Call}
    {owner : Zcash.Chain.Historical.Witness.Counterexample pool oldBlocks 0 oldBlocks.length event.action.nullifier}
    {site : Zcash.Chain.Historical.Lifecycle.Site edge pool}
    (cut : (Branch.occurrences past).take oldBlocks.length = oldBlocks)
    (position : (ShieldedHistory.events pool oldBlocks)[w.path.position.toNat]? = some event)
    (edgeAt : past.records.reverse[owner.blockIndex]? = some edge)
    (owns : owner.event = event) (identified : site.event = event)
    (commitment : event.action.commitment = encodeBase w.cmOld.extract)
    (auth : Zcash.Chain.Historical.Lifecycle.Authorized h (localModel (Nullifier.primitives other) proof) site call)
    {ws : List AuxiliaryInputs}
    (ordered : OrderedActions (ActionRelation Pallas.group (Nullifier.primitives other) call.source.revision)
      (call.plan.actions.map ActionAuthorization.ActionUse.inputs) ws)
    (spender : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 spendInput w) :
    Branch.occurrence edge = owner.occurrence ∧ site.event = owner.event ∧
    (ShieldedHistory.events pool oldBlocks)[w.path.position.toNat]? = some site.event ∧
    pool.revision edge.result.prepared.era = some call.source.revision ∧
    ∃ aux, ws[site.index]? = some aux ∧
      ((created call.use.inputs aux = old w ∧ w.oldCommitment (Nullifier.primitives other) = some w.cmOld ∧
        w.rhoOld = call.use.inputs.nullifier) ∨ OpeningFailure (Nullifier.primitives other) call.use.inputs aux w) := by
  have origin := (congrArg (fun xs : List CheckedHistory.AcceptedOccurrence => xs[owner.blockIndex]?) cut).trans owner.atBlock
  have inside := owner.upper
  rw [List.getElem?_take_of_lt inside, Branch.occurrences, List.getElem?_map, edgeAt, Option.map_some] at origin
  have row : (call.plan.actions.map ActionAuthorization.ActionUse.inputs)[site.index]? = some call.use.inputs := by
    rw [List.getElem?_map, auth.selected, Option.map_some]
  obtain ⟨aux, atAux, rel⟩ := ordered_at ordered row
  have cmx := auth.commitment
  have word : site.action.commitment = event.action.commitment := congrArg (·.action.commitment) identified
  rw [word, commitment, decodeBase_encodeBase, Option.some.injEq] at cmx
  exact ⟨Option.some.inj origin, identified.trans owns.symm, by rwa [identified], auth.signature.1, aux, atAux,
    opening_or_failure rel spender cmx.symm⟩

/-- Explicit event exclusion chooses the same ordered extraction and combines
it with the original selected delta. The binding semantics and its security
conditions remain separate from deterministic verification. -/
theorem ScopeAt.excluded (selected : ScopeAt parent step use j effect action row) (ok : FormalUse use)
    {f : Family use.input} {other : Primitives} (linked : Matches use.supported f) (events : Exclusions f)
    (application : m.group = Pallas.group) :
    ∃ ws, Extracted use.input f (Nullifier.primitives other) ws ∧
      (∃ w, ws[j]? = some w ∧ ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row w ∧
        effect.nullifier = concreteKey w) ∧
      ∀ {sem : ActionSemanticAlgorithms} {T : Type} (t : T),
        (m.shielded.meaning (u.job c.prepared) ⟨.binding,
          .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
          sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
            u.action.binding.message u.action.binding.signature) →
        BindingConditions m.group (Nullifier.primitives other) sem u.action
          (bindingKey m.group u.action use.input.actions) ws t →
        (ShieldedState.events u.resolved).balance (statePool (historicalPool u.action.pool)) = totalNet ws := by
  obtain ⟨ws, extracted, fee⟩ := ok.extraction linked (poseidonCompatible other) events application
  obtain ⟨w, atWitness, rel⟩ := ordered_at extracted.ordered selected.selection.publicAt
  exact ⟨ws,extracted,⟨w,atWitness,rel,selected.selection.concreteNullifier rel⟩,
    fun t binding conditions => selected.balance.trans (fee t binding conditions)⟩

end Zcash.Experimental.NU8.Acceptance.Lifecycle

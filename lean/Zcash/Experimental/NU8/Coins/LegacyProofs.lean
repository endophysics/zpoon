module

public import Zcash.Experimental.NU8.Coins.CompositionProofs
public import Zcash.Chain.Historical.UtxoBytesProofs
public import Zcash.Validation.Historical.PoolEffectsProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Coins

open Zcash.Types Zcash.Encoding.Fields Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives

/-- The retained historical output is embedded without changing any source field.
`none` identifies a parent entry, not a fabricated candidate occurrence. -/
def embedLegacy (u : Utxo) : Coin :=
  ⟨u.point, .legacy ⟨u.output.value, u.output.scriptPubKey⟩,
    u.originHeight, u.coinbase, u.originVersion, none⟩

def legacyInput (i : TxInput) : Input := ⟨i.point, .legacy, i.sequence⟩

def legacyOutput : Payload → Option Zcash.Validation.Historical.Output
  | .legacy o => some ⟨o.value, o.scriptPubKey⟩
  | .pq _ => none

/-- Agreement is extensional and includes both directions, so an imported
map cannot contain extra entries, including PQ entries. -/
def LegacyTableAgree (old : UtxoTable) (typed : Table) : Prop :=
  ∀ (key : OutPoint) (coin : Coin), typed[key]? = some coin ↔
    ∃ u, old[key]? = some u ∧ embedLegacy u = coin

theorem embedLegacy_injective : Function.Injective embedLegacy := by
  intro a b eq
  cases a with
  | mk ap ao ah ac av =>
    cases b with
    | mk bp bo bh bc bv =>
      cases ao; cases bo
      simp_all [embedLegacy]

/-- The cut and tip are bound to the very state certified by the historical
history, rather than merely to a supplied table with plausible metadata. -/
def CertifiedImport (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) (state : State) (parent : Parent) (typed : Table) : Prop :=
  CertifiedParent sha hash blocks state ∧
  Fees.Selected state.profile parent.economics.cut ∧
  parent.economics.cut.profile = state.profile.profileSha256 ∧
  parent.economics.cut.parent = state.height ∧
  parent.economics.cut.height = state.height + 1 ∧
  parent.economics.cut.parentId = state.tip.toWireBytes ∧
  (∀ key coin, typed[key]? = some coin ↔ (key, coin) ∈ parent.entries) ∧
  LegacyTableAgree state.utxos typed

/-- Every imported entry is exactly a live, original historical output at the
certified cut, and every such output is represented. This says nothing about
external authentication of the recorded history or ledger balances. -/
theorem CertifiedImport.original_inventory {sha : Sha256.Interpretation}
    {hash : Blake2b256.Interpretation} {blocks : List RecordedBlock} {state : State}
    {parent : Parent} {typed : Table} (cert : CertifiedImport sha hash blocks state parent typed) :
    ∃ events, HistoryTrace state.profile.consensus blocks events ∧
      Zcash.Validation.Historical.UtxoProvenance.Inventory events state.utxos ∧ ∀ key coin,
        typed[key]? = some coin ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          embedLegacy origin.coin = coin ∧ OriginalRecordedCreator sha hash blocks state origin := by
  obtain ⟨historical, _, _, _, _, _, _, agree⟩ := cert
  obtain ⟨events, history, inventory, original⟩ := historical.original_inventory
  refine ⟨events, history, inventory, ?_⟩
  intro key coin
  rw [agree key coin]
  constructor
  · rintro ⟨u, found, eq⟩
    obtain ⟨origin, live, point, same, source⟩ := (original key u).mp found
    exact ⟨origin, live, point, same ▸ eq, source⟩
  · rintro ⟨origin, live, point, eq, source⟩
    exact ⟨origin.coin, (original key origin.coin).mpr ⟨origin, live, point, rfl, source⟩, eq⟩

/-- The same correspondence for the actual imported entry list. -/
theorem CertifiedImport.original_entries {sha : Sha256.Interpretation}
    {hash : Blake2b256.Interpretation} {blocks : List RecordedBlock} {state : State}
    {parent : Parent} {typed : Table} (cert : CertifiedImport sha hash blocks state parent typed) :
    ∃ events, HistoryTrace state.profile.consensus blocks events ∧
      Zcash.Validation.Historical.UtxoProvenance.Inventory events state.utxos ∧ ∀ key coin,
        (key, coin) ∈ parent.entries ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          embedLegacy origin.coin = coin ∧ OriginalRecordedCreator sha hash blocks state origin := by
  obtain ⟨events, history, inventory, original⟩ := cert.original_inventory
  refine ⟨events, history, inventory, ?_⟩
  intro key coin
  exact (cert.2.2.2.2.2.2.1 key coin).symm.trans (original key coin)

/-- Only the import at the actual retained cut upgrades relative resolution
to historical provenance. A candidate-created predecessor remains separate. -/
theorem submit_certified {sha hash blocks state p q out typed}
    (ok : (submit p q).2 = .ok out)
    (cert : CertifiedImport sha hash blocks state q.parent typed) :
    ∃ events, HistoryTrace state.profile.consensus blocks events ∧
      Zcash.Validation.Historical.UtxoProvenance.Inventory events state.utxos ∧
      ∀ r ∈ out.rows, ∀ c ∈ r.spent,
        (∃ origin, Live events origin ∧ origin.coin.point = c.point ∧
          embedLegacy origin.coin = c ∧ OriginalRecordedCreator sha hash blocks state origin) ∨
        Earlier q.parent.economics.cut.height (Original q.parameters) q.transactions out.rows r c := by
  obtain ⟨events, history, inventory, original⟩ := cert.original_entries
  obtain ⟨_, imported, resolved⟩ := submit_inventory ok
  refine ⟨events, history, inventory, ?_⟩
  intro r member c spent
  exact (resolved.origin r member c spent).imp_left fun live =>
    (original c.point c).mp ((imported.lookup c.point c).mp live)

/-- Erasure preserves the exact embedding, including on an absent key. -/
theorem LegacyTableAgree.erase {old : UtxoTable} {typed : Table}
    (agree : LegacyTableAgree old typed) (point : OutPoint) :
    LegacyTableAgree (old.erase point) (typed.erase point) := by
  intro key coin
  simp only [Std.TreeMap.getElem?_erase]
  split
  · simp
  · exact agree key coin

/-- Local representability is a domain condition on entries, not an ancestry
claim. Historical resolution itself supplies lookup, ordering and maturity. -/
def LegacyRepresentable (old : UtxoTable) : Prop :=
  ∀ (key : OutPoint) (u : Utxo), old[key]? = some u → I64InRange u.output.value ∧
    u.output.scriptPubKey.size ≤ maxCompactSize64

theorem LegacyRepresentable.erase {old : UtxoTable} (valid : LegacyRepresentable old)
    (point : OutPoint) : LegacyRepresentable (old.erase point) := by
  intro key u found
  rw [Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · exact valid key u found

open Zcash.Upgrades.Historical

/-- Raw fields above two need not be modern. The selected historical source
format, not the number alone, determines whether Overwinter was active. -/
private theorem historical_version {co : Consensus} {height : Nat} {era : Era} {tx : Transaction}
    (selected : sourceEraAt co height = some era) (format : SourceTransactionFormat era tx) :
    0 < tx.version ∧ tx.version < 2^31 ∧
      (tx.version = 7 → activeAt co.activations.overwinter height = false) := by
  cases era <;> simp only [SourceTransactionFormat] at format <;> try omega
  refine ⟨format.2.1.1,format.2.1.2,fun _ => ?_⟩
  have same : activeAt co.activations.overwinter height =
      sourceActiveAt co.activations.overwinter height := by
    cases co.activations.overwinter <;> rfl
  rw [same]
  cases active : sourceActiveAt co.activations.overwinter height with
  | false => rfl
  | true =>
    have choice {α : Type} {p : Prop} [Decidable p] {x y z : α} :
        ((if p then x else y) = z) ↔ (p ∧ x = z) ∨ (¬p ∧ y = z) := by
      by_cases h : p <;> simp [h]
    cases params : co.nu7 <;> simp [sourceEraAt, active, params, choice] at selected

/-- Preserve the actual keys and all the stored fields, in canonical map order. -/
def legacyEntries (old : UtxoTable) : List (OutPoint × Coin) :=
  old.toList.map fun (k,u) => (k,embedLegacy u)

private theorem import_entries {co cut} {entries : List (OutPoint × Coin)}
    (distinct : (entries.map Prod.fst).Nodup)
    (valid : ∀ k c, (k,c) ∈ entries → LocalEntry co cut k c) :
    ∃ t, Imported co cut entries t := by
  induction entries with
  | nil => exact ⟨_, .nil⟩
  | cons pair rest ih =>
    rcases pair with ⟨key,coin⟩
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨t,loaded⟩ := ih tail (fun k c mem => valid k c (List.mem_cons_of_mem _ mem))
    refine ⟨_, .cons (valid key coin (by simp)) loaded ?_⟩
    cases found : t[key]? with
    | none => rfl
    | some c =>
      exact (absent (List.mem_map.mpr ⟨(key,c),(loaded.lookup key c).mp found,rfl⟩)).elim

/-- Construct the import from independently selected formats and historical
output slots. This does not require successful component execution, or claim
that the given creators are members of an authenticated history. -/
theorem load_legacy {co : Consensus} {cut : Fees.Cut} {old : UtxoTable}
    (indexed : SourceUtxoIndex old) (money : SourceStoredMoney co old)
    (bounds : LegacyRepresentable old)
    (sources : ∀ (k : OutPoint) u, old[k]? = some u → k.isNull = false ∧ u.originHeight < cut.height ∧
      ∃ (era : Era) (tx : Transaction) (origin : Creation),
        sourceEraAt co u.originHeight = some era ∧ SourceTransactionFormat era tx ∧
        CreatedBy u.originHeight origin.location.transaction (origin.location.transaction == 0) tx origin ∧
        origin.coin = u) :
    ∃ t, load co cut (legacyEntries old) = .ok t ∧ LegacyTableAgree old t := by
  have distinct : ((legacyEntries old).map Prod.fst).Nodup := by
    unfold legacyEntries
    rw [List.map_map]
    change (old.toList.map Prod.fst).Nodup
    rw [Std.TreeMap.map_fst_toList_eq_keys]
    exact Std.TreeMap.nodup_keys
  have entries (k : OutPoint) (c : Coin) :
      (k,c) ∈ legacyEntries old ↔ ∃ u, old[k]? = some u ∧ embedLegacy u = c := by
    simp [legacyEntries, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    exact ⟨fun ⟨_,u,h,rfl,e⟩ => ⟨u,h,e⟩,fun ⟨u,h,e⟩ => ⟨k,u,h,rfl,e⟩⟩
  have valid : ∀ k c, (k,c) ∈ legacyEntries old → LocalEntry co cut k c := by
    intro k c mem
    obtain ⟨u,found,rfl⟩ := (entries k c).mp mem
    obtain ⟨nonnull,prior,era,tx,origin,selected,format,made,coin⟩ := sources k u found
    obtain ⟨index,output,room,_,keep,built⟩ := made
    have raw : u.originVersion = tx.version := by rw [← coin,built]; rfl
    have script : SourceSpendable u.output := by rw [← coin,built]; exact keep
    obtain ⟨pos,upper,alias⟩ := historical_version selected format
    refine ⟨(indexed k u found).symm,nonnull,?_,?_,prior,rfl,?_,?_,?_,?_⟩
    · exact (show 0 < u.originVersion by rwa [raw])
    · exact (show u.originVersion < 2^31 by rwa [raw])
    · exact script
    · exact ⟨money k u found,(bounds k u found).1,(bounds k u found).2⟩
    · intro pq; contradiction
    · intro seven
      exact Or.inr ⟨rfl,alias (raw.symm.trans seven)⟩
  obtain ⟨t,imported⟩ := import_entries distinct valid
  exact ⟨t,(load_iff ..).mpr imported,fun k c => (imported.lookup k c).trans (entries k c)⟩

/-- Recover format admission at the creator's own height using the profile
preserved by every later source transition. -/
private theorem creator_format {blocks state} (history : ProjectedHistory blocks state)
    {occ : RecordedBlock} (recorded : occ ∈ blocks) {tx : Transaction}
    (member : tx ∈ occ.block.transactions) :
    ∃ era, sourceEraAt state.profile.consensus occ.height = some era ∧
      SourceTransactionFormat era tx := by
  induction history with
  | genesis => contradiction
  | @step blocks before block receivedAt prepared receipts after raw _ step ih =>
    obtain ⟨_,_,rules⟩ := step.completion
    obtain ⟨_,_,_,_,_,_,_,_,_,effects,_⟩ := rules
    have profile : after.profile = before.profile :=
      effects.1.trans (congrArg State.profile step.binding.1)
    rw [profile]
    rcases List.mem_append.mp recorded with earlier | last
    · exact ih earlier
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨prepared.era,step.admission.eraSelected,(step.transactions tx member).2.1⟩

/-- At a certified parent the byte-bound history itself supplies the slot,
era, raw version, spendability, prior height, key and monetary domain.
Only representation, non-null keys and the matching import cut remain. -/
theorem load_certified {sha hash blocks state} {parent : Parent}
    (history : CertifiedParent sha hash blocks state)
    (selected : Fees.Selected state.profile parent.economics.cut)
    (height : parent.economics.cut.parent = state.height)
    (next : parent.economics.cut.height = state.height + 1)
    (tip : parent.economics.cut.parentId = state.tip.toWireBytes)
    (entries : parent.entries = legacyEntries state.utxos)
    (bounds : LegacyRepresentable state.utxos)
    (nonnull : ∀ (k : OutPoint) u, state.utxos[k]? = some u → k.isNull = false) :
    ∃ t, load state.profile.consensus parent.economics.cut parent.entries = .ok t ∧
      CertifiedImport sha hash blocks state parent t := by
  obtain ⟨_,_,_,original⟩ := history.original_inventory
  have usable := load_legacy (cut := parent.economics.cut) history.invariant.indexed
    history.invariant.storedMoney bounds
  have loaded : ∃ t, load state.profile.consensus parent.economics.cut (legacyEntries state.utxos) =
      .ok t ∧ LegacyTableAgree state.utxos t := by
    apply usable
    intro k u found
    obtain ⟨origin,_,_,coin,_,occ,tx,_,recorded,_,loc,prior,_,atTx,_,_,made,_⟩ :=
      (original k u).mp found
    obtain ⟨era,selectedEra,format⟩ := creator_format history.projected
      (List.mem_of_getElem? recorded) (List.mem_of_getElem? atTx)
    have created : u.originHeight = origin.location.height := by
      obtain ⟨_,_,_,_,_,built⟩ := made
      exact (congrArg Utxo.originHeight coin.symm).trans
        (congrArg (fun x : Creation => x.coin.originHeight) built)
    refine ⟨nonnull k u found,by omega,era,tx,origin,?_,format,?_,coin⟩
    · rwa [created,loc]
    · rwa [created]
  rw [← entries] at loaded
  obtain ⟨t,ok,agree⟩ := loaded
  exact ⟨t,ok,history,selected,selected.1,height,next,tip,((load_iff ..).mp ok).lookup,agree⟩

/-- The historical source trace with the full ordered UTXOs made explicit.
The checked total and coinbase aggregate are the historical ones. -/
inductive LegacySourceCoins (co : Consensus) (height : Nat) :
    UtxoTable → List TxInput → UtxoTable → List Utxo →
      List Zcash.Validation.Historical.Output → Int → Bool → Prop where
  | empty (table) : LegacySourceCoins co height table [] table [] [] 0 false
  | spend {table input inputs after us previous total flag u amount} :
      SourceInputOrigin table input u → SourceMature co height u →
      LegacySourceCoins co height (table.erase input.point) inputs after us previous total flag →
      sourceCheckedAdd co u.output.value total = some amount →
      LegacySourceCoins co height table (input :: inputs) after (u :: us)
        (u.output :: previous) amount (flag || u.coinbase)

/-- The witness is produced from actual ordered historical resolution. It
retains each full UTXO rather than reconstructing metadata from output values. -/
theorem SourceResolvedInputs.toTyped {co : Consensus} {height : Nat}
    {old after : UtxoTable} {inputs : List TxInput} {previous : List Zcash.Validation.Historical.Output}
    {total : Int} {flag : Bool}
    (source : SourceResolvedInputs co height old inputs after previous total flag)
    {typed : Table} (agree : LegacyTableAgree old typed)
    (valid : LegacyRepresentable old)
    (nonnull : ∀ i ∈ inputs, i.point.isNull = false) :
    ∃ typedAfter coins us,
      LegacySourceCoins co height old inputs after us previous total flag ∧
      coins = us.map embedLegacy ∧
      Consumption co height typed (inputs.map legacyInput) typedAfter coins ∧
      LegacyTableAgree after typedAfter ∧
      (∀ c ∈ coins, ∃ u, embedLegacy u = c) ∧
      coins.map (fun c => legacyOutput c.payload) = previous.map some ∧
      coins.map (fun c => c.payload.value) = previous.map Zcash.Validation.Historical.Output.value ∧
      (coins.map (fun c => c.coinbase)).foldr (· || ·) false = flag ∧
      total = (coins.map fun c => c.payload.value).sum := by
  induction source generalizing typed with
  | empty table =>
      exact ⟨typed, [], [], .empty _, rfl, .nil _, agree, by simp, rfl, rfl, rfl, rfl⟩
  | @spend table input inputs after previous total flag u amount origin mature rest added ih =>
      have nonnullHead := nonnull input (by simp)
      have nonnullTail : ∀ i ∈ inputs, i.point.isNull = false := by
        intro i mem; exact nonnull i (by simp [mem])
      have fields := valid input.point u origin.1
      obtain ⟨typedAfter, coins, us, trace, embedded, consumed, finalAgree, legacy, outputs, values, flags, sum⟩ :=
        ih (agree.erase input.point) (valid.erase input.point) nonnullTail
      have lookup : typed[input.point]? = some (embedLegacy u) :=
        (agree input.point (embedLegacy u)).mpr ⟨u, origin.1, rfl⟩
      refine ⟨typedAfter, embedLegacy u :: coins, u :: us,
        .spend origin mature trace added, ?_, ?_, finalAgree, ?_, ?_, ?_, ?_, ?_⟩
      · simp [embedded]
      · apply Consumption.cons lookup nonnullHead
        · simpa [Matched, legacyInput, embedLegacy, Payload.kind, Payload.value] using (And.intro origin.2 fields)
        · simpa [embedLegacy, SourceMature] using mature
        · exact consumed
      · intro c member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · exact ⟨u, rfl⟩
        · exact legacy c member
      · simpa [embedLegacy, legacyOutput] using congrArg (List.cons (some u.output)) outputs
      · simpa [embedLegacy, Payload.value] using congrArg (List.cons u.output.value) values
      · simp only [List.map_cons, List.foldr_cons, embedLegacy] at *
        rw [flags, Bool.or_comm]
      · simp only [List.map_cons, List.sum_cons, embedLegacy, Payload.value]
        rw [Zcash.Validation.Historical.PoolEffects.checkedAdd_eq added, sum]
        rfl

end Zcash.Experimental.NU8.Coins

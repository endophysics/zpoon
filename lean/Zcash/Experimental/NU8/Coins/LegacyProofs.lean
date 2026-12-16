import Zcash.Experimental.NU8.Coins.CompositionProofs
import Zcash.Chain.Historical.UtxoBytesProofs
import Zcash.Validation.Historical.PoolEffectsProofs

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

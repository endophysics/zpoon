module

public import Zcash.Validation.Historical.RedJubjub.Composition
public import Zcash.Pools.Sapling.Statement.JubjubOrder
import all Zcash.Chain.Historical.SaplingBalanceProofs

@[expose] public section

namespace Zcash.Validation.Historical.RedJubjub

open Zcash.Pools.Sapling.Statement Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger Zcash.Accounting.PoolEffects
open SaplingAuthorization UtxoProvenance
open ActionAuthorization (TxView)

/-- The locally derived binding key is a full-group point, even when it
has torsion or is the identity. No admission restriction on that key. -/
theorem Use.originalBinding {result raw source receipt checked}
    (use : Use result raw source receipt checked) :
    checked.plan.bindingKey.WellFormed ∧
    Primitives.RedJubjub.verify .binding checked.plan.bindingKey.representation.toWireBytes
      checked.plan.message.val (source.bindingSig.extract raw) = true := by
  have valid := use.sourcePlan.binding_wellFormed Jubjub.laws
  refine ⟨valid, (Primitives.RedJubjub.verify_iff _ _ _ _).mpr ⟨⟨_, valid⟩, rfl, ?_⟩⟩
  exact (Primitives.RedJubjub.verifyPoint_iff _ _ _ _).mp ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr use.bindingSignature)

/-- Literal-profile verification above needs no assumption about FindGroupHash.
At the protocol boundary alone, name the exact generator identification. -/
theorem Use.protocol {result raw source receipt checked} {primitives : Primitives} {findGroupHash}
    (use : Use result raw source receipt checked) (bases : primitives.ProtocolBases group findGroupHash) :
    (∀ (index : Nat) (i : SpendInputs), checked.plan.spends[index]? = some i →
      ∃ span, source.component.spendAuthSigs[index]? = some span ∧
        Primitives.RedJubjub.Valid (findGroupHash "Zcash_G_" "") i.rk checked.plan.message.val (span.extract raw)) ∧
    Primitives.RedJubjub.Valid (findGroupHash "Zcash_cv" "r") checked.plan.bindingKey checked.plan.message.val
      (source.bindingSig.extract raw) ∧
    checked.plan.bindingKey = group.add
      (group.add (group.sum (checked.plan.spends.map (·.cv))) (group.neg (group.sum (checked.plan.outputs.map (·.cv)))))
      (group.neg (group.scale source.balance (findGroupHash "Zcash_cv" "v"))) := by
  rw [← bases.1, ← bases.2.1, ← bases.2.2.1]
  refine ⟨?_, ?_, use.bindingKey⟩
  · intro index i found
    obtain ⟨span, hs, signed⟩ := use.spendSignature found
    exact ⟨span, hs, (Primitives.RedJubjub.verifyPoint_iff _ _ _ _).mp ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr signed)⟩
  · exact (Primitives.RedJubjub.verifyPoint_iff _ _ _ _).mp ((Primitives.RedJubjub.tx_iff _ _ _ _).mpr use.bindingSignature)

/-- Remaining circuit, native proof and extraction interpretations. The two
foreign authorization predicates in the shared proof API are unused; there
is no foreign decoder, group, challenge, or signature interpretation here. -/
structure Model where
  primitives : Primitives
  native : Native
  algorithms : Algorithms
  extraction : Extraction
  findGroupHash : String → String → Point

def Model.balance (m : Model) : BalanceModel where
  primitives := m.primitives
  native := m.native
  algorithms := m.algorithms
  extraction := m.extraction
  red := crypto
  findGroupHash := m.findGroupHash

/-- Only one original receipt, the two Groth16 consequences of validation,
their circuit meanings and the paired extraction/security event. The latter
is conditional, not a way of obtaining a witness from a signature verdict. -/
structure Residual (model : Model) (t : Transcript) : Prop where
  adapter : AdapterMeaning model.native t.receipt
  sound : ProofBatchSound model.native model.algorithms t.source.job t.batch
  proofs : ProofMeaning model.algorithms model.primitives
  extraction : FiniteExtraction group model.primitives crypto model.algorithms model.extraction t
  security : NoEquivocation group model.extraction t

/-- Replacing *both* foreign authorization predicates even by contradictory
predicates leaves all premises of the hidden-value endpoint unchanged. -/
theorem residual_replace {model : Model} {t : Transcript}
    (spend binding : Point → Blake2b256.Digest → ByteArray → Prop) :
    Residual {model with
      algorithms := {model.algorithms with spendAuthorization := spend, bindingAuthorization := binding}} t ↔
      Residual model t := by
  constructor <;> intro ev
  · refine ⟨ev.adapter, ⟨ev.sound.spend, ev.sound.output⟩, ⟨ev.proofs.spend, ev.proofs.output⟩,
      ⟨?_, ev.extraction.binding, ev.extraction.associate⟩, ev.security⟩
    exact fun verified => ev.extraction.proofs ⟨verified.spend, verified.output⟩
  · refine ⟨ev.adapter, ⟨ev.sound.spend, ev.sound.output⟩, ⟨ev.proofs.spend, ev.proofs.output⟩,
      ⟨?_, ev.extraction.binding, ev.extraction.associate⟩, ev.security⟩
    exact fun verified => ev.extraction.proofs ⟨verified.spend, verified.output⟩

theorem Use.hiddenBalance {result raw source receipt checked} {model : Model}
    (use : Use result raw source receipt checked) (events : Residual model (transcript source receipt checked.plan)) :
    ∃ w, HiddenBalance model.balance raw source receipt checked.plan w := by
  have verified := use.verifiedProofs events.adapter events.sound
  have statements := use.statements events.adapter events.sound events.proofs
  obtain ⟨w, pw, ordered⟩ := events.extraction.proofs verified
  have signature : Zcash.Pools.Sapling.Statement.RedJubjub.BindingValid group crypto checked.plan.bindingKey
      checked.plan.message (checked.plan.batch source).bindingSignature := by
    rw [(use.sourcePlan.inventory use.original).2.2.2.2.1]
    exact statements.binding
  obtain ⟨k, pk, cleared⟩ := events.extraction.binding signature
  have pair : Returned model.extraction (transcript source receipt checked.plan) w k :=
    ⟨pw, pk, events.extraction.associate _ _ pw pk⟩
  have key := use.sourcePlan.bindingResidual Jubjub.laws ordered
  have modular := pair.modular Jubjub.laws events.security key cleared
  obtain ⟨ns, no, signed⟩ := use.original.ranges use.sourcePlan ordered
  have zero := residual_eq_zero_of_mod _ _ _ ns no signed modular
  refine ⟨w, verified, statements, ordered, ⟨k, pair, cleared⟩, key, ?_, modular, ?_⟩
  · rw [key]; exact Jubjub.laws.commitSubgroup _ _
  · exact (Int.sub_eq_zero.mp zero).symm

def ResidualAt (model : Model) (result : MixedBlockValidation.Accepted) (raw : ByteArray) (ordinal : Nat) : Prop :=
  ∀ (source : Occurrence) receipt checked, source.job.txIndex = ordinal → Use result raw source receipt checked →
    Residual model (transcript source receipt checked.plan)

/-- The installed balance, history-derived previous outputs, and exact
transaction position apply to the very same locally verified bundle. The
coinbase alternative has no invented input-resolution step. This is a
statement about extracted values, not the separate note-membership claim. -/
theorem Scope.balance {sha pedersen before raw receivedAt result blocks} {ordinal : Nat} {tx : Transaction}
    {transaction : TxView} {model : Model} (step : Scope sha pedersen before raw receivedAt result)
    (history : FixedSaplingHistory sha Blake2b256.hash pedersen blocks before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) (events : ResidualAt model result raw ordinal) :
    ∃ (source : Occurrence) (receipt : Receipt) (checked : Checked source) (w : Witnesses),
      Use result raw source receipt checked ∧ source.transaction = transaction ∧
      source.job.txIndex = ordinal ∧ HiddenBalance model.balance raw source receipt checked.plan w ∧
      tx.saplingBalance = source.balance ∧ tx.saplingBalance = w.net ∧
      (PoolEffects.sourceContributions tx source.job.previousOutputs).sapling.delta = -w.net ∧
      SourceMixedPoolComposition sha Blake2b256.hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta ∧
      SaplingPosition sha Blake2b256.hash blocks before raw result ordinal tx source w.net := by
  obtain ⟨source, receipt, plan, accounted⟩ := step.fixed.accounted history atTx indexed present
  obtain ⟨checked, use, eq⟩ := step.gate.matchUse accounted.use
  subst plan
  obtain ⟨w, hidden⟩ := use.hiddenBalance (events _ _ _ accounted.owner use)
  refine ⟨source, receipt, checked, w, use, accounted.same, accounted.owner, hidden, accounted.balance,
    accounted.balance.trans hidden.balance, ?_, accounted.composition, accounted.ledger, accounted.installed, ?_⟩
  · rw [← hidden.balance]; exact accounted.flow
  · rw [← hidden.balance]; exact accounted.position

/-- All present bundles, even zero-net ones, must be modern and have their
own residual events. Sum the witnesses in the original transaction order. -/
theorem Scope.installed {sha pedersen before raw receivedAt result blocks} {model : Model}
    (step : Scope sha pedersen before raw receivedAt result)
    (history : FixedSaplingHistory sha Blake2b256.hash pedersen blocks before) (covered : ModernSapling result)
    (events : ∀ index, ResidualAt model result raw index) :
    SourceMixedPoolComposition sha Blake2b256.hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ ws, Rows (SaplingEntry model.balance Blake2b256.hash result raw)
        result.commitments.projection.block.transactions.zipIdx ws ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance - (ws.map saplingNet).sum := by
  obtain ⟨composition, ledger⟩ := step.fixed.observation.poolComposition history.mixed.poolHistory.1
  have atSite : ∀ (index : Nat) tx, result.commitments.projection.block.transactions[index]? = some tx →
      ∃ w, SaplingEntry model.balance Blake2b256.hash result raw (tx, index) w := by
    intro index tx found
    cases present : semanticHasSaplingBundle tx with
    | false =>
      have domain := (composition.accepted.transactions tx (List.mem_of_getElem? found)).2.2.2.2.1
      have empty : tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
        simpa [semanticHasSaplingBundle] using present
      exact ⟨none, .absent present ((domain.2.2.resolve_left (fun ne => ne empty.1)).resolve_left
        (fun ne => ne empty.2))⟩
    | true =>
      obtain ⟨view, indexed⟩ := covered index tx found present
      obtain ⟨_, _, _, w, use, _, owner, hidden, serialized, _⟩ :=
        step.balance (transaction := view) history found indexed present (events index)
      exact ⟨some w, .present present owner use.accepted hidden serialized⟩
  obtain ⟨ws, rows⟩ := Rows.collect (xs := result.commitments.projection.block.transactions.zipIdx)
      (R := SaplingEntry model.balance Blake2b256.hash result raw) fun i site h => by
    rw [List.getElem?_zipIdx] at h
    cases found : result.commitments.projection.block.transactions[i]? with
    | none => simp [found] at h
    | some tx =>
      have eq : (tx, i) = site := by simpa [found] using h
      rw [← eq]
      exact atSite i tx found
  refine ⟨composition, ledger, ws, rows, ?_⟩
  rw [composition.composition.installed.sapling, prepared_sapling_delta composition.composition.ordered.source,
    inventory_sum rows, Int.sub_eq_add_neg]

/-- At the selected Spend, the local signature verifies on the same row
as the original nullifier, anchor and proof. Resolving the anchor still needs
the fixed Pedersen history and the initial root, not merely a balance. -/
theorem Scope.spendAt {sha pedersen before raw receivedAt result blocks} {ordinal index : Nat}
    {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
    (step : Scope sha pedersen before raw receivedAt result)
    (history : FixedSaplingHistory sha Blake2b256.hash pedersen blocks before)
    (initial : SaplingTreeValidation.InitialRootAgreement pedersen before.profile)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingSpends[index]? = some spend) :
    SaplingSpendAt sha Blake2b256.hash pedersen blocks before raw result ordinal index tx spend ∧
    ∃ (source : Occurrence) (receipt : Receipt) (checked : Checked source) (i : SpendInputs)
      (proof sig : Zcash.Encoding.Fields.Span),
      Use result raw source receipt checked ∧ source.job.txIndex = ordinal ∧
      checked.plan.spends[index]? = some i ∧ i.nullifier = spend.nullifier ∧ decodeBase spend.anchor = some i.anchor ∧
      source.component.spendProofs[index]? = some proof ∧ source.component.spendAuthSigs[index]? = some sig ∧
      (checked.plan.batch source).spends[index]? = some (spendCall raw i (proof, sig)) ∧
      Primitives.RedJubjub.verifyPoint group.spendBase i.rk checked.plan.message.val (sig.extract raw) = true := by
  obtain ⟨location, source, receipt, plan, i, proof, sig, acct, found, nf, anchor, hp, hs, _, call⟩ :=
    step.fixed.verifiedSpend history initial atTx indexed selected
  obtain ⟨checked, use, eq⟩ := step.gate.matchUse acct.use
  subst plan
  obtain ⟨_, same, verified⟩ := use.spendSignature found
  rw [Option.some.inj (same.symm.trans hs)] at verified
  exact ⟨location, source, receipt, checked, i, proof, sig, use, acct.owner, found, nf, anchor, hp, hs, call,
    (Primitives.RedJubjub.tx_iff _ _ _ _).mpr verified⟩

end Zcash.Validation.Historical.RedJubjub

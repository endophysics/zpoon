import Zcash.Block.Supported.Proofs
import Zcash.Transaction.Supported.LocalityProofs
import Zcash.Validation.Historical.BlockProjectionProofs
import Zcash.Validation.Historical.LegacyBlockProjectionProofs
import Zcash.Validation.Historical.SupportedBlockProjectionExec
import Zcash.Validation.Historical.SupportedProjectionProofs

namespace Zcash.Validation.Historical.SupportedBlockProjection

open Zcash.Encoding.Fields (Cursor Span)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The tail-recursive traversal succeeds precisely for an ordered bounded
projection of every source view, appended after the reversed accumulator. -/
theorem projectTransactionsLoop_iff (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.Supported.View)
    (reversed transactions : List Zcash.Validation.Historical.Transaction) :
    projectTransactionsLoop digests index views reversed = .ok transactions ↔
      ∃ projected, ProjectedTransactions digests views projected ∧
        transactions = reversed.reverse ++ projected := by
  induction views generalizing index reversed transactions with
  | nil =>
      constructor
      · intro decoded
        have equal : reversed.reverse = transactions := by
          simpa [projectTransactionsLoop] using decoded
        exact ⟨[], .nil, by simpa using equal.symm⟩
      · rintro ⟨projected, source, equal⟩
        cases source
        simpa [projectTransactionsLoop] using equal.symm
  | cons view views induction =>
      by_cases bounded : view.outputs.length ≤ UInt32.size
      · constructor
        · intro decoded
          let transaction := Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
            (restrictedCursor view) view bounded
          have tail : projectTransactionsLoop digests (index + 1) views (transaction :: reversed) =
              .ok transactions := by
            simpa [projectTransactionsLoop, bounded, transaction] using decoded
          obtain ⟨projected, source, equal⟩ :=
            (induction (index + 1) (transaction :: reversed) transactions).mp tail
          refine ⟨transaction :: projected, .cons ⟨bounded, rfl⟩ source, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using equal
        · rintro ⟨projected, source, equal⟩
          cases source with
          | cons head tail =>
              obtain ⟨bounded', transactionEq⟩ := head
              have tailResult :
                  projectTransactionsLoop digests (index + 1) views
                    (Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
                      (restrictedCursor view) view bounded :: reversed) = .ok transactions := by
                apply (induction (index + 1)
                  (Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
                    (restrictedCursor view) view bounded :: reversed) transactions).mpr
                refine ⟨_, tail, ?_⟩
                simpa [transactionEq, List.reverse_cons, List.append_assoc] using equal
              simpa [projectTransactionsLoop, bounded] using tailResult
      · constructor
        · intro decoded
          simp [projectTransactionsLoop, bounded] at decoded
        · rintro ⟨projected, source, equal⟩
          cases source with
          | cons head _ =>
              obtain ⟨bound, _⟩ := head
              exact (bounded bound).elim

/-- The execution wrapper begins with no reversed prefix. -/
theorem projectTransactions_iff (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.Supported.View)
    (transactions : List Zcash.Validation.Historical.Transaction) :
    projectTransactions digests index views = .ok transactions ↔
      ProjectedTransactions digests views transactions := by
  unfold projectTransactions
  constructor
  · intro decoded
    obtain ⟨projected, source, equal⟩ :=
      (projectTransactionsLoop_iff digests index views [] transactions).mp decoded
    simpa using equal.symm ▸ source
  · intro source
    exact (projectTransactionsLoop_iff digests index views [] transactions).mpr
      ⟨transactions, source, by simp⟩

/-- Forgetting exact framing leaves exactly the execution-level projection. -/
theorem TransactionFields.projected {digests : Digests}
    {views : List Zcash.Transaction.Supported.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionFields digests views transactions) :
    ProjectedTransactions digests views transactions := by
  induction source with
  | nil => exact .nil
  | cons field fields induction => exact .cons field.2 induction

/-- Every element selected by the independent block grammar becomes exact when
its cursor is restricted to the grammar-derived endpoint. -/
theorem restrictedView_wire_of_block {cursor next : Cursor} {view : Zcash.Block.Supported.View}
    {index : Nat} {transaction : Zcash.Transaction.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (member : view.transactions[index]? = some transaction) :
    Zcash.Transaction.Supported.ViewWireSpec (restrictedCursor transaction)
      (restrictedView transaction)
      { restrictedCursor transaction with position := (restrictedCursor transaction).limit } := by
  obtain ⟨transactionWire, _, _, _⟩ := wire.transaction_at member
  simpa [restrictedCursor, restrictedView, Zcash.Transaction.Supported.View.next] using
    transactionWire.restrict_exact

/-- The current supported framing's legacy branch preserves the exact
restricted source and historical projection of each V1/effective-V2 body. It
composes the generic framing restriction with the unchanged legacy projection;
  no archived supported union is reconstructed. -/
theorem TransactionField.legacy_preserved {digests : Digests}
    {view : Zcash.Transaction.Legacy.View}
    {transaction : Zcash.Validation.Historical.Transaction} :
    TransactionField digests (.legacy view) transaction ↔
      Zcash.Validation.Historical.LegacyBlockProjection.TransactionField digests view transaction := by
  constructor
  · rintro ⟨wire, bounded, equal⟩
    have boundedLegacy : view.outputs.length ≤ UInt32.size := by
      simpa [Zcash.Transaction.Supported.View.outputs] using bounded
    refine ⟨?_, ⟨boundedLegacy, ?_⟩⟩
    · simpa [restrictedCursor, restrictedView,
        Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor,
        Zcash.Validation.Historical.LegacyBlockProjection.restrictedView,
        Zcash.Transaction.Supported.ViewWireSpec,
        Zcash.Transaction.Supported.View.cursor, Zcash.Transaction.Supported.View.span,
        Zcash.Transaction.Supported.View.withCursor] using wire
    · calc
        transaction =
            Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
              (restrictedCursor (.legacy view)) (.legacy view) bounded := equal
        _ = Zcash.Validation.Historical.LegacyProjection.fields digests.transactionId
              (Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor view)
              view boundedLegacy := by
              simpa [restrictedCursor,
                Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor,
                Zcash.Transaction.Supported.View.cursor, Zcash.Transaction.Supported.View.span] using
                Zcash.Validation.Historical.SupportedProjection.legacy_fields_preserved
                  digests.transactionId (restrictedCursor (.legacy view)) view bounded
  · rintro ⟨wire, bounded, equal⟩
    have boundedSupported :
        (Zcash.Transaction.Supported.View.legacy view).outputs.length ≤ UInt32.size := by
      simpa [Zcash.Transaction.Supported.View.outputs] using bounded
    refine ⟨?_, ⟨boundedSupported, ?_⟩⟩
    · simpa [restrictedCursor, restrictedView,
        Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor,
        Zcash.Validation.Historical.LegacyBlockProjection.restrictedView,
        Zcash.Transaction.Supported.ViewWireSpec,
        Zcash.Transaction.Supported.View.cursor, Zcash.Transaction.Supported.View.span,
        Zcash.Transaction.Supported.View.withCursor] using wire
    · calc
        transaction = Zcash.Validation.Historical.LegacyProjection.fields digests.transactionId
            (Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor view)
            view bounded := equal
        _ = Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
              (restrictedCursor (.legacy view)) (.legacy view) boundedSupported := by
              symm
              simpa [restrictedCursor,
                Zcash.Validation.Historical.LegacyBlockProjection.restrictedCursor,
                Zcash.Transaction.Supported.View.cursor, Zcash.Transaction.Supported.View.span] using
                Zcash.Validation.Historical.SupportedProjection.legacy_fields_preserved
                  digests.transactionId (restrictedCursor (.legacy view)) view boundedSupported

/-- Add exact restricted source framing to every execution-level projection. -/
theorem ProjectedTransactions.withExact {digests : Digests}
    {views : List Zcash.Transaction.Supported.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (projected : ProjectedTransactions digests views transactions)
    (exact : ∀ view, view ∈ views →
      Zcash.Transaction.Supported.ViewWireSpec (restrictedCursor view) (restrictedView view)
        { restrictedCursor view with position := (restrictedCursor view).limit }) :
    TransactionFields digests views transactions := by
  induction projected with
  | nil => exact .nil
  | cons projection projections induction =>
      refine .cons ⟨exact _ (by simp), projection⟩ ?_
      exact induction (fun view member => exact view (by simp [member]))

/-- Block framing supplies the exact restricted source relation for every
selected transaction. -/
theorem ProjectedTransactions.withBlockSource {digests : Digests} {cursor next : Cursor}
    {view : Zcash.Block.Supported.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (projected : ProjectedTransactions digests view.transactions transactions)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next) :
    TransactionFields digests view.transactions transactions :=
  projected.withExact fun transaction member => by
    obtain ⟨index, inside, equal⟩ := List.mem_iff_getElem.mp member
    exact restrictedView_wire_of_block wire
      (List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩)

/-- Prefix projection succeeds exactly for the independent supported block
source relation and its complete per-transaction historical derivations. -/
theorem decodePrefix_iff (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) (next : Cursor) :
    decodePrefix digests cursor = .ok ((block, view), next) ↔
      SourceSupportedBlockFieldsPrefix digests cursor block view next := by
  constructor
  · intro decoded
    cases framed : Zcash.Block.Supported.decodePrefix cursor with
    | error error => simp [decodePrefix, framed] at decoded
    | ok pair =>
        obtain ⟨actualView, actualNext⟩ := pair
        cases projected : projectTransactions digests 0 actualView.transactions with
        | error error => simp [decodePrefix, framed, projected] at decoded
        | ok actualTransactions =>
            have equal :
                ((Zcash.Validation.Historical.BlockProjection.fields digests actualView actualTransactions,
                  actualView), actualNext) = ((block, view), next) := by
              simpa [decodePrefix, framed, projected] using decoded
            obtain ⟨pairEq, nextEq⟩ := Prod.mk.inj equal
            obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj pairEq
            cases viewEq
            cases nextEq
            have fieldSources : TransactionFields digests view.transactions actualTransactions :=
              ((projectTransactions_iff digests 0 view.transactions actualTransactions).mp projected).withBlockSource
                ((Zcash.Block.Supported.decodePrefix_view_iff _ _ _).mp framed)
            have transactionsEq : block.transactions = actualTransactions := by
              simpa [Zcash.Validation.Historical.BlockProjection.fields] using
                congrArg (fun result => result.transactions) blockEq.symm
            refine ⟨(Zcash.Block.Supported.decodePrefix_view_iff _ _ _).mp framed, ?_, ?_⟩
            · simpa [transactionsEq] using fieldSources
            · calc
                block = Zcash.Validation.Historical.BlockProjection.fields digests view actualTransactions :=
                  blockEq.symm
                _ = Zcash.Validation.Historical.BlockProjection.fields digests view block.transactions := by
                  simp [transactionsEq]
  · rintro ⟨wire, transactions, blockEq⟩
    have framed : Zcash.Block.Supported.decodePrefix cursor = .ok (view, next) :=
      (Zcash.Block.Supported.decodePrefix_view_iff _ _ _).mpr wire
    have projected : projectTransactions digests 0 view.transactions = .ok block.transactions :=
      (projectTransactions_iff digests 0 _ _).mpr transactions.projected
    rw [blockEq]
    simp [decodePrefix, framed, projected]

/-- Exact projection has the same independent source meaning with the supplied
cursor limit as its consumed endpoint. -/
theorem decodeExact_iff (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) :
    decodeExact digests cursor = .ok (block, view) ↔
      SourceSupportedBlockFields digests cursor block view := by
  constructor
  · intro decoded
    cases framed : Zcash.Block.Supported.decodeExact cursor with
    | error error => simp [decodeExact, framed] at decoded
    | ok actualView =>
        cases projected : projectTransactions digests 0 actualView.transactions with
        | error error => simp [decodeExact, framed, projected] at decoded
        | ok actualTransactions =>
            have equal :
                (Zcash.Validation.Historical.BlockProjection.fields digests actualView actualTransactions,
                  actualView) = (block, view) := by
              simpa [decodeExact, framed, projected] using decoded
            obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj equal
            cases viewEq
            have fieldSources : TransactionFields digests view.transactions actualTransactions :=
              ((projectTransactions_iff digests 0 view.transactions actualTransactions).mp projected).withBlockSource
                ((Zcash.Block.Supported.decodeExact_view_iff _ _).mp framed)
            have transactionsEq : block.transactions = actualTransactions := by
              simpa [Zcash.Validation.Historical.BlockProjection.fields] using
                congrArg (fun result => result.transactions) blockEq.symm
            refine ⟨(Zcash.Block.Supported.decodeExact_view_iff _ _).mp framed, ?_, ?_⟩
            · simpa [transactionsEq] using fieldSources
            · calc
                block = Zcash.Validation.Historical.BlockProjection.fields digests view actualTransactions :=
                  blockEq.symm
                _ = Zcash.Validation.Historical.BlockProjection.fields digests view block.transactions := by
                  simp [transactionsEq]
  · rintro ⟨wire, transactions, blockEq⟩
    have framed : Zcash.Block.Supported.decodeExact cursor = .ok view :=
      (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr wire
    have projected : projectTransactions digests 0 view.transactions = .ok block.transactions :=
      (projectTransactions_iff digests 0 _ _).mpr transactions.projected
    rw [blockEq]
    simp [decodeExact, framed, projected]

/-- Native acceptance is exactly equality with the complete independently
source-derived record. -/
theorem check_iff (digests : Digests) (cursor : Cursor)
    (native block : Zcash.Primitives.Historical.Block) :
    check digests cursor native = .ok block ↔
      SourceSupportedBlock digests cursor block ∧ native = block := by
  constructor
  · intro accepted
    unfold check at accepted
    cases decoded : decodeExact digests cursor with
    | error error => simp [decoded] at accepted
    | ok result =>
        obtain ⟨actual, view⟩ := result
        by_cases same : native = actual
        · have equal : actual = block := by simpa [decoded, same] using accepted
          subst block
          exact ⟨⟨view, (decodeExact_iff digests cursor actual view).mp decoded⟩, same⟩
        · simp [decoded, same] at accepted
  · rintro ⟨⟨view, source⟩, same⟩
    have decoded := (decodeExact_iff digests cursor block view).mpr source
    simp [check, decoded, same]

/-- A single exact selected transaction field is an existing supported
transaction projection derivation on the grammar-restricted cursor. -/
theorem TransactionField.toSupportedProjection {digests : Digests}
    {view : Zcash.Transaction.Supported.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests view transaction) :
    Zcash.Validation.Historical.SupportedProjection.DerivedFrom digests.transactionId
      (restrictedCursor view) transaction (restrictedView view) := by
  obtain ⟨wire, bounded, equal⟩ := source
  cases view with
  | legacy body =>
      cases body with
      | v1 body =>
          refine ⟨wire, ?_, ?_⟩
          · change body.outputs.length ≤ UInt32.size
            exact bounded
          · change transaction =
              Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digests.transactionId
                (restrictedCursor (.legacy (.v1 body))) body.version 0 0 body.lockTime body.inputs
                body.outputs [] 0 [] [] bounded
            exact equal
      | effectiveV2 body =>
          refine ⟨wire, ?_, ?_⟩
          · change body.outputs.length ≤ UInt32.size
            exact bounded
          · change transaction =
              Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digests.transactionId
                (restrictedCursor (.legacy (.effectiveV2 body))) body.version 0 0 body.lockTime
                body.inputs body.outputs
                (body.joinSplits.map Zcash.Validation.Historical.LegacyProjection.nativeJoinSplit)
                0 [] [] bounded
            exact equal
  | v3 body =>
      refine ⟨wire,
        by simpa [restrictedView, Zcash.Transaction.Supported.View.withCursor,
          Zcash.Transaction.V3.View.replaceSource, Zcash.Transaction.Supported.View.outputs] using
            bounded,
        by simpa [restrictedView, Zcash.Transaction.Supported.View.withCursor,
          Zcash.Transaction.V3.View.replaceSource, Zcash.Transaction.Supported.View.outputs,
          Zcash.Validation.Historical.SupportedProjection.fields,
          Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits,
          Zcash.Validation.Historical.SupportedProjection.nativeJoinSplits] using equal⟩
  | v4 body =>
      refine ⟨wire, ?_, ?_⟩
      · change body.outputs.length ≤ UInt32.size
        exact bounded
      · change transaction =
          Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digests.transactionId
            (restrictedCursor (.v4 body)) body.version body.groupId.toNat body.expiryHeight.toNat
            body.lockTime body.inputs body.outputs
            (body.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.nativeFields)
            body.saplingBalance
            (body.spends.map fun spend => ⟨spend.anchor, spend.nullifier⟩)
            (body.saplingOutputs.map fun output => output.cmu)
            bounded
        exact equal

/-- The recorded transaction digest preimage and raw size are exactly the
restricted source interval, including V3/V4 group and expiry fields and both
V4 conditional authorization tails. -/
theorem transaction_binding {digests : Digests} {view : Zcash.Transaction.Supported.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests view transaction) :
    view.span.extract view.cursor.bytes =
        Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor view) ∧
      transaction.hash = digests.transactionId
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor view)) ∧
      transaction.rawSize =
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor view)).size := by
  simpa [restrictedView, restrictedCursor] using
    Zcash.Validation.Historical.SupportedProjection.original_binding source.toSupportedProjection

/-- A V3 transaction field keeps its original lower bits, flag, group, and
expiry and leaves modern branch/digest fields absent. -/
theorem TransactionField.v3_fields_binding {digests : Digests}
    {view : Zcash.Transaction.V3.View} {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests (.v3 view) transaction) :
    transaction.version = Int.ofNat view.version.raw ∧
      transaction.overwintered = view.version.overwintered ∧
      transaction.versionGroupId = view.groupId.toNat ∧
      transaction.expiryHeight = view.expiryHeight.toNat ∧
      transaction.consensusBranchId = none ∧ transaction.authDigest = none := by
  simpa [restrictedView, restrictedCursor, Zcash.Transaction.Supported.View.withCursor,
    Zcash.Transaction.V3.View.replaceSource] using
    Zcash.Validation.Historical.SupportedProjection.v3_fields_binding source.toSupportedProjection

/-- A V4 transaction field keeps all source discriminators, signed Sapling
components, and the native-compatible Groth16 Sprout interpretation. -/
theorem TransactionField.v4_fields_binding {digests : Digests}
    {view : Zcash.Transaction.V4.View} {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests (.v4 view) transaction) :
    transaction.version = Int.ofNat view.version.raw ∧
      transaction.overwintered = view.version.overwintered ∧
      transaction.versionGroupId = view.groupId.toNat ∧
      transaction.expiryHeight = view.expiryHeight.toNat ∧
      transaction.lockTime = view.lockTime.toNat ∧
      transaction.inputs = (view.inputs.map fun input =>
        { point := input.previousOutput
          sequence := input.sequence.toNat
          scriptSig := input.scriptSig.extract view.cursor.bytes }) ∧
      transaction.outputs = (view.outputs.map fun output =>
        { value := output.value
          scriptPubKey := output.scriptPubKey.extract view.cursor.bytes }) ∧
      transaction.joinSplits = view.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.nativeFields ∧
      transaction.saplingBalance = view.saplingBalance ∧
      transaction.saplingSpends = view.spends.map (fun spend => ⟨spend.anchor, spend.nullifier⟩) ∧
      transaction.saplingCommitments = view.saplingOutputs.map (fun output => output.cmu) ∧
      transaction.consensusBranchId = none ∧ transaction.authDigest = none ∧
      transaction.orchard = none ∧ transaction.ironwood = none := by
  rcases source with ⟨_, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The whole-record source relation names the exact consumed block bytes and
binds both its digest and size to that one interval. -/
theorem block_binding {digests : Digests} {cursor next : Cursor}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    (source : SourceSupportedBlockFieldsPrefix digests cursor block view next) :
    Zcash.Validation.Historical.BlockProjection.originalBlockBytes view =
        cursor.bytes.extract cursor.position next.position ∧
      block.rawSha256 = digests.rawSha256
        (Zcash.Validation.Historical.BlockProjection.originalBlockBytes view) ∧
      block.rawSize = (Zcash.Validation.Historical.BlockProjection.originalBlockBytes view).size := by
  obtain ⟨wire, transactions, blockEq⟩ := source
  refine ⟨Zcash.Validation.Historical.BlockProjection.originalBlockBytes_eq wire, ?_, ?_⟩
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.rawSha256) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.rawSize) blockEq

/-- Header identity and retained header fields are bound to the complete header
source range, separate from the following transaction count. -/
theorem header_binding {digests : Digests} {cursor next : Cursor}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    (source : SourceSupportedBlockFieldsPrefix digests cursor block view next) :
    block.hash = digests.headerId
        (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes view.header) ∧
      block.parentHash = view.header.parentHash ∧
      block.version = Zcash.Header.Wire.signedVersion view.header.rawVersion ∧
      block.time = view.header.time.toNat ∧ block.nBits = view.header.nBits.toNat ∧
      block.merkleRoot = view.header.merkleRoot ∧ block.commitment = view.header.commitment := by
  obtain ⟨_, _, blockEq⟩ := source
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.hash) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.parentHash) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.version) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.time) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.nBits) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.merkleRoot) blockEq
  · simpa [Zcash.Validation.Historical.BlockProjection.fields] using
      congrArg (fun result => result.commitment) blockEq

/-- An indexed ordered source transaction has exactly one corresponding
historical-field derivation. -/
theorem TransactionFields.at {digests : Digests}
    {views : List Zcash.Transaction.Supported.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionFields digests views transactions) {index : Nat}
    {view : Zcash.Transaction.Supported.View} (member : views[index]? = some view) :
    ∃ transaction, transactions[index]? = some transaction ∧
      TransactionField digests view transaction := by
  induction source generalizing index with
  | nil => simp at member
  | @cons sourceView sourceViews sourceTransaction sourceTransactions field fields induction =>
      cases index with
      | zero =>
          have same : sourceView = view := by simpa using member
          exact ⟨sourceTransaction, by simp, same ▸ field⟩
      | succ index =>
          obtain ⟨transaction, found, derived⟩ := induction (by simpa using member)
          exact ⟨transaction, by simpa using found, derived⟩

/-- A selected transaction's shared cursor restriction is exactly the source
cursor supplied to the supported projection interface. -/
theorem restrictedCursor_eq_of_block {cursor next : Cursor} {view : Zcash.Block.Supported.View}
    {index : Nat} {transaction : Zcash.Transaction.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next)
    (member : view.transactions[index]? = some transaction) :
    restrictedCursor transaction =
      ⟨cursor.bytes, transaction.span.start, transaction.span.stop⟩ := by
  obtain ⟨transactionWire, bytes, _, _⟩ := wire.transaction_at member
  cases cursor
  cases h : transaction.cursor
  simp [h] at bytes
  simp [restrictedCursor, h, transactionWire.start_eq, bytes]

/-- A complete payload source establishes the consumer-facing indexed bridge
without a caller-supplied transaction boundary. -/
theorem atBlockIndex_binding {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    {index : Nat} {sourceView : Zcash.Transaction.Supported.View}
    (source : SourceSupportedBlockFields digests ⟨raw, 0, raw.size⟩ block view)
    (indexed : view.transactions[index]? = some sourceView) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
        digests.transactionId raw index sourceView.span transaction := by
  obtain ⟨wire, fields, blockEq⟩ := source
  obtain ⟨transaction, found, derived⟩ := fields.at indexed
  refine ⟨transaction, found, ?_⟩
  have cursorEq := restrictedCursor_eq_of_block wire indexed
  have projection := derived.toSupportedProjection
  refine ⟨⟨view, sourceView, wire, indexed, rfl⟩, ?_⟩
  simpa [cursorEq] using
    (show Zcash.Validation.Historical.SupportedProjection.SourceFields digests.transactionId
      (restrictedCursor sourceView) transaction from ⟨restrictedView sourceView, projection⟩)

/-- The complete header preimage ends at the count-field start, never at the
end of the block payload. -/
theorem header_preimage_binding {cursor next : Cursor} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view next) :
    Zcash.Validation.Historical.BlockProjection.originalHeaderBytes view.header =
      cursor.bytes.extract cursor.position view.countSpan.start :=
  Zcash.Validation.Historical.BlockProjection.header_preimage_binding wire

end Zcash.Validation.Historical.SupportedBlockProjection

import Zcash.Block.V1.Proofs
import Zcash.Validation.Historical.V1BlockProjectionExec
import Zcash.Validation.Historical.V1ProjectionProofs

namespace Zcash.Validation.Historical.V1BlockProjection

open Zcash.Encoding.Fields (Cursor Span)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The tail-recursive traversal succeeds exactly when its result is the
reversed accumulator followed by one bounded historical projection per source
view, in original wire order. -/
theorem projectTransactionsLoop_iff (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.V1.View)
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
          let transaction := Zcash.Validation.Historical.V1Projection.fields digests.transactionId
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
                    (Zcash.Validation.Historical.V1Projection.fields digests.transactionId
                      (restrictedCursor view) view bounded :: reversed) = .ok transactions := by
                apply (induction (index + 1)
                  (Zcash.Validation.Historical.V1Projection.fields digests.transactionId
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

/-- The execution-level wrapper starts with no reversed prefix. -/
theorem projectTransactions_iff (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.V1.View)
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

/-- Forgetting exact source framing leaves precisely the per-transaction
execution relation used by the traversal. -/
theorem TransactionFields.projected {digests : Digests} {views : List Zcash.Transaction.V1.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionFields digests views transactions) :
    ProjectedTransactions digests views transactions := by
  induction source with
  | nil => exact .nil
  | cons field fields induction => exact .cons field.2 induction

/-- Each V1 element supplied by the independent block grammar becomes exact
when its limit is restricted to its grammar-derived endpoint.  The proof uses
V1's locality/exact-restriction law rather than reparsing a suffix. -/
theorem restrictedView_wire_of_block {cursor next : Cursor} {view : Zcash.Block.V1.View}
    {index : Nat} {transaction : Zcash.Transaction.V1.View}
    (wire : Zcash.Block.V1.ViewWireSpec cursor view next)
    (member : view.transactions[index]? = some transaction) :
    Zcash.Transaction.V1.ViewWireSpec (restrictedCursor transaction)
      (restrictedView transaction)
      { restrictedCursor transaction with position := (restrictedCursor transaction).limit } := by
  obtain ⟨transactionWire, _, _, _⟩ := wire.transaction_at member
  have decoded := Zcash.Transaction.V1.decodePrefix_complete _ _ _ transactionWire
  have preserved := Zcash.Transaction.V1.decodePrefix_preserves_suffix _ _ _ decoded
  obtain ⟨_, _, _, version, _, _, _, _⟩ := transactionWire.2.2.2
  have valid : transaction.cursor.Valid := version.1.1.1
  have fits : transaction.next.position ≤ transaction.cursor.limit := by
    simpa [preserved.1] using preserved.2.1
  let frame : transaction.cursor.Replacement transaction.next transaction.cursor :=
    ⟨valid, rfl, fits, fun _ _ _ => rfl⟩
  have exact := (Zcash.Transaction.V1.decodeExact_restrict_to_prefix decoded frame).1
  exact (Zcash.Transaction.V1.decodeExact_view_iff _ _).mp
    (by simpa [restrictedCursor, restrictedView, preserved.1, frame] using exact)

/-- Add the exact framed source relation to every successful execution-level
projection branch. -/
theorem ProjectedTransactions.withExact {digests : Digests}
    {views : List Zcash.Transaction.V1.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (projected : ProjectedTransactions digests views transactions)
    (exact : ∀ view, view ∈ views →
      Zcash.Transaction.V1.ViewWireSpec (restrictedCursor view) (restrictedView view)
        { restrictedCursor view with position := (restrictedCursor view).limit }) :
    TransactionFields digests views transactions := by
  induction projected with
  | nil => exact .nil
  | cons projection projections induction =>
      refine .cons ⟨exact _ (by simp), projection⟩ ?_
      exact induction (fun view member => exact view (by simp [member]))

/-- The block grammar supplies the exact restricted source relation for every
member, so execution-level projection results strengthen to source fields. -/
theorem ProjectedTransactions.withBlockSource {digests : Digests} {cursor next : Cursor}
    {view : Zcash.Block.V1.View} {transactions : List Zcash.Validation.Historical.Transaction}
    (projected : ProjectedTransactions digests view.transactions transactions)
    (wire : Zcash.Block.V1.ViewWireSpec cursor view next) :
    TransactionFields digests view.transactions transactions :=
  projected.withExact fun transaction member => by
    obtain ⟨index, inside, equal⟩ := List.mem_iff_getElem.mp member
    exact restrictedView_wire_of_block wire
      (List.getElem?_eq_some_iff.mpr ⟨inside, equal⟩)

/-- Prefix projection succeeds exactly for the independent all-V1 block grammar
and complete, per-transaction historical-field derivation. -/
theorem decodePrefix_iff (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View) (next : Cursor) :
    decodePrefix digests cursor = .ok ((block, view), next) ↔
      SourceV1BlockFieldsPrefix digests cursor block view next := by
  constructor
  · intro decoded
    cases framed : Zcash.Block.V1.decodePrefix cursor with
    | error error => simp [decodePrefix, framed] at decoded
    | ok pair =>
        obtain ⟨actualView, actualNext⟩ := pair
        cases projected : projectTransactions digests 0 actualView.transactions with
        | error error => simp [decodePrefix, framed, projected] at decoded
        | ok actualTransactions =>
            have equal : ((fields digests actualView actualTransactions, actualView), actualNext) =
                ((block, view), next) := by
              simpa [decodePrefix, framed, projected] using decoded
            obtain ⟨pairEq, nextEq⟩ := Prod.mk.inj equal
            obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj pairEq
            cases viewEq
            cases nextEq
            have fieldSources : TransactionFields digests view.transactions actualTransactions :=
              ((projectTransactions_iff digests 0 view.transactions actualTransactions).mp
                projected).withBlockSource
                  ((Zcash.Block.V1.decodePrefix_view_iff _ _ _).mp framed)
            have transactionsEq : block.transactions = actualTransactions := by
              simpa [fields] using congrArg (fun result => result.transactions) blockEq.symm
            refine ⟨(Zcash.Block.V1.decodePrefix_view_iff _ _ _).mp framed, ?_, ?_⟩
            · simpa [transactionsEq] using fieldSources
            · calc
                block = fields digests view actualTransactions := blockEq.symm
                _ = fields digests view block.transactions := by simp [transactionsEq]
  · rintro ⟨wire, transactions, blockEq⟩
    have framed : Zcash.Block.V1.decodePrefix cursor = .ok (view, next) :=
      (Zcash.Block.V1.decodePrefix_view_iff _ _ _).mpr wire
    have projected : projectTransactions digests 0 view.transactions = .ok block.transactions :=
      (projectTransactions_iff digests 0 _ _).mpr transactions.projected
    rw [blockEq]
    simp [decodePrefix, framed, projected]

/-- Exact projection has the same independent source meaning with the supplied
cursor limit as the consumed endpoint. -/
theorem decodeExact_iff (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View) :
    decodeExact digests cursor = .ok (block, view) ↔
      SourceV1BlockFields digests cursor block view := by
  constructor
  · intro decoded
    cases framed : Zcash.Block.V1.decodeExact cursor with
    | error error => simp [decodeExact, framed] at decoded
    | ok actualView =>
        cases projected : projectTransactions digests 0 actualView.transactions with
        | error error => simp [decodeExact, framed, projected] at decoded
        | ok actualTransactions =>
            have equal : (fields digests actualView actualTransactions, actualView) = (block, view) := by
              simpa [decodeExact, framed, projected] using decoded
            obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj equal
            cases viewEq
            have fieldSources : TransactionFields digests view.transactions actualTransactions :=
              ((projectTransactions_iff digests 0 view.transactions actualTransactions).mp
                projected).withBlockSource
                  ((Zcash.Block.V1.decodeExact_view_iff _ _).mp framed)
            have transactionsEq : block.transactions = actualTransactions := by
              simpa [fields] using congrArg (fun result => result.transactions) blockEq.symm
            refine ⟨(Zcash.Block.V1.decodeExact_view_iff _ _).mp framed, ?_, ?_⟩
            · simpa [transactionsEq] using fieldSources
            · calc
                block = fields digests view actualTransactions := blockEq.symm
                _ = fields digests view block.transactions := by simp [transactionsEq]
  · rintro ⟨wire, transactions, blockEq⟩
    have framed : Zcash.Block.V1.decodeExact cursor = .ok view :=
      (Zcash.Block.V1.decodeExact_view_iff _ _).mpr wire
    have projected : projectTransactions digests 0 view.transactions = .ok block.transactions :=
      (projectTransactions_iff digests 0 _ _).mpr transactions.projected
    rw [blockEq]
    simp [decodeExact, framed, projected]

/-- Native acceptance is exactly equality with a complete independently derived
record; native fields never supply the returned record. -/
theorem check_iff (digests : Digests) (cursor : Cursor)
    (native block : Zcash.Primitives.Historical.Block) :
    check digests cursor native = .ok block ↔
      SourceV1Block digests cursor block ∧ native = block := by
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

/-- A single exact transaction field derivation is an existing V1 historical
projection derivation on the grammar-restricted cursor. -/
theorem TransactionField.toV1Projection {digests : Digests}
    {view : Zcash.Transaction.V1.View} {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests view transaction) :
    Zcash.Validation.Historical.V1Projection.DerivedFrom digests.transactionId
      (restrictedCursor view) transaction (restrictedView view) := by
  obtain ⟨wire, bounded, equal⟩ := source
  exact ⟨wire, bounded, by
    simpa [restrictedView, Zcash.Validation.Historical.V1Projection.fields] using equal⟩

/-- The recorded transaction digest preimage and raw size are precisely its
restricted exact source span. -/
theorem transaction_binding {digests : Digests} {view : Zcash.Transaction.V1.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (source : TransactionField digests view transaction) :
    view.span.extract view.cursor.bytes =
        Zcash.Validation.Historical.V1Projection.originalBytes (restrictedCursor view) ∧
      transaction.hash = digests.transactionId
        (Zcash.Validation.Historical.V1Projection.originalBytes (restrictedCursor view)) ∧
      transaction.rawSize =
        (Zcash.Validation.Historical.V1Projection.originalBytes (restrictedCursor view)).size := by
  simpa [restrictedView, restrictedCursor, Zcash.Transaction.V1.View.bytes] using
    Zcash.Validation.Historical.V1Projection.original_binding source.toV1Projection

/-- The whole-record source relation names the exact consumed block bytes and
binds both its digest and size to that one interval. -/
theorem block_binding {digests : Digests} {cursor next : Cursor}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.V1.View}
    (source : SourceV1BlockFieldsPrefix digests cursor block view next) :
    originalBlockBytes view = cursor.bytes.extract cursor.position next.position ∧
      block.rawSha256 = digests.rawSha256 (originalBlockBytes view) ∧
      block.rawSize = (originalBlockBytes view).size := by
  obtain ⟨wire, transactions, blockEq⟩ := source
  obtain ⟨cursorEq, startEq, stopEq, _⟩ := wire
  refine ⟨?_, ?_, ?_⟩
  · unfold originalBlockBytes Span.extract
    rw [cursorEq, startEq, stopEq]
    by_cases whole : cursor.position = 0 ∧ next.position = cursor.bytes.size
    · simp [whole.1, whole.2, ByteArray.extract_zero_size]
    · simp [whole]
  · simpa [fields] using congrArg (fun result => result.rawSha256) blockEq
  · simpa [fields] using congrArg (fun result => result.rawSize) blockEq

/-- Header identity and all retained header fields are bound to the complete
header source range, separate from the subsequent block count. -/
theorem header_binding {digests : Digests} {cursor next : Cursor}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.V1.View}
    (source : SourceV1BlockFieldsPrefix digests cursor block view next) :
    block.hash = digests.headerId (originalHeaderBytes view.header) ∧
      block.parentHash = view.header.parentHash ∧
      block.version = Zcash.Header.Wire.signedVersion view.header.rawVersion ∧
      block.time = view.header.time.toNat ∧ block.nBits = view.header.nBits.toNat ∧
      block.merkleRoot = view.header.merkleRoot ∧ block.commitment = view.header.commitment := by
  obtain ⟨_, _, blockEq⟩ := source
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [fields] using congrArg (fun result => result.hash) blockEq
  · simpa [fields] using congrArg (fun result => result.parentHash) blockEq
  · simpa [fields] using congrArg (fun result => result.version) blockEq
  · simpa [fields] using congrArg (fun result => result.time) blockEq
  · simpa [fields] using congrArg (fun result => result.nBits) blockEq
  · simpa [fields] using congrArg (fun result => result.merkleRoot) blockEq
  · simpa [fields] using congrArg (fun result => result.commitment) blockEq

/-- An indexed ordered source transaction has exactly one correspondingly
indexed historical field derivation. -/
theorem TransactionFields.at {digests : Digests} {views : List Zcash.Transaction.V1.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (source : TransactionFields digests views transactions) {index : Nat}
    {view : Zcash.Transaction.V1.View} (member : views[index]? = some view) :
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

/-- A grammar-selected transaction's shared cursor restriction is the precise
source cursor used by the existing V1 projection interface. -/
theorem restrictedCursor_eq_of_block {cursor next : Cursor} {view : Zcash.Block.V1.View}
    {index : Nat} {transaction : Zcash.Transaction.V1.View}
    (wire : Zcash.Block.V1.ViewWireSpec cursor view next)
    (member : view.transactions[index]? = some transaction) :
    restrictedCursor transaction =
      ⟨cursor.bytes, transaction.span.start, transaction.span.stop⟩ := by
  obtain ⟨transactionWire, bytes, _, _⟩ := wire.transaction_at member
  cases cursor
  cases h : transaction.cursor
  simp [h] at bytes
  simp [restrictedCursor, h, transactionWire.2.1, bytes]

/-- A complete raw payload source establishes the old consumer-facing indexed
bridge directly from the independent block occurrence grammar, with no caller
supplied framing predicate. -/
theorem atBlockIndex_binding {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.V1.View}
    {index : Nat} {sourceView : Zcash.Transaction.V1.View}
    (source : SourceV1BlockFields digests ⟨raw, 0, raw.size⟩ block view)
    (indexed : view.transactions[index]? = some sourceView) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.V1Projection.AtBlockIndex Zcash.Block.V1.Occurs
        digests.transactionId raw index sourceView.span transaction := by
  obtain ⟨wire, fields, blockEq⟩ := source
  obtain ⟨transaction, found, derived⟩ := fields.at indexed
  refine ⟨transaction, found, ?_⟩
  have cursorEq := restrictedCursor_eq_of_block wire indexed
  have projection := derived.toV1Projection
  refine ⟨⟨view, sourceView, wire, indexed, rfl⟩, ?_⟩
  simpa [cursorEq] using
    (show Zcash.Validation.Historical.V1Projection.SourceFields digests.transactionId
      (restrictedCursor sourceView) transaction from ⟨restrictedView sourceView, projection⟩)

/-- The complete header preimage ends at the count-field start, never at the
end of the block payload. -/
theorem header_preimage_binding {cursor next : Cursor} {view : Zcash.Block.V1.View}
    (wire : Zcash.Block.V1.ViewWireSpec cursor view next) :
    originalHeaderBytes view.header =
      cursor.bytes.extract cursor.position view.countSpan.start := by
  obtain ⟨viewCursor, blockStart, blockStop, afterHeader, header, count, countSpan⟩ := wire
  obtain ⟨headerCursor, headerStart, headerStop, body⟩ := header
  unfold originalHeaderBytes Span.extract
  rw [headerCursor, headerStart, headerStop, countSpan]

end Zcash.Validation.Historical.V1BlockProjection

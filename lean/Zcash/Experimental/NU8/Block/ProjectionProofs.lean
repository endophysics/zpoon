module

public import Zcash.Experimental.NU8.Block.Exec
public import Zcash.Experimental.NU8.Block.WireLocalityProofs
public import Zcash.Experimental.NU8.Block.WireValueProofs
public import Zcash.Transaction.Digest.V7.Proofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
public import Zcash.Commitments.HistoryAuthorization.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block
open Zcash.Validation.Historical Zcash.Primitives Zcash.Commitments
open Zcash.Transaction Zcash.Transaction.V7.Shielded.Laws
open Zcash.Validation.Historical.V6ComputedProjection (hash32)

/-- A position-preserving traversal, also used to extract the actual staged successes. -/
theorem traversal {α β ε : Type} {xs : List α} {ys : List β} {f : α → Except ε β}
    (ok : xs.mapM f = .ok ys) : ys.length = xs.length ∧
      ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure_ok] at ok
    subst ys
    simp
  | cons a xs ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at ok
    obtain ⟨b, first, bs, rest, rfl⟩ := ok
    obtain ⟨len, every⟩ := ih rest
    refine ⟨by simp [len], ?_⟩
    intro i x hit
    cases i with
    | zero => simp at hit; subst x; exact ⟨b,rfl,first⟩
    | succ i => exact every i x hit

/-- All source and resource premises are discharged before exposing the plan. -/
structure Planned (q : Input) (p : Plan) : Prop where
  wire : Wire.ViewWireSpec q.cursor p.view { q.cursor with position := q.cursor.limit }
  raw : q.cursor.remaining ≤ MixedBlockCommitments.Staged.maxRawBytes
  count : p.view.transactions.length ≤ q.countBudget
  nonempty : p.view.transactions ≠ []
  padded : p.view.transactions.length.nextPowerOfTwo ≤ MixedBlockCommitments.maxPaddedLeaves
  length : p.items.length = p.view.transactions.length
  every : ∀ i tx, p.view.transactions[i]? = some tx →
    ∃ item, p.items[i]? = some item ∧ prepare q.budget (tx, i) = .ok item

theorem preflight_sound {q p} (ok : preflight q = .ok p) : Planned q p := by
  unfold preflight at ok
  split at ok
  · contradiction
  rename_i raw
  simp only [bind_ok, map_ok, Wire.decodeExactWithBudget_iff] at ok
  obtain ⟨v, ⟨wire, count⟩, ok⟩ := ok
  split at ok
  · contradiction
  rename_i nonempty
  split at ok
  · contradiction
  rename_i padded
  simp only [bind_ok, pure_ok] at ok
  obtain ⟨items, done, rfl⟩ := ok
  obtain ⟨len, every⟩ := traversal done
  refine ⟨wire, Nat.le_of_not_gt raw, count, ?_, Nat.le_of_not_gt padded, by simpa using len, ?_⟩
  · simpa using nonempty
  · intro i tx hit
    exact every i (tx, i) (by simp [hit])

/-- Old rows retain the existing independent projection relation, including
all DTO fields. In particular neither modern leaf uses an optional fallback. -/
def OldLeaf (sha : Sha256.Interpretation) (h : Blake2b256.Interpretation)
    (i : Nat) (v : Supported.View) (r : Row) : Prop :=
  (∃ p : MixedBlockProjection.PlannedTransaction, ∃ t, p.view = v ∧ r.body = .old t ∧
    MixedBlockProjection.TransactionSource sha h i [p] [t]) ∧
  match v with
  | .v5 x => r.txid = hash32 (Identity.V5.digest h x).raw ∧
      r.authorization = hash32 (AuthorizationCommitment.V5.digest h x).raw
  | .v6 x => r.txid = hash32 (Identity.V6.digest h x).raw ∧
      r.authorization = hash32 (AuthorizationCommitment.V6.digest h x).raw
  | _ => r.txid = Identity.PreV5.identify sha (Identity.PreV5.originalBytes (Wire.Tx.old v).source) ∧
      r.authorization = AuthorizationMerkle.preV5Leaf

/-- The selected typed bodies, actual raw occurrence, independent digest
semantics and complete observed trace belong to a single roots-only query. -/
def Leaf (sha : Sha256.Interpretation) (h : Blake2b256.Interpretation)
    (q : Input) (i : Nat) (tx : Wire.Tx) (r : Row) : Prop :=
  match tx with
  | .old v => OldLeaf sha h i v r
  | .v7 v => ∃ joined roots, r.body = .v7 joined roots ∧ r.authorization = hash32 roots.auth ∧
      joined.envelope = { v with cursor := tx.source } ∧
      Digest.V7.Computation h ⟨tx.source, ⟨q.job,i⟩, q.budget, none, .roots, true⟩
        ⟨⟨tx.source, ⟨q.job,i⟩, q.budget, none, .roots, true⟩, joined, none, roots⟩

structure Source (sha : Sha256.Interpretation) (h : Blake2b256.Interpretation)
    (q : Input) (r : Result) : Prop extends Commitments sha h q.cursor r where
  every : ∀ i tx, r.view.transactions[i]? = some tx →
    ∃ row, r.rows[i]? = some row ∧ row.ordinal = i ∧ row.source = tx.source ∧ Leaf sha h q i tx row

private theorem old_project (sha : Sha256.Interpretation) (h : Blake2b256.Interpretation)
    (job i : Nat) (p : MixedBlockProjection.PlannedTransaction)
    (wire : Wire.TxSpec (Wire.Tx.old p.view).cursor (.old p.view) (Wire.Tx.old p.view).next) :
    OldLeaf sha h i p.view (project sha h job (.old p,i)) := by
  cases p with
  | preV5 v dom bound =>
    have start := Wire.TxSpec.span_start wire
    change v.span.start = v.cursor.position at start
    have interval : (Wire.Tx.old v).source = SupportedBlockProjection.restrictedCursor v := by
      simp only [Wire.Tx.source, Wire.Tx.span, Wire.Tx.cursor, start, SupportedBlockProjection.restrictedCursor]
    have id : (MixedBlockProjection.projectTransaction sha h i (.preV5 v dom bound)).hash =
        Identity.PreV5.identify sha (Identity.PreV5.originalBytes (SupportedBlockProjection.restrictedCursor v)) := by
      cases v <;> simp only [Identity.PreV5.IdentityDomain] at dom
      all_goals first | exact False.elim dom | simp only [MixedBlockProjection.projectTransaction,
        SupportedProjection.fields, SupportedProjection.fieldsWithJoinSplits,
        LegacyProjection.fieldsWithComponents, Identity.PreV5.originalBytes, LegacyProjection.originalBytes]
    refine ⟨⟨.preV5 v dom bound, _, rfl, rfl, .preV5 ((Identity.PreV5.identify_iff ..).mp id.symm) rfl .nil⟩, ?_⟩
    rw [← interval] at id
    cases v <;> first | exact False.elim dom | exact ⟨id, rfl⟩
  | v5 v a =>
    have spec : V5.ViewWireSpec v.cursor v v.next := wire
    exact ⟨⟨.v5 v a, _, rfl, rfl, .v5 (Identity.V5.digest_refines_exact_source spec)
      (AuthorizationCommitment.V5.digest_refines h spec) rfl .nil⟩, rfl, rfl⟩
  | v6 v a =>
    have spec : V6.ViewWireSpec v.cursor v v.next := wire
    obtain ⟨_, accepted⟩ := (V6Projection.checkAdmission_success_iff _).mpr a
    have ok : V6ComputedProjection.fromView h v = .ok (V6ComputedProjection.computed h v a) := by
      unfold V6ComputedProjection.fromView
      rw [accepted]
      rfl
    exact ⟨⟨.v6 v a, _, rfl, rfl, .v6 (V6ComputedProjection.fromView_success spec rfl ok) .nil⟩, rfl, rfl⟩

private theorem project_source (sha : Sha256.Interpretation) (h : Blake2b256.Interpretation)
    (q : Input) (i : Nat) (tx : Wire.Tx) (item : Item)
    (wire : Wire.TxSpec tx.cursor tx tx.next) (ok : prepare q.budget (tx,i) = .ok item) :
    let r := project sha h q.job (item,i)
    r.ordinal = i ∧ r.source = tx.source ∧ Leaf sha h q i tx r := by
  cases tx with
  | old v =>
    simp only [prepare, bind_ok, map_ok] at ok
    obtain ⟨p, done, result⟩ := ok
    have eq := MixedBlockProjection.planTransaction_view done
    subst v
    have same : item = .old p := by
      cases p with
      | preV5 view _ _ =>
        by_cases fit : view.span.length ≤ Sha256.Batch.maxInputBytes
        · simpa [fit, pure, Except.pure, eq_comm] using result
        · simp [fit, throw, throwThe, MonadExceptOf.throw] at result
      | v5 | v6 => simpa [pure, Except.pure, eq_comm] using result
    subst item
    refine ⟨?_, ?_, old_project sha h q.job i p wire⟩ <;> cases p <;> rfl
  | v7 v =>
    simp only [prepare, bind_ok, map_ok, Digest.V7.decode_iff, pure_ok,
      Digest.V7.Build.to_source] at ok
    obtain ⟨joined, ⟨source, allowed⟩, rfl⟩ := ok
    obtain ⟨n, spec, _⟩ := source.envelope
    have one := (V7.Envelope.decodePrefix_iff ..).mpr spec
    have two := (V7.Envelope.decodePrefix_iff ..).mpr (Wire.TxSpec.v7_restrict_exact wire)
    have eq := (Prod.mk.inj (Except.ok.inj (one.symm.trans two))).1
    have trees : Digest.V7.Meaning.Trees (Digest.V7.fields joined) none
        (Digest.V7.Meaning.plan (Digest.V7.fields joined) none) := ⟨rfl,rfl,rfl⟩
    exact ⟨rfl, rfl, joined, _, rfl, rfl, eq, rfl, ⟨source, allowed, by simp [Digest.V7.Agrees], rfl,
      Digest.V7.Plan.fits_of_required _ _ (Nat.le_refl _)⟩,
      trees.realize h ⟨q.job,i⟩, rfl⟩

theorem decode_source {sha h q r} (ok : decodeExact sha h q = .ok r) : Source sha h q r := by
  simp only [decodeExact, construct, bind_ok, map_ok, pure_ok] at ok
  obtain ⟨p, planned, auth, reduced, rfl⟩ := ok
  have domain := preflight_sound planned
  let rows := p.items.zipIdx.map (project sha h q.job)
  have allRows : ∀ i tx, p.view.transactions[i]? = some tx →
      ∃ row, rows[i]? = some row ∧ row.ordinal = i ∧ row.source = tx.source ∧ Leaf sha h q i tx row := by
    intro i tx hit
    obtain ⟨item, atItem, admitted⟩ := domain.every i tx hit
    exact ⟨_, by simp [rows, atItem], project_source sha h q i tx item
      (Wire.ViewWireSpec.transaction_at domain.wire hit).1 admitted⟩
  refine ⟨⟨⟨domain.wire, ?_, ?_⟩, rfl, (Identity.PreV5.identify_iff ..).mp rfl,
    TransactionMerkle.treeSpec_reduce _ _, AuthorizationMerkle.reduce_sound _ _ _ reduced⟩, allRows⟩
  · simpa only [List.length_map, List.length_zipIdx] using domain.length
  · intro i tx hit
    obtain ⟨row, atRow, ordinal, cursor, _⟩ := allRows i tx hit
    exact ⟨row, atRow, ordinal, cursor⟩

/-- No additional guard or primitive-availability assumption after planning. -/
theorem planned_constructs {q p} (ok : preflight q = .ok p) (sha h) :
    ∃ r, decodeExact sha h q = .ok r ∧ Source sha h q r := by
  have ready := preflight_sound ok
  let leaves := (p.items.zipIdx.map (project sha h q.job)).map Row.authorization
  have len : leaves.length = p.view.transactions.length := by simp [leaves, ready.length]
  have ne : leaves ≠ [] := by
    intro nil
    apply ready.nonempty
    exact List.length_eq_zero_iff.mp (by rw [← len, nil]; rfl)
  obtain ⟨root,reduced,_⟩ := AuthorizationMerkle.reduce_complete h leaves
    MixedBlockCommitments.maxPaddedLeaves ne (by rw [AuthorizationMerkle.paddedLength, len]; exact ready.padded)
  have done : ∃ r, decodeExact sha h q = .ok r := by
    simp only [decodeExact, construct, bind_ok, map_ok, pure_ok]
    exact ⟨_, p, ok, root, reduced, rfl⟩
  exact done.imp fun _ success => ⟨success, decode_source success⟩

end Zcash.Experimental.NU8.Block

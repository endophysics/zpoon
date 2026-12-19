module

public import Zcash.Experimental.NU8.Block.StagedProofs
public import Zcash.Experimental.NU8.Block.ResolverSource
import Zcash.Transaction.Identity.V5.Properties

@[expose] public section

namespace Zcash.Experimental.NU8.Block
open Zcash.Transaction Zcash.Primitives Zcash.Commitments Zcash.Experimental.NU8

/-- The two blocks are framed separately. Pre-V5 identity covers all bytes;
modern identity covers effects only. No absolute position or digest equality
is required. For V7 both typed readings must come from their own intervals. -/
inductive SameEffects : Wire.Tx → Wire.Tx → Prop where
  | legacy {v w} : Identity.PreV5.IdentityDomain v → Identity.PreV5.IdentityDomain w →
      Identity.PreV5.originalBytes (Wire.Tx.old v).source =
        Identity.PreV5.originalBytes (Wire.Tx.old w).source → SameEffects (.old v) (.old w)
  | v5 {v w} : Digest.V5.Fields.effectPayload v = Digest.V5.Fields.effectPayload w →
      SameEffects (.old (.v5 v)) (.old (.v5 w))
  | v6 {v w} : Digest.V6.Fields.effectPayload v = Digest.V6.Fields.effectPayload w →
      SameEffects (.old (.v6 v)) (.old (.v6 w))
  | v7 {v w} : (∀ a b, Digest.V7.Source (Wire.Tx.v7 v).source a →
      Digest.V7.Source (Wire.Tx.v7 w).source b →
      (Digest.V7.fields a).effects = (Digest.V7.fields b).effects) → SameEffects (.v7 v) (.v7 w)

private theorem legacy_id {sha h q i v row} (dom : Identity.PreV5.IdentityDomain v)
    (leaf : Leaf sha h q i (.old v) row) :
    row.txid = Identity.PreV5.identify sha (Identity.PreV5.originalBytes (Wire.Tx.old v).source) := by
  cases v <;> first | exact False.elim dom | exact leaf.2.1

private theorem same_id {sha h q p i tx ty x y}
    (a : Leaf sha h q i tx x) (b : Leaf sha h p i ty y)
    (wx : Wire.TxSpec tx.cursor tx tx.next) (wy : Wire.TxSpec ty.cursor ty ty.next)
    (effects : SameEffects tx ty) : x.txid = y.txid := by
  cases effects with
  | legacy dx dy eq => rw [legacy_id dx a, legacy_id dy b, eq]
  | @v5 v w eq =>
    have left : V5.ViewWireSpec v.cursor v v.next := wx
    have right : V5.ViewWireSpec w.cursor w w.next := wy
    rw [a.2.1, b.2.1, Identity.V5.digest_eq_of_effectPayload h left right eq]
  | @v6 v w eq =>
    have left : V6.ViewWireSpec v.cursor v v.next := wx
    have right : V6.ViewWireSpec w.cursor w w.next := wy
    rw [a.2.1, b.2.1, Digest.V6.Fields.txid_eq_of_effectPayload h left right eq]
  | v7 eq =>
    obtain ⟨av,ar,ax,_,_,one⟩ := a
    obtain ⟨bv,br,by',_,_,two⟩ := b
    have same := eq av bv one.ready.original two.ready.original
    have first : ar.txid = (Digest.V7.Meaning.identityTree (Digest.V7.fields av).effects).eval h := one.messages.txid
    have second : br.txid = (Digest.V7.Meaning.identityTree (Digest.V7.fields bv).effects).eval h := two.messages.txid
    simp only [Row.txid, ax, by', first, second, same]

/-- Authorization changes may move later spans. Each authorization tree is
still built from its own complete inventory; no hash inequality is asserted. -/
theorem authorization_change {sha h q p a b}
    (x : Source sha h q a) (y : Source sha h p b)
    (lengths : a.view.transactions.length = b.view.transactions.length)
    (effects : ∀ (i : Nat) tx ty, a.view.transactions[i]? = some tx → b.view.transactions[i]? = some ty →
      SameEffects tx ty) :
    a.rows.map Row.txid = b.rows.map Row.txid ∧ a.transactionTree = b.transactionTree ∧
    AuthorizationMerkle.TreeSpec h (a.rows.map Row.authorization) a.authorizationRoot ∧
    AuthorizationMerkle.TreeSpec h (b.rows.map Row.authorization) b.authorizationRoot := by
  have ids : a.rows.map Row.txid = b.rows.map Row.txid := by
    apply List.ext_getElem (by simp only [List.length_map, x.count, y.count, lengths])
    intro i ha hb
    have left := List.getElem?_eq_getElem (show i < a.view.transactions.length by simpa [x.count] using ha)
    have right := List.getElem?_eq_getElem (show i < b.view.transactions.length by simpa [y.count] using hb)
    obtain ⟨ra,aa,_,_,la⟩ := x.every i _ left
    obtain ⟨rb,bb,_,_,lb⟩ := y.every i _ right
    have id := same_id la lb (Wire.ViewWireSpec.transaction_at x.wire left).1
      (Wire.ViewWireSpec.transaction_at y.wire right).1 (effects i _ _ left right)
    have ea := (List.getElem?_eq_some_iff.mp aa).choose_spec
    have eb := (List.getElem?_eq_some_iff.mp bb).choose_spec
    rw [List.getElem_map, List.getElem_map, ea, eb, id]
  exact ⟨ids, TransactionMerkle.TreeSpec.deterministic (ids ▸ x.transactions) y.transactions,
    x.authorization, y.authorization⟩

private theorem guard_ok {p : Prop} [Decidable p] {x : Except HeaderError Checked} {e y} :
    (if p then x else .error e) = .ok y ↔ p ∧ x = .ok y := by
  by_cases hp : p <;> simp [hp]

theorem check_sound {h ctx b out} (ok : check h ctx b = .ok out) : HeaderMatch h ctx b out := by
  simp only [check, compareHeader, guard_ok, Except.ok.injEq] at ok
  obtain ⟨mode, _, parent, ⟨epoch, branches⟩, merkle, claimed, rfl⟩ := ok
  exact ⟨mode, parent, epoch, List.all_eq_true.mp branches, merkle,
    HistoryAuthorization.combine_sound .., claimed⟩

/-- The same endpoint result, context and parent are used at every index.
No external manifest, historical DTO for V7, or assumed digest equality. -/
theorem checked_resolution {sha input b ctx checked profile parent funding out}
    (parsed : decodeExact sha Blake2b256.Model.hash input = .ok b)
    (matched : check Blake2b256.Model.hash ctx b = .ok checked)
    (accepted : (Resolver.submit profile b ctx parent funding input.job input.budget).2 = .ok (.ok out)) :
    Source sha Blake2b256.Model.hash input b ∧ HeaderMatch Blake2b256.Model.hash ctx b checked ∧
    parent.economics.cut = ctx.cut ∧ out.rows.length = b.view.transactions.length ∧
    ∃ q : Coins.Request, q.parent = parent ∧ q.transactions = Resolver.manifest b ∧
      (Authorization.submit profile q).2 = .ok out ∧
      ∀ i tx, b.view.transactions[i]? = some tx →
        ∃ row resolved, b.rows[i]? = some row ∧ out.rows[i]? = some resolved ∧
          row.ordinal = i ∧ row.source = tx.source ∧ resolved.frame.request = Resolver.occurrence row ∧
          resolved.frame.txid = row.txid ∧ Coins.Original q.parameters (Resolver.occurrence row) resolved.frame ∧
          Resolver.sameRoots row resolved.frame = true ∧ Coins.Aligned resolved.frame.inputs resolved.spent := by
  have src := decode_source parsed
  obtain ⟨q,made,ok,same⟩ := Resolver.submit_success accepted
  obtain ⟨_,cut,_,_,_,_,manifest,_⟩ := Resolver.request_sound made
  exact ⟨src, check_sound matched, cut, Resolver.original_count src.toInventory made ok,
    q, same, manifest, ok, fun _ _ hit => Resolver.original_index src.toInventory made ok hit⟩

end Zcash.Experimental.NU8.Block

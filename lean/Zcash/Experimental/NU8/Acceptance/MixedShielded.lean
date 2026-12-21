module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs
public import Zcash.Validation.Historical.SaplingAuthorizationExec
public import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded

open Zcash.Experimental.NU8
open Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256
abbrev OldView := ActionAuthorization.TxView

/-- The legacy message is computed from exactly the resolved output vector.
PQ outputs cannot be silently reinterpreted as legacy outputs. -/
def previous (r : Coins.Resolved) : Except String (List Output) :=
  r.spent.mapM fun c => match c.payload with
    | .legacy o => .ok ⟨o.value, o.scriptPubKey⟩
    | .pq _ => .error "oldSpentKind"

/-- Simultaneous ordered relation between the one resolved inventory and
historical signing outputs; neither truncation nor extra outputs is permitted. -/
inductive LegacyPrevious : List Coins.Coin → List Output → Prop where
  | nil : LegacyPrevious [] []
  | cons {c cs o os} :
      c.payload = .legacy ⟨o.value, o.scriptPubKey⟩ →
      LegacyPrevious cs os → LegacyPrevious (c :: cs) (o :: os)

private theorem previous_list {coins outputs}
    (ok : coins.mapM (fun (c : Coins.Coin) => (match c.payload with
      | .legacy o => .ok ⟨o.value, o.scriptPubKey⟩
      | .pq _ => .error "oldSpentKind" : Except String Output)) = .ok outputs) :
    LegacyPrevious coins outputs := by
  induction coins generalizing outputs with
  | nil =>
    simp [pure, Except.pure] at ok
    subst outputs
    exact .nil
  | cons coin coins ih =>
    cases payload : coin.payload with
    | pq o => simp [List.mapM_cons, payload, bind, Except.bind] at ok
    | legacy o =>
      cases tailAt : coins.mapM (fun (c : Coins.Coin) => (match c.payload with
        | .legacy o => .ok ⟨o.value, o.scriptPubKey⟩
        | .pq _ => .error "oldSpentKind" : Except String Output)) with
      | error error => simp [List.mapM_cons, payload, bind, Except.bind, tailAt, Functor.map, Except.map] at ok
      | ok tail =>
        simp [List.mapM_cons, payload, bind, Except.bind, tailAt, Functor.map, Except.map, pure, Except.pure] at ok
        subst outputs
        exact .cons payload (ih tailAt)

theorem previous_source {r outputs} (ok : previous r = .ok outputs) :
    LegacyPrevious r.spent outputs := previous_list ok

inductive OldPool where
  | sapling | orchard | ironwood
  deriving DecidableEq, Repr

/-- Present bundles, including output-only Sapling and zero-valued bundles,
are retained in source order. -/
def pools (v : OldView) : List OldPool :=
  let sapling := SaplingAuthorization.componentOf v
  (if sapling.bindingSig.isSome then [.sapling] else []) ++
  (match v.region .orchard with
   | some o => if o.tail.isSome then [.orchard] else []
   | none => []) ++
  (match v.region .ironwood with
   | some o => if o.tail.isSome then [.ironwood] else []
   | none => [])

theorem sapling_pool_present (v : OldView)
    (present : (SaplingAuthorization.componentOf v).bindingSig.isSome = true) :
    OldPool.sapling ∈ pools v := by
  simp [pools, present]

theorem orchard_pool_present (v : OldView) {component}
    (region : v.region .orchard = some component) (present : component.tail.isSome = true) :
    OldPool.orchard ∈ pools v := by
  simp [pools, region, present]

theorem ironwood_pool_present (v : OldView) {component}
    (region : v.region .ironwood = some component) (present : component.tail.isSome = true) :
    OldPool.ironwood ∈ pools v := by
  simp [pools, region, present]

structure OldRow where
  ordinal : Nat
  resolved : Coins.Resolved
  view : OldView
  previousOutputs : List Output
  message : Digest
  pools : List OldPool

inductive Row where
  | old (row : OldRow)
  | modern (jobs : List Authorization.Shielded.Job)

structure Plan where
  prepared : Policy.Prepared
  rows : List Row

def old (index : Nat) (r : Coins.Resolved) (v : OldView) : Except String Row := do
  let outputs ← previous r
  let message ← (v.checkedMessage Model.hash outputs).mapError fun _ => "oldMessage"
  return .old ⟨index, r, v, outputs, message, pools v⟩

/-- An old row's message is the historical V5/V6 digest evaluated over the
very vector produced from its resolved coins, not a supplied digest. -/
theorem old_sound {index r v result}
    (ok : old index r v = .ok result) :
    ∃ outputs message, previous r = .ok outputs ∧
      v.checkedMessage Model.hash outputs = .ok message ∧
      result = .old ⟨index, r, v, outputs, message, pools v⟩ := by
  simp only [old, Coins.bind_success, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨outputs, prev, message, digest, same⟩ := ok
  cases h : v.checkedMessage Model.hash outputs with
  | error e => simp [h, Except.mapError] at digest
  | ok m =>
    simp [h, Except.mapError] at digest
    subst m
    exact ⟨outputs, message, prev, h, same.symm⟩

/-- The historical digest implementation refines the independent source
message relation for either original old-format wire grammar. -/
theorem old_message_source {index r v result}
    (ok : old index r v = .ok result) (wire : v.Wire) :
    ∃ outputs message, previous r = .ok outputs ∧
      v.CommonMessage Model.hash outputs message ∧
      result = .old ⟨index, r, v, outputs, message, pools v⟩ := by
  obtain ⟨outputs, message, previousAt, computed, resultAt⟩ := old_sound ok
  refine ⟨outputs, message, previousAt, ?_, resultAt⟩
  cases v with
  | v5 view =>
    cases h : Zcash.Transaction.SignatureDigest.V5.digest Model.hash view
        (V5SignatureDigest.shieldedContext outputs) with
    | error err => simp [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have eq : digest.raw = message := by
        simpa [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff Model.hash _ wire digest).mp h
  | v6 view =>
    cases h : Zcash.Transaction.SignatureDigest.V6.digest Model.hash view
        (V6SignatureDigest.shieldedContext outputs) with
    | error err => simp [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have eq : digest.raw = message := by
        simpa [ActionAuthorization.TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff Model.hash _ wire digest).mp h

def row (cut : Fees.Cut) (i : Nat) (tx : Block.Wire.Tx) (r : Coins.Resolved)
    (sig : Option Zcash.Transaction.Digest.V7.Computed) : Except String Row := do
  if r.frame.request.ordinal ≠ i ∨ r.frame.request.source ≠ tx.source then
    throw "rowSource"
  match tx, r.frame.body, sig with
  | .old (.v5 v), .old _, none => old i r (.v5 v)
  | .old (.v6 v), .old _, none => old i r (.v6 v)
  | .v7 v, .modern view roots, some s =>
    -- Block framing leaves the suffix visible; the resolver narrows the
    -- cursor limit to this transaction. Compare the same bounded view.
    let bounded := { v with cursor := (Block.Wire.Tx.v7 v).source }
    if s.view.envelope ≠ bounded ∨ view.envelope ≠ bounded ∨
        s.result.txid ≠ roots.txid ∨ s.result.auth ≠ roots.auth then
      throw "rowDigest"
    (Authorization.Shielded.schedule cut (some s)).map Row.modern
  | _, _, _ => .error "rowFormat"

/-- All three lists are traversed together. Neither truncating zip nor a
caller-supplied list of requested transactions can omit an occurrence. -/
def rows (cut : Fees.Cut) : Nat → List Block.Wire.Tx → List Coins.Resolved →
    List (Option Zcash.Transaction.Digest.V7.Computed) → Except String (List Row)
  | _, [], [], [] => .ok []
  | i, tx :: txs, r :: rs, sig :: sigs => do
    let first ← row cut i tx r sig
    let rest ← rows cut (i + 1) txs rs sigs
    return first :: rest
  | _, _, _, _ => .error "rowCount"

def prepare (p : Policy.Prepared) : Except String Plan := do
  let result ← rows p.request.parent.economics.cut 0 p.block.view.transactions
    p.proposal.rows p.proposal.signatures
  return ⟨p, result⟩

/-- The scheduler never removes a source occurrence. -/
theorem rows_length {cut i txs rs sigs result}
    (ok : rows cut i txs rs sigs = .ok result) : result.length = txs.length := by
  induction txs generalizing i rs sigs result with
  | nil =>
    cases rs <;> cases sigs <;> simp_all [rows]
  | cons tx txs ih =>
    cases rs with
    | nil => simp [rows] at ok
    | cons r rs =>
      cases sigs with
      | nil => simp [rows] at ok
      | cons sig sigs =>
        simp only [rows, Coins.bind_success, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨row, _, rest, tail, rfl⟩ := ok
        simp [ih tail]

theorem prepare_length {p plan} (ok : prepare p = .ok plan) :
    plan.rows.length = p.block.view.transactions.length := by
  simp only [prepare, Coins.bind_success, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨result, h, rfl⟩ := ok
  exact rows_length h

/-- Each output row is the result of dispatching exactly the three inputs
at the same physical ordinal. -/
theorem rows_at {cut start txs rs sigs result} (ok : rows cut start txs rs sigs = .ok result)
    {i : Nat} {tx} (hit : txs[i]? = some tx) :
    ∃ r sig out, rs[i]? = some r ∧ sigs[i]? = some sig ∧ result[i]? = some out ∧
      row cut (start + i) tx r sig = .ok out := by
  induction txs generalizing start rs sigs result i with
  | nil => simp at hit
  | cons first tail ih =>
    cases rs with
    | nil => simp [rows] at ok
    | cons r rs =>
      cases sigs with
      | nil => simp [rows] at ok
      | cons sig sigs =>
        simp only [rows, Coins.bind_success, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨out, firstOk, rest, restOk, rfl⟩ := ok
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
          subst tx
          exact ⟨r, sig, out, rfl, rfl, rfl, by simpa using firstOk⟩
        | succ i =>
          obtain ⟨r', sig', out', hr, hs, ho, dispatch⟩ :=
            ih restOk (by simpa using hit)
          exact ⟨r',sig',out',hr,hs,ho,by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using dispatch⟩

theorem prepare_at {p plan} (ok : prepare p = .ok plan) {i : Nat} {tx}
    (hit : p.block.view.transactions[i]? = some tx) :
    ∃ r sig out, p.proposal.rows[i]? = some r ∧ p.proposal.signatures[i]? = some sig ∧
      plan.rows[i]? = some out ∧ row p.request.parent.economics.cut i tx r sig = .ok out := by
  simp only [prepare, Coins.bind_success, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨result, prepared, rfl⟩ := ok
  simpa using rows_at prepared hit

end Zcash.Experimental.NU8.Acceptance.MixedShielded

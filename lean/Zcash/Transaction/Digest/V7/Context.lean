module

public import Zcash.Transaction.Digest.V7.Types
public import Zcash.Transaction.V7.Transparent.Sites
public import Zcash.Transaction.V7.Shielded.Sites
public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Types Zcash.Encoding.Fields Zcash.Encoding.Words

def transparentSite (s : Transparent.Site) : Site :=
  ⟨⟨s.owner.key, (match s.kind with | .legacy => .legacy | .pq => .pq), some s.index⟩,
    s.record.info.extract s.owner.envelope.cursor.bytes⟩

def shieldedSite (s : Shielded.UseSite) : Site :=
  ⟨⟨s.owner.key, (match s.role with | .spend .. => .spend | .action .. => .action | .binding => .binding), s.role.index⟩,
    s.record.info.extract s.owner.authCursor.bytes⟩

def inventory (v : Joined) : List Site :=
  (v.transparent.toList.flatMap fun x =>
    (Transparent.sites x .legacy ++ Transparent.sites x .pq).map transparentSite) ++
  (v.shielded.sapling.toList.flatMap fun x =>
    (Shielded.spendSites x ++ [Shielded.saplingBinding x]).map shieldedSite) ++
  (v.shielded.orchard.toList.flatMap fun x =>
    (Shielded.actionSites x ++ [Shielded.protocolBinding x]).map shieldedSite) ++
  (v.shielded.ironwood.toList.flatMap fun x =>
    (Shielded.actionSites x ++ [Shielded.protocolBinding x]).map shieldedSite)

def indexBytes (i : Nat) : Option ByteArray :=
  if i < 65536 then some (appendLE .empty 2 i) else none

def inputLists (v : Joined) : List Transparent.InputView × List Transparent.InputView :=
  match v.transparent with
  | none => ([], [])
  | some x => (x.body.effects.inputs, x.body.effects.pqInputs)

def CoinsMatch (v : Joined) (occurrence : Nat) (coins : Coins) : Prop :=
  coins.occurrence = occurrence ∧
  coins.legacy.map (·.outpoint) = (inputLists v).1.map (·.data.previousOutput) ∧
  coins.pq.map (·.outpoint) = (inputLists v).2.map (·.data.previousOutput) ∧
  (∀ c ∈ coins.legacy, I64InRange c.output.value ∧ c.output.scriptPubKey.size ≤ maxCompactSize64) ∧
  (∀ c ∈ coins.pq, I64InRange c.output.value)

instance (v occurrence coins) : Decidable (CoinsMatch v occurrence coins) := by
  unfold CoinsMatch; infer_instance

def outpoint (p : OutPoint) : ByteArray :=
  appendUInt32 p.hash.toWireBytes p.index

def legacyContext (input : Transparent.Input) (coin : LegacySpentCoin) (idx : ByteArray) : ByteArray :=
  let extent := 48 + varBytesWidth coin.output.scriptPubKey.size + idx.size
  let b := (ByteArray.emptyWithCapacity extent).fastAppend (outpoint input.previousOutput)
  let b := appendI64 b coin.output.value
  let b := appendVarBytes b coin.output.scriptPubKey
  (appendUInt32 b input.sequence).fastAppend idx

def pqContext (input : Transparent.Input) (coin : PQSpentCoin) (idx : ByteArray) : ByteArray :=
  let b := ("ZTxPqSigContext_".toUTF8).fastAppend (outpoint input.previousOutput)
  let b := appendI64 b coin.output.value
  let b := appendLE (appendLE b 1 coin.output.format.toNat) 1 coin.output.scheme.toNat
  let b := b.fastAppend coin.output.commitment.toWireBytes
  (appendUInt32 b input.sequence).fastAppend idx

structure ContextIndex where
  legacyInputs : Array Transparent.InputView
  pqInputs : Array Transparent.InputView
  legacyCoins : Array LegacySpentCoin
  pqCoins : Array PQSpentCoin

def contextIndex (v : Joined) (coins : Coins) : ContextIndex :=
  ⟨(inputLists v).1.toArray, (inputLists v).2.toArray, coins.legacy.toArray, coins.pq.toArray⟩

def contextIndexed (index : ContextIndex) (s : Site) : Except SignError ByteArray :=
  match s.id.kind, s.id.index with
  | .binding, none => .ok .empty
  | .spend, some i | .action, some i =>
      match indexBytes i with | some b => .ok b | none => .error .overflow
  | .legacy, some i =>
      if i < 65536 then
        match index.legacyInputs[i]?, index.legacyCoins[i]? with
        | some input, some coin => .ok (legacyContext input.data coin (appendLE .empty 2 i))
        | _, _ => .error .site
      else .error .overflow
  | .pq, some i =>
      if i < 65536 then
        match index.pqInputs[i]?, index.pqCoins[i]? with
        | some input, some coin => .ok (pqContext input.data coin (appendLE .empty 2 i))
        | _, _ => .error .site
      else .error .overflow
  | _, _ => .error .site

def context (v : Joined) (coins : Coins) (s : Site) : Except SignError ByteArray :=
  contextIndexed (contextIndex v coins) s

def suffixOK (s : SiteId) (sig : ByteArray) : Bool :=
  s.kind != .legacy || sig.isEmpty || sig[sig.size - 1]? == some 1

def selected (v : Joined) : Selection → Except SignError (List Site)
  | .all => .ok (inventory v)
  | .one id => match (inventory v).find? (fun s => s.id == id) with
    | none => .error .site | some s => .ok [s]
  | .demand id sig => if id.kind = .legacy then
    match (inventory v).find? (fun s => s.id == id) with
    | none => .error .site
    | some s => if suffixOK id sig then .ok [s] else .error .suffix
    else .error .site

def signSiteIndexed (index : ContextIndex) (s : Site) : Except SignError Signing :=
  if s.info = ByteArray.mk #[0] then
    match contextIndexed index s with
    | .error e => .error e
    | .ok bytes => .ok ⟨s, bytes⟩
  else .error .metadata

def signSite (v : Joined) (coins : Coins) (s : Site) : Except SignError Signing :=
  signSiteIndexed (contextIndex v coins) s

def signSites (v : Joined) (coins : Coins) (sites : List Site) : Except SignError (List Signing) :=
  let index := contextIndex v coins
  sites.mapM (signSiteIndexed index)

def select (v : Joined) (occurrence : Nat) (coins : Coins) (selection : Selection) : Except SignError (List Signing) :=
  if CoinsMatch v occurrence coins then
    match selected v selection with
    | .ok sites => signSites v coins sites
    | .error e => .error e
  else .error .coins

end Zcash.Transaction.Digest.V7

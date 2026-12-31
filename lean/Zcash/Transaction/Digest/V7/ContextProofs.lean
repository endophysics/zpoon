module

public import Zcash.Transaction.Digest.V7.Context
public import Zcash.Transaction.Digest.V7.Spec
public import Zcash.Transaction.V7.Transparent.IndexProofs
public import Zcash.Transaction.V7.Shielded.SiteProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Encoding.Fields Zcash.Encoding.Words

/-- The selected values are supplied by a resolver, not authenticated here. -/
def Fidelity (coins : Coins) (legacy : List LegacySpentCoin) (pq : List PQSpentCoin) : Prop :=
  coins.legacy = legacy ∧ coins.pq = pq

theorem fidelity_compose {v occurrence coins legacy pq}
    (association : CoinsMatch v occurrence coins) (fidelity : Fidelity coins legacy pq) :
    legacy.map (·.outpoint) = (inputLists v).1.map (·.data.previousOutput) ∧
    pq.map (·.outpoint) = (inputLists v).2.map (·.data.previousOutput) := by
  obtain ⟨rfl, rfl⟩ := fidelity
  exact ⟨association.2.1, association.2.2.1⟩

theorem indexBytes_iff (i : Nat) (b : ByteArray) :
    indexBytes i = some b ↔ i < 65536 ∧ b = appendLE .empty 2 i := by
  by_cases h : i < 65536 <;> simp [indexBytes, h, eq_comm]

theorem indexBytes_readback {i b} (h : indexBytes i = some b) :
    b.size = 2 ∧ LESpec 2 ⟨b, 0, b.size⟩ i ⟨b, 2, b.size⟩ := by
  obtain ⟨hi, rfl⟩ := (indexBytes_iff i b).1 h
  exact ⟨by simp [appendLE_size], by simpa [appendLE_size] using appendLE_spec .empty 2 i hi⟩

/-- No signing input is lost in the transparent site pairing on a parsed body. -/
theorem transparent_inventory_lengths (x : Transparent.Owned)
    (body : Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body) :
    (Transparent.sites x .legacy).length = x.body.effects.inputs.length ∧
    (Transparent.sites x .pq).length = x.body.effects.pqInputs.length :=
  ⟨Transparent.sites_length x body .legacy, Transparent.sites_length x body .pq⟩

theorem legacyContext_bytes (input : Transparent.Input) (coin : LegacySpentCoin) (idx : ByteArray) :
    legacyContext input coin idx = Meaning.point input ++ Meaning.signed coin.output.value ++
      Meaning.sized coin.output.scriptPubKey ++ Meaning.le 4 input.sequence.toNat ++ idx := by
  simp only [legacyContext, outpoint, Meaning.point, Meaning.signed, Meaning.le, Meaning.sized,
    Meaning.cs, appendUInt32, appendI64, i64Bits, appendVarBytes, ByteArray.fastAppend_eq,
    show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl,
    ByteArray.empty_append]
  rw [appendLE_prefix _ 4, appendLE_prefix _ 8, appendCompactSize64_prefix, appendLE_prefix _ 4]
  simp only [ByteArray.append_assoc, Int.reducePow]

theorem pqContext_bytes (input : Transparent.Input) (coin : PQSpentCoin) (idx : ByteArray) :
    pqContext input coin idx = "ZTxPqSigContext_".toUTF8 ++ Meaning.point input ++
      Meaning.pq coin.output ++ Meaning.le 4 input.sequence.toNat ++ idx := by
  simp only [pqContext, outpoint, Meaning.point, Meaning.pq, Meaning.signed, Meaning.le,
    appendUInt32, appendI64, i64Bits, ByteArray.fastAppend_eq]
  rw [appendLE_prefix _ 4, appendLE_prefix _ 8, appendLE_prefix _ 1, appendLE_prefix _ 1,
    appendLE_prefix _ 4]
  simp only [ByteArray.append_assoc, Int.reducePow]

/-- Site-specific bytes, independently described as original input and selected coin fields. -/
def ContextBytes (v : Joined) (coins : Coins) (s : Site) (bytes : ByteArray) : Prop :=
  match s.id.kind, s.id.index with
  | .binding, none => bytes = .empty
  | .spend, some i | .action, some i =>
      i < 65536 ∧ bytes = appendLE .empty 2 i
  | .legacy, some i =>
      i < 65536 ∧ ∃ input coin,
        (inputLists v).1[i]? = some input ∧ coins.legacy[i]? = some coin ∧
        bytes = Meaning.point input.data ++ Meaning.signed coin.output.value ++
          Meaning.sized coin.output.scriptPubKey ++ Meaning.le 4 input.data.sequence.toNat ++ Meaning.le 2 i
  | .pq, some i =>
      i < 65536 ∧ ∃ input coin,
        (inputLists v).2[i]? = some input ∧ coins.pq[i]? = some coin ∧
        bytes = "ZTxPqSigContext_".toUTF8 ++ Meaning.point input.data ++ Meaning.pq coin.output ++
          Meaning.le 4 input.data.sequence.toNat ++ Meaning.le 2 i
  | _, _ => False

theorem context_iff (v : Joined) (coins : Coins) (s : Site) (bytes : ByteArray) :
    context v coins s = .ok bytes ↔ ContextBytes v coins s bytes := by
  cases s with
  | mk id info =>
    cases id with
    | mk key kind idx =>
      cases kind <;> cases idx with
      | none => simp [context, contextIndexed, ContextBytes, eq_comm]
      | some i =>
        all_goals
          by_cases h : i < 65536 <;>
          simp [context, contextIndexed, contextIndex, ContextBytes, indexBytes, h, Meaning.le,
            legacyContext_bytes, pqContext_bytes]
        all_goals
          cases h1 : (inputLists v).1[i]? <;> cases h2 : coins.legacy[i]? <;>
          cases h3 : (inputLists v).2[i]? <;> cases h4 : coins.pq[i]? <;>
          try simp only [reduceCtorEq, Option.some.injEq, Except.ok.injEq, exists_eq_left']
        all_goals first | exact eq_comm | simp

inductive SigningRows (v : Joined) (coins : Coins) : List Site → List Signing → Prop
  | nil : SigningRows v coins [] []
  | cons {s sites bytes rows} :
      s.info = ByteArray.mk #[0] → ContextBytes v coins s bytes →
      SigningRows v coins sites rows →
      SigningRows v coins (s :: sites) (⟨s, bytes⟩ :: rows)

theorem SigningRows.sites {v coins sites rows} (h : SigningRows v coins sites rows) :
    rows.map Signing.site = sites := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Every transparent source index is paired with exactly one authorization,
and the pair's metadata and owner are projected into the inventory. -/
theorem transparent_inventory_source (v : Joined) (x : Transparent.Owned)
    (present : v.transparent = some x) (owner : x.owner.Original v.envelope)
    (body : Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (kind : Transparent.Kind) :
    x.owner.Original v.envelope ∧
    (Transparent.sites x kind).length =
      (match kind with | .legacy => x.body.effects.inputs | .pq => x.body.effects.pqInputs).length ∧
    ∀ s ∈ Transparent.sites x kind,
      Transparent.SiteAt x kind s ∧ transparentSite s ∈ inventory v := by
  refine ⟨owner, Transparent.sites_length x body kind, ?_⟩
  intro s member
  refine ⟨(Transparent.sites_iff x kind s).1 member, ?_⟩
  cases kind with
  | legacy => simp [inventory, present]; exact Or.inl ⟨s, member, rfl⟩
  | pq => simp [inventory, present]; exact Or.inr (Or.inl ⟨s, member, rfl⟩)

/-- Shielded source parsing establishes no zip truncation and the original
local index of every Spend or Action. -/
theorem sapling_inventory_source (v : Joined) (c : Cursor)
    (source : Shielded.Source c v.shielded) (x : Shielded.Owned Shielded.Sapling.View)
    (present : v.shielded.sapling = some x) :
    (Shielded.spendSites x).length = x.body.effects.spends.length ∧
    (∀ (i : Nat) (spend : Zcash.Pools.Sapling.WireV5.Spend.View), x.body.effects.spends[i]? = some spend →
      ∃ proof sig, x.body.auth.spendProofs[i]? = some proof ∧ x.body.auth.spendSigs[i]? = some sig ∧
        (Shielded.spendSites x)[i]? = some (Shielded.UseSite.mk x.owner (.spend i spend.span proof) sig)) ∧
    (∀ s ∈ Shielded.spendSites x, shieldedSite s ∈ inventory v) ∧
    shieldedSite (Shielded.saplingBinding x) ∈ inventory v := by
  have h := source.saplingSites present
  refine ⟨h.2.1, h.2.2.1, ?_, ?_⟩
  · intro s hs
    simp [inventory, present]
    exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
  · simp [inventory, present]

theorem protocol_inventory_source (v : Joined) (c : Cursor)
    (source : Shielded.Source c v.shielded) (pool : Shielded.Pool)
    (x : Shielded.Owned Shielded.Protocol.View) (present : v.shielded.protocol pool = some x) :
    (Shielded.actionSites x).length = x.body.effects.actions.length ∧
    (∀ (i : Nat) (action : Zcash.Pools.Orchard.WireV5.Action.View), x.body.effects.actions[i]? = some action →
      ∃ sig, x.body.auth.actionSigs[i]? = some sig ∧
        (Shielded.actionSites x)[i]? = some (Shielded.UseSite.mk x.owner (.action i action.span x.body.auth.proof) sig)) ∧
    (∀ s ∈ Shielded.actionSites x, shieldedSite s ∈ inventory v) ∧
    shieldedSite (Shielded.protocolBinding x) ∈ inventory v := by
  have h := source.protocolSites pool present
  refine ⟨h.2.1, h.2.2.1, ?_, ?_⟩
  · intro s hs
    cases pool with
    | orchard =>
      simp [Shielded.Projection.protocol] at present
      simp [inventory, present]
      exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
    | ironwood =>
      simp [Shielded.Projection.protocol] at present
      simp [inventory, present]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
  · cases pool <;> simp [Shielded.Projection.protocol] at present <;>
      simp [inventory, present]

/-- Selection identifies the first original matching occurrence; all is complete. -/
def Chosen (v : Joined) (selection : Selection) (sites : List Site) : Prop :=
  match selection with
  | .all => sites = inventory v
  | .one id => ∃ s, (inventory v).find? (fun s => s.id == id) = some s ∧ sites = [s]
  | .demand id sig => id.kind = .legacy ∧ (sig.size = 0 ∨ sig[sig.size - 1]? = some 1) ∧
      ∃ s, (inventory v).find? (fun s => s.id == id) = some s ∧ sites = [s]

def Eligible (v : Joined) (occurrence : Nat) (coins : Coins) (selection : Selection)
    (signings : List Signing) : Prop :=
  CoinsMatch v occurrence coins ∧ ∃ sites, Chosen v selection sites ∧ SigningRows v coins sites signings

theorem suffixOK_legacy (id : SiteId) (sig : ByteArray) (h : id.kind = .legacy) :
    suffixOK id sig = true ↔ sig.size = 0 ∨ sig[sig.size - 1]? = some 1 := by
  simp [suffixOK, h, ByteArray.isEmpty]

theorem selected_iff (v : Joined) (selection : Selection) (sites : List Site) :
    selected v selection = .ok sites ↔ Chosen v selection sites := by
  cases selection with
  | all => simp [selected, Chosen, eq_comm]
  | one id =>
    simp only [selected, Chosen]
    cases h : (inventory v).find? (fun s => s.id == id) <;> simp [eq_comm]
  | demand id sig =>
    simp only [selected, Chosen]
    by_cases hk : id.kind = .legacy
    · have hs := suffixOK_legacy id sig hk
      by_cases ok : suffixOK id sig = true
      · have valid := hs.mp ok
        cases h : (inventory v).find? (fun s => s.id == id) <;>
          simp [hk, ok, eq_comm] at valid ⊢
        all_goals exact fun _ => valid
      · have invalid : ¬ (sig.size = 0 ∨ sig[sig.size - 1]? = some 1) :=
          fun valid => ok (hs.mpr valid)
        cases h : (inventory v).find? (fun s => s.id == id) <;>
          simp [hk, ok] at invalid ⊢
        all_goals
          intro hv _
          cases hv with
          | inl h => exact invalid.1 h
          | inr h => exact invalid.2 h
    · cases h : (inventory v).find? (fun s => s.id == id) <;> simp [hk]

theorem signSite_iff (v : Joined) (coins : Coins) (s : Site) (row : Signing) :
    signSite v coins s = .ok row ↔
      ∃ bytes, s.info = ByteArray.mk #[0] ∧ ContextBytes v coins s bytes ∧ row = ⟨s, bytes⟩ := by
  cases row with
  | mk site bytes =>
    by_cases h : s.info = ByteArray.mk #[0]
    · cases hc : context v coins s with
      | error e =>
        have hc' : contextIndexed (contextIndex v coins) s = .error e := hc
        simp [signSite, signSiteIndexed, h, hc', ← context_iff, hc]
      | ok b =>
        have hc' : contextIndexed (contextIndex v coins) s = .ok b := hc
        simp [signSite, signSiteIndexed, h, hc', ← context_iff, hc, Signing.mk.injEq, eq_comm]
    · simp [signSite, signSiteIndexed, h]

theorem signSites_nil (v : Joined) (coins : Coins) : signSites v coins [] = .ok [] := by
  simp [signSites, pure, Except.pure]

theorem signSites_cons (v : Joined) (coins : Coins) (s : Site) (sites : List Site) :
    signSites v coins (s :: sites) =
      match signSite v coins s with
      | .error e => .error e
      | .ok row => match signSites v coins sites with
        | .error e => .error e
        | .ok rows => .ok (row :: rows) := by
  cases hs : signSite v coins s <;> cases ht : signSites v coins sites <;>
    simp [signSites, signSite, List.mapM_cons, bind, Except.bind] at hs ht ⊢
  all_goals simp [hs, ht, pure, Except.pure]

theorem rows_iff (v : Joined) (coins : Coins) (sites : List Site) (rows : List Signing) :
    signSites v coins sites = .ok rows ↔ SigningRows v coins sites rows := by
  induction sites generalizing rows with
  | nil =>
    cases rows with
    | nil => exact ⟨fun _ => .nil, fun _ => signSites_nil _ _⟩
    | cons a b => rw [signSites_nil]; constructor <;> intro h <;> cases h
  | cons s sites ih =>
    cases h : signSite v coins s with
    | error e =>
      simp only [signSites_cons, h, reduceCtorEq, false_iff]
      intro rowsProof
      cases rowsProof with
      | cons info ctx rest =>
        have ok := (signSite_iff v coins s _).2 ⟨_, info, ctx, rfl⟩
        rw [h] at ok
        contradiction
    | ok row =>
      cases ht : signSites v coins sites with
      | error e =>
        simp only [signSites_cons, h, ht, reduceCtorEq, false_iff]
        intro r
        cases r with
        | cons info ctx rr =>
          have := (ih _).2 rr
          rw [ht] at this
          contradiction
      | ok tail =>
        simp only [signSites_cons, h, ht, Except.ok.injEq]
        constructor
        · intro eq
          subst rows
          obtain ⟨bytes, info, ctx, rfl⟩ := (signSite_iff v coins s row).1 h
          exact .cons info ctx ((ih _).1 ht)
        · intro r
          cases r with
          | cons info ctx rr =>
            have hs := (signSite_iff v coins s _).2 ⟨_, info, ctx, rfl⟩
            rw [h] at hs
            cases hs
            have hr := (ih _).2 rr
            rw [ht] at hr
            cases hr
            rfl

theorem CoinsMatch.legacy_at {v occurrence coins} (h : CoinsMatch v occurrence coins)
    {i : Nat} {coin : LegacySpentCoin} {input : Transparent.InputView}
    (hc : coins.legacy[i]? = some coin)
    (hi : (inputLists v).1[i]? = some input) :
    coin.outpoint = input.data.previousOutput := by
  have he := congrArg (fun xs => xs[i]?) h.2.1
  simpa [List.getElem?_map, hc, hi] using he

theorem CoinsMatch.pq_at {v occurrence coins} (h : CoinsMatch v occurrence coins)
    {i : Nat} {coin : PQSpentCoin} {input : Transparent.InputView}
    (hc : coins.pq[i]? = some coin)
    (hi : (inputLists v).2[i]? = some input) :
    coin.outpoint = input.data.previousOutput := by
  have he := congrArg (fun xs => xs[i]?) h.2.2.1
  simpa [List.getElem?_map, hc, hi] using he

theorem select_iff (v : Joined) (occurrence : Nat) (coins : Coins) (selection : Selection)
    (signings : List Signing) :
    select v occurrence coins selection = .ok signings ↔ Eligible v occurrence coins selection signings := by
  by_cases hc : CoinsMatch v occurrence coins
  · cases hs : selected v selection with
    | error e => simp [select, hc, hs, Eligible, ← selected_iff]
    | ok sites => simp [select, hc, hs, Eligible, ← selected_iff, rows_iff]
  · simp [select, hc, Eligible]

/-- An all-site success returns exactly the full inventory, in order. -/
theorem select_all_inventory {v occurrence coins rows}
    (h : select v occurrence coins .all = .ok rows) :
    rows.map Signing.site = inventory v := by
  have eligible := (select_iff v occurrence coins .all rows).1 h
  obtain ⟨_, sites, chosen, rowsProof⟩ := eligible
  exact rowsProof.sites.trans chosen

end Zcash.Transaction.Digest.V7

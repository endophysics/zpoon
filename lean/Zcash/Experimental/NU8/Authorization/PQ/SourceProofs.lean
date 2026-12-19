module
import all Init.Data.String.Defs

public import Zcash.Experimental.NU8.Authorization.PQ.Source
public import Zcash.Experimental.NU8.Authorization.ScopeProofs
public import Zcash.Transaction.V7.Transparent.IndexProofs
public import Zcash.Transaction.V7.Transparent.SiteProofs
public import Zcash.Transaction.V7.Envelope.LayoutProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Transaction.V7 Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256
open Zcash.Encoding.Fields Zcash.Network.Historical

/-- Source data and both indexed vectors are fixed by the same resolved row.
The enclosing Bound gives the original occurrence and complete signing vector. -/
def OriginalJob (j i : Nat) (r : Coins.Resolved) (s : Computed)
    (t : Transparent.Owned) (input : Transparent.InputView) (work : Job) : Prop :=
  ∃ record coin digest,
    let site : Transparent.Site := ⟨t.owner, .pq, i, input, record⟩
    (Transparent.sites t .pq)[i]? = some site ∧
    r.spent[t.body.effects.inputs.length + i]? = some coin ∧
    s.result.signatures[(Transparent.sites t .legacy).length + i]? = some digest ∧
    work = job j t site coin digest

theorem flatten_at {α : Type} {xs : List (List α)} {j i : Nat} {group x}
    (row : xs[j]? = some group) (found : group[i]? = some x) :
    xs.flatten[(xs.take j).flatten.length + i]? = some x := by
  induction xs generalizing j with
  | nil => simp at row
  | cons head tail ih =>
    cases j with
    | zero =>
      simp at row; subst group
      simpa using (List.getElem?_append_left (l₂ := tail.flatten)
        (List.getElem?_eq_some_iff.mp found).choose).trans found
    | succ j =>
      simp only [List.flatten_cons, List.take_succ_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih row

theorem supported_row {out : Coins.Proposal} (ok : supported out = true)
    {j : Nat} {r : Coins.Resolved} {s : Option Computed}
    (row : out.rows[j]? = some r) (signed : out.signatures[j]? = some s) :
    supportedRow r s = true := by
  simp only [supported, Bool.and_eq_true] at ok
  have all : (out.rows.zip out.signatures).all (fun (r, s) => supportedRow r s) = true :=
    ok.2
  have atPair : (out.rows.zip out.signatures)[j]? = some (r, s) := by
    simp [List.zip, List.getElem?_zipWith, row, signed]
  exact (List.all_eq_true.mp all) _ (List.mem_of_getElem? atPair)

theorem group_at {out : Coins.Proposal} {j : Nat} {r : Coins.Resolved} {s : Option Computed}
    (row : out.rows[j]? = some r) (signed : out.signatures[j]? = some s) :
    (groups out)[j]? = some (jobsFor r s) := by
  simp [groups, List.zip, List.getElem?_zipWith, row, signed]

/-- Creation, non-null, coinbase and variant obligations come from the same
source row whose scripts are projected. -/
theorem supported_local {r : Coins.Resolved} {v roots s t}
    (body : r.frame.body = .modern v roots) (present : v.transparent = some t)
    (ok : supportedRow r (some s) = true) :
    Transparent.PQCreationValid t ∧ Transparent.PQNonNullValid t ∧
    Transparent.CoinbaseInputsValid t ∧ Transparent.VariantsValid t .pq := by
  simp only [supportedRow, body, present, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨(Transparent.pqCreation_iff t).mp ok.1.1.1.1.1.1.1.1,
    (Transparent.pqNonNull_iff t).mp ok.1.1.1.1.1.1.1.2,
    (Transparent.coinbaseInputs_iff t).mp ok.1.1.1.1.1.1.2,
    (Transparent.pqVariants_iff t).mp ok.1.1.1.1.1.2⟩

theorem outputsFor_at {r : Coins.Resolved} {v roots t} (body : r.frame.body = .modern v roots)
    (present : v.transparent = some t) {i : Nat} {o}
    (atOutput : t.body.effects.pqOutputs[i]? = some o) :
    (outputsFor r)[i]? = some
      (r.frame.request.ordinal, ⟨t.owner, i, t.body.effects.outputs.length + i, .pq o⟩) := by
  simp [outputsFor, body, present, List.getElem?_map, atOutput]

theorem outputsFor_count {r : Coins.Resolved} {v roots t}
    (body : r.frame.body = .modern v roots) (present : v.transparent = some t) :
    (outputsFor r).length = t.body.effects.pqOutputs.length := by
  simp [outputsFor, body, present]

theorem output_at {out : Coins.Proposal} {j i : Nat} {r : Coins.Resolved} {v roots t o}
    (row : out.rows[j]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.transparent = some t) (atOutput : t.body.effects.pqOutputs[i]? = some o) :
    (outputs out)[((out.rows.map outputsFor).take j).flatten.length + i]? = some
      (r.frame.request.ordinal, ⟨t.owner, i, t.body.effects.outputs.length + i, .pq o⟩) := by
  have group : (out.rows.map outputsFor)[j]? = some (outputsFor r) := by simp [row]
  have result := flatten_at group (outputsFor_at body present atOutput)
  exact result

theorem outputs_count (out : Coins.Proposal) :
    (outputs out).length = (out.rows.map (fun r => (outputsFor r).length)).sum := by
  simp [outputs, Function.comp_def]

theorem job_script_size (j : Nat) (t : Transparent.Owned) (site : Transparent.Site)
    (coin : Coins.Coin) (digest : Digest)
    (valid : site.record.scriptSig.ValidFor site.owner.envelope.cursor.bytes) :
    (job j t site coin digest).script.size = (job j t site coin digest).span.length := by
  exact Span.extract_size valid

theorem job_count {r : Coins.Resolved} {v roots s t}
    (body : r.frame.body = .modern v roots) (present : v.transparent = some t)
    (supported : supportedRow r (some s) = true) :
    (jobsFor r (some s)).length = t.body.effects.pqInputs.length := by
  simp only [supportedRow, body, present, Bool.and_eq_true, decide_eq_true_eq] at supported
  simp only [jobsFor, body, present, List.length_map, List.length_zip, List.length_drop]
  omega

theorem job_at {r : Coins.Resolved} {v roots s t}
    (body : r.frame.body = .modern v roots) (present : v.transparent = some t)
    (supported : supportedRow r (some s) = true) {i : Nat} {input}
    (atInput : t.body.effects.pqInputs[i]? = some input) :
    ∃ work, (jobsFor r (some s))[i]? = some work ∧
      OriginalJob r.frame.request.ordinal i r s t input work := by
  simp only [supportedRow, body, present, Bool.and_eq_true, decide_eq_true_eq] at supported
  have hi := (List.getElem?_eq_some_iff.mp atInput).1
  have hs : i < (Transparent.sites t .pq).length := by omega
  have hc : t.body.effects.inputs.length + i < r.spent.length := by omega
  have hm : (Transparent.sites t .legacy).length + i < s.result.signatures.length := by omega
  have site := Transparent.sites_iff t .pq ((Transparent.sites t .pq)[i])
    |>.mp (List.getElem_mem _)
  obtain ⟨k, inp, rec, hi', hr, eq⟩ := site
  have index : k = i := by
    have := congrArg Transparent.Site.index eq
    simp [Transparent.sites] at this
    exact this.symm
  subst k
  have same : inp = input := by rw [atInput] at hi'; exact (Option.some.inj hi').symm
  subst inp
  let coin := r.spent[t.body.effects.inputs.length + i]
  let digest := s.result.signatures[(Transparent.sites t .legacy).length + i]
  refine ⟨job r.frame.request.ordinal t ⟨t.owner, .pq, i, input, rec⟩ coin digest, ?_,
    rec, coin, digest, ?_, ?_, ?_, rfl⟩
  · have siteAt : (Transparent.sites t .pq)[i]? =
        some ⟨t.owner, .pq, i, input, rec⟩ :=
      List.getElem?_eq_some_iff.mpr ⟨hs, eq⟩
    simp [jobsFor, body, present, List.zip, List.getElem?_zipWith, siteAt, hc, hm, coin, digest]
  · exact List.getElem?_eq_some_iff.mpr ⟨hs, eq⟩
  · exact List.getElem?_eq_some_iff.mpr ⟨hc, rfl⟩
  · exact List.getElem?_eq_some_iff.mpr ⟨hm, rfl⟩

private theorem signing_at {v coins sites rows} (signed : SigningRows v coins sites rows)
    {i : Nat} {s} (found : sites[i]? = some s) :
    ∃ bytes, rows[i]? = some ⟨s, bytes⟩ ∧ s.info = ByteArray.mk #[0] ∧
      ContextBytes v coins s bytes := by
  induction signed generalizing i with
  | nil => simp at found
  | cons info context _ ih =>
    cases i with
    | zero => simp at found; subst s; exact ⟨_, rfl, info, context⟩
    | succ i => exact ih found

private theorem inventory_at {v : Joined} {t} {i : Nat} {site}
    (present : v.transparent = some t)
    (atSite : (Transparent.sites t .pq)[i]? = some site) :
    (inventory v)[(Transparent.sites t .legacy).length + i]? = some (transparentSite site) := by
  have lt := (List.getElem?_eq_some_iff.mp atSite).choose
  simp only [inventory, present, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]
  simp [atSite]

/-- Full-vector variant-zero meaning, including every other resolved coin. -/
def message (r : Coins.Resolved) (s : Computed) (site : Transparent.Site)
    (bytes : ByteArray) : Digest :=
  Model.hash (Zcash.Transaction.Digest.V5.domain "ZcashSigHash_v7_")
    (Meaning.preimage Model.hash s.result.txid (Coins.signingCoins r) ⟨transparentSite site, bytes⟩)

theorem source_fields {p q out j x r v roots s} (h : Bound p q out j x r v roots s)
    {t} (present : v.transparent = some t) :
    t.owner.envelope.cursor = x.source ∧ t.owner.key = ⟨0, 0⟩ ∧
    Transparent.BodySpec t.owner.effectCursor t.owner.authCursor t.body := by
  have src := h.computation.ready.original
  rw [h.view] at src
  have select := src.transparentSelection
  rw [present] at select
  obtain ⟨owner, body⟩ := select
  obtain ⟨_, wire, _⟩ := src.envelope
  have lookup : Envelope.lookup v.envelope.effects 0 = some (t.owner.effect.1, t.owner.effect.2) := owner.2.2.1
  have mem := Envelope.lookup_mem lookup
  have key := wire.join_variant (k := t.owner.key)
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,mem.1,rfl⟩)))))
  have id : t.owner.key.typeId = 0 := mem.2
  rw [id, owner.1] at key
  refine ⟨?_, ?_, body⟩
  · rw [owner.2.1, wire.1]; exact h.source
  · change Envelope.Key.mk t.owner.key.typeId t.owner.key.variant = _
    rw [id, Option.some.inj key.symm]

theorem OriginalJob.coin {r : Coins.Resolved} {v roots s t i input work}
    (body : r.frame.body = .modern v roots) (present : v.transparent = some t)
    (ok : supportedRow r (some s) = true)
    (origin : OriginalJob r.frame.request.ordinal i r s t input work) :
    ∃ output, work.coin.payload = .pq output ∧
      work.coin.point = input.data.previousOutput ∧ output.format = 0 ∧ output.scheme = 1 ∧
      work.commitment = output.commitment.toWireBytes := by
  obtain ⟨record, coin, digest, siteAt, coinAt, _, workEq⟩ := origin
  simp only [supportedRow, body, present, Bool.and_eq_true, decide_eq_true_eq] at ok
  have pairAt : ((Transparent.sites t .pq).zip (r.spent.drop t.body.effects.inputs.length))[i]? =
      some (⟨t.owner, .pq, i, input, record⟩, coin) := by
    simp [List.zip, List.getElem?_zipWith, siteAt, coinAt]
  have good := List.all_eq_true.mp ok.2 _ (List.mem_of_getElem? pairAt)
  simp only [supportedCoin, Bool.and_eq_true, decide_eq_true_eq] at good
  cases payload : coin.payload with
  | legacy o => simp [payload] at good
  | pq o =>
    simp only [payload, Bool.and_eq_true, beq_iff_eq] at good
    refine ⟨o, ?_, ?_, good.2.1, good.2.2, ?_⟩
    · simpa [workEq, job] using payload
    · simpa [workEq, job] using good.1
    · simp [workEq, Job.commitment, job, payload]

theorem OriginalJob.signing {p q out j x r v roots s t i input work}
    (bound : Bound p q out j x r v roots s) (present : v.transparent = some t)
    (origin : OriginalJob j i r s t input work) :
    ∃ record coin bytes,
      let site : Transparent.Site := ⟨t.owner, .pq, i, input, record⟩
      (Transparent.sites t .pq)[i]? = some site ∧
      r.spent[t.body.effects.inputs.length + i]? = some coin ∧
      site.record.info.extract x.source.bytes = ByteArray.mk #[0] ∧
      ContextBytes v (Coins.signingCoins r) (transparentSite site) bytes ∧
      work = job j t site coin (message r s site bytes) := by
  obtain ⟨record, coin, digest, siteAt, coinAt, digestAt, workEq⟩ := origin
  let site : Transparent.Site := ⟨t.owner, .pq, i, input, record⟩
  obtain ⟨rows, ⟨_, sites, chosen, signed⟩, signatures⟩ := bound.eligible
  change sites = inventory v at chosen
  subst sites
  obtain ⟨bytes, row, info, ctx⟩ := signing_at signed (inventory_at present siteAt)
  have digestEq : digest = message r s site bytes := by
    have result : s.result.signatures[(Transparent.sites t .legacy).length + i]? =
        some (message r s site bytes) := by
      rw [signatures, List.getElem?_map, row]; rfl
    exact Option.some.inj (digestAt.symm.trans result)
  have cursor := (source_fields bound present).1
  refine ⟨record, coin, bytes, siteAt, coinAt, ?_, ctx, ?_⟩
  · change record.info.extract t.owner.envelope.cursor.bytes = _ at info
    rwa [cursor] at info
  · simpa [digestEq] using workEq

/-- Every projected script is exactly its original source interval, including
the push encodings and excluding the CompactSize prefix. -/
theorem OriginalJob.source {p q out j x r v roots s t i input work}
    (bound : Bound p q out j x r v roots s) (present : v.transparent = some t)
    (origin : OriginalJob j i r s t input work) :
    work.span.ValidFor x.source.bytes ∧ work.script = work.span.extract x.source.bytes ∧
    work.script.size = work.span.length := by
  obtain ⟨record, coin, digest, siteAt, _, _, workEq⟩ := origin
  have fields := source_fields bound present
  let site : Transparent.Site := ⟨t.owner, .pq, i, input, record⟩
  have member : site ∈ Transparent.sites t .pq := List.mem_of_getElem? siteAt
  obtain ⟨a, b, recordSpec, bytes, _⟩ :=
    Transparent.site_auth_original_bytes t fields.2.2 .pq site member
  obtain ⟨⟨middle, info, script⟩, _⟩ := recordSpec
  obtain ⟨_, after, header, payload⟩ := info
  obtain ⟨_, scriptAfter, scriptHeader, scriptPayload⟩ := script
  have infoBytes : after.bytes = a.bytes := header.consumes.bytes_eq
  have middleBytes : middle.bytes = a.bytes := payload.1.bytes_eq.trans infoBytes
  have scriptBytes : scriptAfter.bytes = a.bytes := scriptHeader.consumes.bytes_eq.trans middleBytes
  have valid : record.scriptSig.ValidFor x.source.bytes := by
    simpa [site, scriptBytes, bytes, fields.1] using bytesSpec_span_valid scriptPayload
  rw [workEq]
  exact ⟨valid, by simp [job, fields.1], by simpa [job, fields.1] using Span.extract_size valid⟩

end Zcash.Experimental.NU8.Authorization.PQ

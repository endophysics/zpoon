module

public import Zcash.Experimental.NU8.Authorization.Shielded.Exec
public import Zcash.Experimental.NU8.Authorization.ScopeProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V7 (Joined Computed inventory shieldedSite)

/-- The arithmetic premise for each executable zip is obtained from the two
independent bounded readers, not from either result counts or proof validity. -/
def Sized : Required → Prop
  | .sapling x => x.body.auth.spendProofs.length = x.body.effects.spends.length ∧
      (spendSites x).length = x.body.effects.spends.length ∧
      x.body.auth.outputProofs.length = x.body.effects.outputs.length
  | .protocol _ x => (actionSites x).length = x.body.effects.actions.length

theorem required_sized {v : Joined} {c} (source : Source c v.shielded) :
    ∀ t ∈ required v, Sized t := by
  intro t member
  simp only [required, List.mem_append, List.mem_map, Option.mem_toList] at member
  rcases member with ((⟨x, hit, rfl⟩ | ⟨x, hit, rfl⟩) | ⟨x, hit, rfl⟩)
  · have h := source.sapling
    rw [hit, SelectionSpec] at h
    have sizes := h.2.cardinality
    exact ⟨sizes.1, (source.saplingSites hit).2.1, sizes.2.2⟩
  · exact (source.protocolSites .orchard hit).2.1
  · exact (source.protocolSites .ironwood hit).2.1

theorem inventory_split (v : Joined) : inventory v = transparentSites v ++
    ((required v).flatMap Required.sites).map shieldedSite := by
  cases hs : v.shielded.sapling <;> cases ho : v.shielded.orchard <;>
    cases hi : v.shielded.ironwood <;>
    simp [hs, ho, hi, inventory, transparentSites, required, Required.sites,
      Required.localSites, Required.binding, List.append_assoc]

private theorem aligned {xs : List α} {ys : List β} (same : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
    (xs.zip ys).length = xs.length :=
  ⟨List.map_fst_zip (Nat.le_of_eq same), List.map_snd_zip (Nat.le_of_eq same.symm), by simp [same]⟩

private theorem fill_spec (t : Required) (ds : List Digest) (d : Digest) (size : Sized t)
    (len : ds.length = t.localSites.length) :
    (fill t ds d).required = t ∧ (fill t ds d).Layout ∧
    (fill t ds d).signed.map SignedSite.site = t.sites ∧
    (fill t ds d).signed.map SignedSite.message = ds ++ [d] := by
  let signed := (t.localSites.zip ds).map fun (site, msg) => SignedSite.mk site msg
  have pairs := aligned len.symm
  have sites : signed.map SignedSite.site = t.localSites := by
    unfold signed; rw [List.map_map]; exact pairs.1
  have digests : signed.map SignedSite.message = ds := by
    unfold signed; rw [List.map_map]; exact pairs.2.1
  have count : signed.length = t.localSites.length := by simp [signed, len]
  cases t with
  | sapling x =>
    obtain ⟨sp, ss, op⟩ := size
    let inputs := x.body.effects.spends.zip x.body.auth.spendProofs
    let spends := (inputs.zip signed).map fun ((s, proof), auth) => Spend.mk s proof auth
    have ip := aligned sp.symm
    have paired := aligned (xs := inputs) (ys := signed) (ip.2.2.trans (ss.symm.trans count.symm))
    have as : spends.map Spend.auth = signed := by
      unfold spends; rw [List.map_map]; exact paired.2.1
    have effects : spends.map Spend.effect = x.body.effects.spends := by
      have eq := congrArg (List.map Prod.fst) paired.1
      rw [List.map_map] at eq
      unfold spends; rw [List.map_map]; exact eq.trans ip.1
    have proofs : spends.map Spend.proof = x.body.auth.spendProofs := by
      have eq := congrArg (List.map Prod.snd) paired.1
      rw [List.map_map] at eq
      unfold spends; rw [List.map_map]; exact eq.trans ip.2.1
    have outputs := aligned op.symm
    refine ⟨rfl, ⟨effects,proofs,?_,?_,?_,rfl⟩, ?_, ?_⟩
    · exact (List.map_map (f := Spend.auth) (g := SignedSite.site) (l := spends)).symm.trans
        (by rw [as]; exact sites)
    · rw [List.map_map]; exact outputs.1
    · rw [List.map_map]; exact outputs.2.1
    · change (spends.map Spend.auth ++ [_]).map _ = _
      rw [as, List.map_append, sites]; rfl
    · change (spends.map Spend.auth ++ [_]).map _ = _
      rw [as, List.map_append, digests]; rfl
  | protocol pool x =>
    let acts := (x.body.effects.actions.zip signed).map fun (a, auth) => Action.mk a auth
    change (actionSites x).length = x.body.effects.actions.length at size
    have paired := aligned (xs := x.body.effects.actions) (ys := signed) (size.symm.trans count.symm)
    have as : acts.map Action.auth = signed := by
      unfold acts; rw [List.map_map]; exact paired.2.1
    refine ⟨rfl, ⟨?_,?_,rfl⟩, ?_, ?_⟩
    · rw [List.map_map]; exact paired.1
    · exact (List.map_map (f := Action.auth) (g := SignedSite.site) (l := acts)).symm.trans
        (by rw [as]; exact sites)
    · change (acts.map Action.auth ++ [_]).map _ = _
      rw [as, List.map_append, sites]; rfl
    · change (acts.map Action.auth ++ [_]).map _ = _
      rw [as, List.map_append, digests]; rfl

/-- Exact construction on a source-certified domain. A binding is consumed
separately after every local list, including a zero-length Spend list. -/
theorem allocate_complete (ts : List Required) (ds : List Digest)
    (sized : ∀ t ∈ ts, Sized t) (len : ds.length = (ts.flatMap Required.sites).length) :
    ∃ bs, allocate ts ds = some bs ∧ Inventory ts ds bs := by
  induction ts generalizing ds with
  | nil =>
    simp at len; subst ds
    exact ⟨[],rfl,rfl,by simp,rfl,rfl⟩
  | cons t ts ih =>
    simp only [List.flatMap_cons, Required.sites, List.length_append, List.length_cons,
      List.length_nil] at len
    have enough : t.localSites.length < ds.length := by omega
    cases rest : ds.drop t.localSites.length with
    | nil => have := congrArg List.length rest; simp at this; omega
    | cons d more =>
      have howMany := congrArg List.length rest
      simp only [List.length_drop, List.length_cons] at howMany
      obtain ⟨bs,ok,h⟩ := ih more (fun _ m => sized _ (.tail _ m)) (by omega)
      obtain ⟨owner,layout,sites,msgs⟩ := fill_spec t (ds.take t.localSites.length) d
        (sized t (.head _)) (by simp [Nat.min_eq_left (Nat.le_of_lt enough)])
      refine ⟨fill t (ds.take t.localSites.length) d :: bs, by simp [allocate,rest,ok],
        by simp [owner,h.owners], ?_, ?_, ?_⟩
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact layout
        · exact h.layout b m
      · rw [List.flatMap_cons, List.map_append, sites, h.sites, List.flatMap_cons]
      · rw [List.flatMap_cons, List.map_append, msgs, h.messagesAt, List.append_assoc,
          List.singleton_append, ← rest, List.take_append_drop]

end Zcash.Experimental.NU8.Authorization.Shielded

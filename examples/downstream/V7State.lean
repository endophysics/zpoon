module

public import Zcash.Experimental.NU8

public section
namespace Downstream.V7State
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.ShieldedState

/-- Read a proposed pool directly from the byte consumer. Neither an imported
candidate map nor successful shielded authorization is a premise. -/
theorem candidate {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c) (k : Pool) (key value : Zcash.Types.Hash32) :
    (c.pools.get k).valueBalance = (k.parent s).valueBalance -
      (c.prepared.rows.map (fun e => e.balance k)).sum ∧
    ((c.pools.get k).nullifiers[key]? = some value ↔
      (key ∈ Inventory.keys k c.prepared.rows ∧ value = key) ∨
      (key ∉ Inventory.keys k c.prepared.rows ∧ (k.parent s).nullifiers[key]? = some value)) := by
  obtain ⟨_,_,_,_,_,exact⟩ := construct_sound ok
  exact ⟨exact.balances k,exact.nullifiers k key value⟩

/-- The extra authorization strength requires the actual covered, checked
plan at the same occurrence. It is not inferred from a proposed root. -/
theorem verified {sha s q} {c : Candidate} {verify : Verify Id} {coverage j tx r v digests}
    (prepared : prepare sha s q = .ok c.prepared)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage))
    (hit : c.prepared.block.view.transactions[j]? = some tx)
    (row : c.prepared.proposal.rows[j]? = some r) (body : r.frame.body = .modern v digests) :
    ∃ (br : Block.Row), ∃ signed bundles, br.source = tx.source ∧
      Authorization.Shielded.Planned s.profile c.prepared.request coverage.plan j
        (Block.Resolver.occurrence br) r v digests signed bundles ∧
      Authorization.Shielded.Covered coverage.plan coverage.answers := by
  obtain ⟨covered,br,signed,bs,_,_,source,planned⟩ := verified_at prepared ok hit row body
  exact ⟨br,signed,bs,source,planned,covered⟩

/-- The actual candidate retains source order and pool-local admission. -/
theorem contextual_sources {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c) :
    c.prepared.inputs.sapling.leaves.map Zcash.Pools.Sapling.Statement.encodeBase =
      (commitments .sapling c.prepared.rows).map (fun site => site.field.value) ∧
    c.prepared.inputs.orchard.leaves.map Zcash.Pools.Orchard.Statement.encodeBase =
      (commitments .orchard c.prepared.rows).map (fun site => site.field.value) ∧
    c.prepared.inputs.ironwood.leaves.map Zcash.Pools.Orchard.Statement.encodeBase =
      (commitments .ironwood c.prepared.rows).map (fun site => site.field.value) ∧
    Inventory.Valid s c.prepared.rows c.prepared.fresh := by
  obtain ⟨_,_,ctx,_,_,_⟩ := construct_sound ok
  exact ⟨ctx.sapling, ctx.orchardLeaves, ctx.ironwood, ctx.inventory⟩

/-- A source position belongs to this pool's ordered stream, including duplicates. -/
theorem contextual_position {sha pedersen sinsemilla s q c}
    (_ok : construct sha pedersen sinsemilla s q = .ok c)
    (pool : Pool) (index : Nat) (site : Site)
    (found : (commitments pool c.prepared.rows)[index]? = some site) :
    (Trees.positioned s pool c.prepared.rows)[index]? =
      some (site, (pool.parent s).current.leafCount + index) := by
  exact Trees.positioned_of_at s pool c.prepared.rows index site found

/-- A key outside this pool's source stream retains its parent lookup. -/
theorem contextual_unchanged_key {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c)
    (pool : Pool) (key value : Zcash.Types.Hash32)
    (outside : key ∉ Inventory.keys pool c.prepared.rows) :
    (c.pools.get pool).nullifiers[key]? = some value ↔
      (pool.parent s).nullifiers[key]? = some value := by
  simpa [outside] using (candidate ok pool key value).2

/-- At each selected source key, the owning pool's preceding keys have
already been inserted, and that key is still absent. -/
theorem contextual_fresh_prefix {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c)
    (pool : Pool) (leading trailing : List Zcash.Types.Hash32) (key : Zcash.Types.Hash32)
    (cut : Inventory.keys pool c.prepared.rows = leading ++ key :: trailing) :
    ∃ middle, Zcash.Validation.Historical.SourceFreshEntries (pool.parent s).nullifiers leading middle ∧
      middle[key]? = none ∧
      Zcash.Validation.Historical.SourceFreshEntries (middle.insert key key) trailing
        (c.prepared.fresh.get pool) := by
  have valid := (construct_sound ok).2.2.1.inventory
  cases pool with
  | sapling =>
    exact Inventory.fresh_prefix (cut ▸ valid.2.2.2.1)
  | orchard =>
    exact Inventory.fresh_prefix (cut ▸ valid.2.2.2.2.1)
  | ironwood =>
    exact Inventory.fresh_prefix (cut ▸ valid.2.2.2.2.2)

/-- Registering the candidate root does not alter a different anchor key. -/
theorem contextual_unchanged_anchor {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c)
    (pool : Pool) (key : Zcash.Types.Hash32)
    (outside : (c.pools.get pool).current.root ≠ key) :
    (c.pools.get pool).anchors[key]? = (pool.parent s).anchors[key]? := by
  obtain ⟨_,_,_,trees,_,exact⟩ := construct_sound ok
  have atTree := exact.treesAt pool
  have lookup := exact.anchors pool key
  rw [← atTree] at lookup
  simpa [outside] using lookup

/-- Parent histories are explicit; the represented trees are those in the
candidate, not independently supplied output trees. -/
theorem contextual_trees {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c)
    (oldS : List Zcash.Pools.Sapling.NoteTree.Node)
    (oldO oldI : List Zcash.Pools.Orchard.NoteTree.Node)
    (repS : Zcash.Validation.Historical.SaplingTreeValidation.TreeRepresents pedersen oldS c.prepared.inputs.sapling.parent)
    (repO : Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents sinsemilla oldO c.prepared.inputs.orchard.parent)
    (repI : Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents sinsemilla oldI c.prepared.inputs.ironwood.parent) :
    Zcash.Validation.Historical.SaplingTreeValidation.TreeRepresents pedersen
      (oldS ++ c.prepared.inputs.sapling.leaves) c.pools.sapling.current ∧
    Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents sinsemilla
      (oldO ++ c.prepared.inputs.orchard.leaves) c.pools.orchard.current ∧
    Zcash.Validation.Historical.NoteTreeValidation.TreeRepresents sinsemilla
      (oldI ++ c.prepared.inputs.ironwood.leaves) c.pools.ironwood.current ∧
    c.pools.sapling.current.leafCount = s.sapling.current.leafCount + (commitments .sapling c.prepared.rows).length ∧
    c.pools.orchard.current.leafCount = s.orchard.current.leafCount + (commitments .orchard c.prepared.rows).length ∧
    c.pools.ironwood.current.leafCount = s.ironwood.current.leafCount + (commitments .ironwood c.prepared.rows).length := by
  obtain ⟨_,_,ctx,trees,built,slices⟩ := construct_sound ok
  have reps := Trees.construct_represents pedersen sinsemilla ctx.trees oldS oldO oldI repS repO repI built
  have counts := Trees.construct_counts pedersen sinsemilla ctx.trees oldS oldO oldI repS repO repI built
  have sa := slices.treesAt .sapling
  have orc := slices.treesAt .orchard
  have iron := slices.treesAt .ironwood
  simpa [Triple.get] using
    (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
      ⟨sa ▸ reps.1, orc ▸ reps.2.1, iron ▸ reps.2.2,
       sa ▸ counts.1, orc ▸ counts.2.1, iron ▸ counts.2.2⟩)

open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Pools.Sapling.Statement.Coordinates (group)

/-- The checked Sapling statement and accounting belong to the same original
occurrence and the candidate returned by construction. -/
theorem authorized_sapling {sha pedersen sinsemilla s q c} {verify : Verify Id}
    {coverage j tx r v digests}
    (built : construct sha pedersen sinsemilla s q = .ok c)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage))
    (hit : c.prepared.block.view.transactions[j]? = some tx)
    (row : c.prepared.proposal.rows[j]? = some r)
    (body : r.frame.body = .modern v digests) :
    ∃ br signed bundles, c.prepared.block.rows[j]? = some br ∧ br.ordinal = j ∧
      br.source = tx.source ∧
      Planned s.profile c.prepared.request coverage.plan j (Block.Resolver.occurrence br)
        r v digests signed bundles ∧
      (∀ b, Bundle.sapling b ∈ bundles →
        (Bundle.sapling b).owner.balance = Fees.delta v.envelope (Bundle.sapling b).typeId ∧
        ∃ a ∈ coverage.answers, a.job = job c.prepared.request.parent.economics.cut signed (.sapling b) ∧
          ∃ rep, SaplingSource group b rep ∧
            a.receipts.map Receipt.call = saplingCalls group b rep ∧
            (saplingBindingKey group b rep).representation = a.derived ∧
            (∀ alg, SaplingAdapter group b rep alg a.receipts → SaplingVerified group b rep alg)) := by
  obtain ⟨covered,br,signed,bundles,atBlock,ord,source,planned⟩ :=
    verified_at (construct_sound built).1 ok hit row body
  refine ⟨br,signed,bundles,atBlock,ord,source,planned,?_⟩
  intro b mem
  exact ⟨planned.balance mem, planned.sapling covered mem⟩

/-- Orchard and Ironwood use the same checked Action consumer; the pool is
the one carried by the associated bundle. -/
theorem authorized_actions {sha pedersen sinsemilla s q c} {verify : Verify Id}
    {coverage j tx r v digests}
    (built : construct sha pedersen sinsemilla s q = .ok c)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage))
    (hit : c.prepared.block.view.transactions[j]? = some tx)
    (row : c.prepared.proposal.rows[j]? = some r)
    (body : r.frame.body = .modern v digests) :
    ∃ br signed bundles, c.prepared.block.rows[j]? = some br ∧ br.ordinal = j ∧
      br.source = tx.source ∧
      Planned s.profile c.prepared.request coverage.plan j (Block.Resolver.occurrence br)
        r v digests signed bundles ∧
      (∀ b, Bundle.protocol b ∈ bundles →
        (Bundle.protocol b).owner.balance = Fees.delta v.envelope (Bundle.protocol b).typeId ∧
        ∃ a ∈ coverage.answers, a.job = job c.prepared.request.parent.economics.cut signed (.protocol b) ∧
          ∃ flags rows, b.source.body.effects.flags = some flags ∧
            actionRowsValid b flags b.actions rows = true ∧
            let adapter := actionAdapterFromRows rows a.derived
            a.receipts.map Receipt.call = b.calls adapter ∧
            (∀ raw, ActionReceiptMeaning raw b.pool a.receipts → ActionRawVerified raw adapter b) ∧
            (∀ g inputs anchor raw sem, ActionRepresentation g adapter b inputs anchor flags →
              ActionReceiptMeaning raw b.pool a.receipts → ActionVerifierMeaning raw sem adapter b inputs →
              ActionVerified g adapter sem b inputs anchor flags)) := by
  obtain ⟨covered,br,signed,bundles,atBlock,ord,source,planned⟩ :=
    verified_at (construct_sound built).1 ok hit row body
  refine ⟨br,signed,bundles,atBlock,ord,source,planned,?_⟩
  intro b mem
  exact ⟨planned.balance mem, planned.actions covered mem⟩

end Downstream.V7State

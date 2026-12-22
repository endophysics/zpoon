"""Read-only instrumentation applied to the private pinned Zebra copy only."""

_ANCHOR = '''    /// Test-only access to the inner database.
'''

_OBSERVER = '''    /// Read the installed best-chain history tree, not a reconstruction.
    /// Call only after synchronizing the state writer and reader at a stable tip.
    pub fn conformance_history_tree(&self) -> std::sync::Arc<zebra_chain::history_tree::HistoryTree> {
        if let Some(chain) = self.latest_best_chain() {
            if let Some((height, _)) = self.best_tip() {
                if let Some(tree) = chain.history_tree(height.into()) {
                    return tree;
                }
            }
        }
        self.db.history_tree()
    }

    /// Installed partial work excludes the finalized prefix.
    pub fn conformance_work(&self) -> (Option<u32>, Option<u32>, u128) {
        let finalized = self.db.finalized_tip_height().map(|h| h.0);
        match self.latest_best_chain() {
            Some(chain) => (finalized, chain.blocks.keys().next().map(|h| h.0),
                chain.partial_cumulative_work.as_u128()),
            None => (finalized, None, 0),
        }
    }

    /// Read the actual legacy tree in the same post-commit read window.
    pub fn conformance_sprout_tree(&self) -> std::sync::Arc<zebra_chain::sprout::tree::NoteCommitmentTree> {
        if let (Some(chain), Some((height, _))) = (self.latest_best_chain(), self.best_tip()) {
            if let Some(tree) = chain.sprout_tree(height.into()) {
                return tree;
            }
        }
        self.db.sprout_tree_for_tip()
    }

    /// Membership of each transaction nullifier in the installed best chain.
    /// Inputs retain their transaction order; pools are disjoint. The caller must
    /// synchronize the writer and reader and verify the tip around the scan.
    pub fn conformance_nullifiers(&self, tx: &zebra_chain::transaction::Transaction) -> [Vec<bool>; 4] {
        let chain = self.latest_best_chain();
        [
            tx.sprout_nullifiers().map(|n| chain.as_ref().is_some_and(|c| c.sprout_nullifiers.contains_key(&n)) || self.db.contains_sprout_nullifier(&n)).collect(),
            tx.sapling_nullifiers().map(|n| chain.as_ref().is_some_and(|c| c.sapling_nullifiers.contains_key(&n)) || self.db.contains_sapling_nullifier(&n)).collect(),
            tx.orchard_nullifiers().map(|n| chain.as_ref().is_some_and(|c| c.orchard_nullifiers.contains_key(&n)) || self.db.contains_orchard_nullifier(&n)).collect(),
            tx.ironwood_nullifiers().map(|n| chain.as_ref().is_some_and(|c| c.ironwood_nullifiers.contains_key(&n)) || self.db.contains_ironwood_nullifier(&n)).collect(),
        ]
    }

    /// Membership probes against the installed best-chain anchor sets.
    pub fn conformance_anchors(
        &self,
        sprout: zebra_chain::sprout::tree::Root,
        sapling: zebra_chain::sapling::tree::Root,
        orchard: zebra_chain::orchard::tree::Root,
        ironwood: zebra_chain::orchard::tree::Root,
    ) -> [bool; 4] {
        let chain = self.latest_best_chain();
        [
            chain.as_ref().is_some_and(|c| c.sprout_anchors.contains(&sprout)) || self.db.contains_sprout_anchor(&sprout),
            chain.as_ref().is_some_and(|c| c.sapling_anchors.contains(&sapling)) || self.db.contains_sapling_anchor(&sapling),
            chain.as_ref().is_some_and(|c| c.orchard_anchors.contains(&orchard)) || self.db.contains_orchard_anchor(&orchard),
            chain.as_ref().is_some_and(|c| c.ironwood_anchors.contains(&ironwood)) || self.db.contains_ironwood_anchor(&ironwood),
        ]
    }

'''

PATCHES = {
    'zebra-state/src/service.rs': [(_ANCHOR, _OBSERVER + _ANCHOR)],
    'zebra-state/src/service/non_finalized_state/chain.rs': [
        ('pub(super) partial_cumulative_work: PartialCumulativeWork,',
         'pub(crate) partial_cumulative_work: PartialCumulativeWork,')],
}
PINS = {
    'zebra-state/src/service.rs': 'a7d20bf2d064edbb669bf56e1fcaac8195754ae15ca2a771e69c33e6971f30d7',
    'zebra-state/src/service/non_finalized_state/chain.rs': '23a6035341262150c1d0eb9559e314d0fa1eafddb8a88ceb9ff269bf73b96398',
}

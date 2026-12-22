//! Classification of errors actually returned by the selected Zebra router.
//!
//! `unclassified` is deliberately not a semantic result: consumers must fail
//! qualification rather than treating it as either invalidity or a backend fault.
use zebra_chain::block::BlockTimeError;
use zebra_consensus::{
    error::{BlockError, TransactionError}, BoxError, RouterError, VerifyBlockError,
    VerifyCheckpointError,
};
use zebra_state::{CommitBlockError, CommitCheckpointVerifiedError, ValidateContextError};

type Classification = (&'static str, &'static str);

pub(super) fn classify(error: &BoxError) -> Classification {
    match error.downcast_ref::<RouterError>() {
        Some(RouterError::Block { source }) => block(source),
        Some(RouterError::Checkpoint { source }) => checkpoint(source),
        None => ("unclassified", "router"),
    }
}

fn checkpoint(error: &VerifyCheckpointError) -> Classification {
    use VerifyCheckpointError::*;
    match error {
        VerifyBlock(error) => block(error),
        CommitCheckpointVerified(error) => error
            .downcast_ref::<CommitCheckpointVerifiedError>()
            .map(|error| commit(error.inner()))
            .unwrap_or(("unclassified", "checkpoint_commit")),
        CoinbaseHeight { .. } | BadMerkleRoot { .. } | DuplicateTransaction
        | SubsidyError(_) | AmountError(_) => ("rejected", "checkpoint"),
        AlreadyVerified { .. } | NewerRequest { .. } => ("duplicate", "checkpoint"),
        Finished | TooHigh { .. } | UnexpectedSideChain { .. } => ("local", "checkpoint"),
        Dropped | ShuttingDown | Tip(_) => ("operational", "checkpoint"),
        QueuedLimit => ("unavailable", "checkpoint"),
        CheckpointList(_) => ("unclassified", "checkpoint"),
    }
}

fn block(error: &VerifyBlockError) -> Classification {
    use VerifyBlockError::*;
    match error {
        Time(BlockTimeError::InvalidBlockTime(..)) => ("deferred", "clock"),
        Equihash { .. } => ("rejected", "equihash"),
        Block { source } => semantic_block(source),
        Transaction(error) => transaction(error),
        Subsidy(_) => ("rejected", "subsidy"),
        Commit(error) => commit(error),
        Depth { .. } | StateService { .. } => ("operational", "state"),
        ValidateProposal(_) => ("unclassified", "proposal"),
        _ => ("unclassified", "block"),
    }
}

fn semantic_block(error: &BlockError) -> Classification {
    use BlockError::*;
    match error {
        Transaction(error) => transaction(error),
        AlreadyInChain(..) => ("duplicate", "state"),
        Other(_) => ("unclassified", "block"),
        NoTransactions | BadMerkleRoot { .. } | DuplicateTransaction | MissingHeight(_)
        | MaxHeight(..) | InvalidDifficulty(..) | TargetDifficultyLimit(..)
        | DifficultyFilter(..) | WrongTransactionConsensusBranchId
        | TooManyShieldedActions { .. } | TooManyTransparentSignatureOperations { .. }
        | SummingMinerFees { .. } => ("rejected", "block"),
    }
}

fn transaction(error: &TransactionError) -> Classification {
    use TransactionError::*;
    match error {
        ValidateContextError(error) => context(error),
        Script(error) => script(error),
        // These include errors erased to strings or errors also used for state/mempool
        // failures, so their original cause cannot be established here.
        InternalDowncastError(_) | Other(_) | CoinbaseConstruction(_) | Io(_)
        | TryFromSlice(_) | TransparentInputNotFound | ValidateMempoolLockTimeError(_) => {
            ("unclassified", "transaction")
        }
        Zip317(_) | TooManyShieldedActions { .. } | NonStandardScriptSigSize { .. }
        | NonStandardScriptSigNotPushOnly { .. } | NonStandardInputs
        | NonStandardSigops { .. } | NonStandardTransactionSize { .. } | CoinbaseInMempool => {
            ("local", "mempool")
        }
        FrozenShieldedPool { .. } => ("local", "pool_freeze"),
        CoinbasePosition | CoinbaseAfterFirst | CoinbaseHasJoinSplit | CoinbaseHasSpend
        | CoinbaseHasOutputPreHeartwood | CoinbaseHasEnableSpendsOrchard
        | CoinbaseHasEnableSpendsIronwood | CoinbaseHasOrchardActions | CoinbaseHasSaplingOutputs
        | OrchardHasEnableCrossAddress | CoinbaseOutputsNotDecryptable | NonCoinbaseHasCoinbaseInput
        | NotCoinbase | LockedUntilAfterBlockHeight(_) | LockedUntilAfterBlockTime(_)
        | CoinbaseExpiryBlockHeight { .. } | MaximumExpiryHeight { .. } | ExpiredTransaction { .. }
        | Subsidy(_) | WrongVersion | UnsupportedByNetworkUpgrade(..) | NoInputs | NoOutputs
        | BadBalance | SmallOrder | Groth16(_) | MalformedGroth16(_) | Ed25519(_) | RedJubjub(_)
        | RedPallas(_) | SaplingVerificationFailed | Halo2VerificationFailed | BothVPubsNonZero
        | DisabledAddToSproutPool | NegativeOrchardValueBalance | NegativeSaplingValueBalance
        | IncorrectFee | DuplicateTransparentSpend(_) | DuplicateSproutNullifier(_)
        | DuplicateSaplingNullifier(_) | DuplicateOrchardNullifier(_) | DuplicateIronwoodNullifier(_)
        | NotEnoughOrchardFlags | NotEnoughIronwoodFlags | ImmatureTransparentCoinbaseSpend { .. }
        | UnshieldedTransparentCoinbaseSpend { .. } | LegacyInputSpendsPqCoin { .. }
        | PqInputSpendsLegacyCoin { .. } | WrongConsensusBranchId | MissingConsensusBranchId
        | Amount(_) | Balance(_) | OrchardProofSize | IronwoodProofSize | V7ConsensusRule(_)
        | SpentValueDeltaMismatch | V7NsmAddsValue => ("rejected", "transaction"),
    }
}

fn script(error: &zebra_script::Error) -> Classification {
    use zebra_script::Error::*;
    match error {
        ScriptInvalid | Interpreter { .. } | SighashTypeNotAll | Pq(_)
        | PqCommitmentMismatch | PqLockUndefined => ("rejected", "transaction"),
        TxIndex | TxCoinbase | PqCoinsMissing => ("operational", "transaction"),
        TxInvalid(_) => ("unclassified", "transaction"),
        _ => ("unclassified", "transaction"),
    }
}

fn commit(error: &CommitBlockError) -> Classification {
    match error {
        CommitBlockError::ValidateContextError(error) => context(error),
        CommitBlockError::Duplicate { .. } => ("duplicate", "state"),
        CommitBlockError::WriteTaskExited { .. } => ("operational", "state"),
        CommitBlockError::OrphanQueueFull => ("unavailable", "parent"),
    }
}

fn context(error: &ValidateContextError) -> Classification {
    use ValidateContextError::*;
    match error {
        BlockPreviouslyInvalidated { .. } => ("local", "invalidation"),
        NotReadyToBeCommitted { .. } | OrphanedBlock { .. } | AncestorRejected { .. } => {
            ("unavailable", "parent")
        }
        HistoryTreeError(_) => ("unclassified", "history_tree"),
        NonSequentialBlock { .. } | NonSequentialFinalizedChild { .. }
        | TimeTooEarly { .. } | TimeTooLate { .. } | InvalidDifficultyThreshold { .. }
        | DuplicateTransparentSpend { .. } | MissingTransparentOutput { .. }
        | EarlyTransparentSpend { .. } | TransparentSpendKindMismatch { .. }
        | UnshieldedTransparentCoinbaseSpend { .. } | ImmatureTransparentCoinbaseSpend { .. }
        | DuplicateSproutNullifier { .. } | DuplicateSaplingNullifier { .. }
        | DuplicateOrchardNullifier { .. } | DuplicateIronwoodNullifier { .. }
        | NegativeRemainingTransactionValue { .. } | CalculateRemainingTransactionValue { .. }
        | CalculateTransactionValueBalances { .. } | CalculateBlockChainValueChange { .. }
        | AddValuePool { .. } | InvalidSubsidy { .. } | NoteCommitmentTreeError(_)
        | InvalidBlockCommitment(_) | UnknownSproutAnchor { .. } | UnknownSaplingAnchor { .. }
        | UnknownOrchardAnchor { .. } | UnknownIronwoodAnchor { .. } => ("rejected", "context"),
        _ => ("unclassified", "context"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zebra_chain::{block, ironwood, orchard, sapling, sprout};
    use zebra_state::DuplicateNullifierError;

    fn routed(error: VerifyBlockError) -> BoxError {
        Box::new(RouterError::Block { source: Box::new(error) })
    }

    #[test]
    fn typed_transaction_and_block_cases() {
        let cases = [
            (TransactionError::CoinbasePosition, ("rejected", "transaction")),
            (TransactionError::Halo2VerificationFailed, ("rejected", "transaction")),
            (TransactionError::PqInputSpendsLegacyCoin { pq_input_index: 0 }, ("rejected", "transaction")),
            (TransactionError::Script(zebra_script::Error::ScriptInvalid), ("rejected", "transaction")),
            (TransactionError::Script(zebra_script::Error::PqCoinsMissing), ("operational", "transaction")),
            (TransactionError::InternalDowncastError("lost type".into()), ("unclassified", "transaction")),
            (TransactionError::TransparentInputNotFound, ("unclassified", "transaction")),
            (TransactionError::NonStandardInputs, ("local", "mempool")),
        ];
        for (error, expected) in cases {
            assert_eq!(classify(&routed(VerifyBlockError::Transaction(error))), expected);
        }
        assert_eq!(classify(&routed(VerifyBlockError::Block { source: BlockError::NoTransactions })), ("rejected", "block"));
        assert_eq!(classify(&routed(VerifyBlockError::Block { source: BlockError::Other("unknown".into()) })), ("unclassified", "block"));
    }

    #[test]
    fn context_commit_and_ancestor_wrappers() {
        // Non-exhaustive contextual structs cannot be constructed outside zebra-state;
        // its production constructor creates the actual typed duplicate variant.
        let duplicate = sprout::Nullifier::from([1; 32]).duplicate_nullifier_error(false);
        let tree = ValidateContextError::from(sprout::tree::NoteCommitmentTreeError::FullTree);
        let orchard = orchard::Nullifier::try_from([0; 32]).unwrap();
        let cases = [
            (duplicate.clone(), ("rejected", "context")),
            (sapling::Nullifier::from([1; 32]).duplicate_nullifier_error(true), ("rejected", "context")),
            (orchard.duplicate_nullifier_error(false), ("rejected", "context")),
            (ironwood::Nullifier::from(orchard).duplicate_nullifier_error(true), ("rejected", "context")),
            (tree, ("rejected", "context")),
            (duplicate.for_descendant(block::Hash([2; 32])), ("unavailable", "parent")),
        ];
        for (error, expected) in cases {
            let commit = CommitBlockError::ValidateContextError(Box::new(error));
            assert_eq!(classify(&routed(VerifyBlockError::Commit(commit.clone()))), expected);
            let wrapped = CommitCheckpointVerifiedError::from(commit);
            let checkpoint = VerifyCheckpointError::CommitCheckpointVerified(Box::new(wrapped));
            let error: BoxError = Box::new(RouterError::Checkpoint { source: Box::new(checkpoint) });
            assert_eq!(classify(&error), expected);
        }
        assert_eq!(classify(&routed(VerifyBlockError::Commit(CommitBlockError::OrphanQueueFull))), ("unavailable", "parent"));
    }

    #[test]
    fn checkpoint_and_unknown_wrappers() {
        let cases = [
            (VerifyCheckpointError::DuplicateTransaction, ("rejected", "checkpoint")),
            (VerifyCheckpointError::Finished, ("local", "checkpoint")),
            (VerifyCheckpointError::Dropped, ("operational", "checkpoint")),
            (VerifyCheckpointError::Tip(Box::new(std::io::Error::other("backend"))), ("operational", "checkpoint")),
            (VerifyCheckpointError::QueuedLimit, ("unavailable", "checkpoint")),
        ];
        for (source, expected) in cases {
            let error: BoxError = Box::new(RouterError::Checkpoint { source: Box::new(source) });
            assert_eq!(classify(&error), expected);
        }
        let error: BoxError = Box::new(std::io::Error::other("unknown wrapper"));
        assert_eq!(classify(&error), ("unclassified", "router"));
    }

    #[test]
    fn future_time_is_retryable() {
        let now = chrono::DateTime::from_timestamp(1_795_818_966, 0).unwrap();
        let future = now + chrono::Duration::hours(3);
        let error = BlockTimeError::InvalidBlockTime(
            future, block::Height(600), block::Hash([0; 32]),
            now + chrono::Duration::hours(2),
        );
        assert_eq!(classify(&routed(VerifyBlockError::Time(error))), ("deferred", "clock"));
    }
}

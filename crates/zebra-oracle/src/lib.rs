//! Adapter for Zebra's unchanged `coinbase_is_first` check.
//!
//! The production dependency surface is intentionally narrow: `zebra-consensus`
//! is enabled only with its `fuzzing` visibility feature and `zebra-chain` only
//! with its test-construction feature. Both dependencies keep default features
//! disabled.

use std::{
    collections::HashSet,
    path::Path,
    sync::{Arc, LazyLock},
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use validation_core::{BlockView, Case, Prevout, RuleResult, TransactionView};
use zebra_chain::{
    block::{Block, Header, Height},
    serialization::ZcashDeserialize,
    transaction::{LockTime, Transaction},
    transparent::{Input, OutPoint, Script},
};
use zebra_consensus::error::{BlockError, TransactionError};

const NULL_HASH: [u8; 32] = [0; 32];
const NULL_INDEX: u32 = u32::MAX;
const UPSTREAM_COMMIT: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";
const UPSTREAM_LICENSE: &str = "MIT OR Apache-2.0";
const UPSTREAM_REPOSITORY: &str = "https://github.com/ZcashFoundation/zebra";

/// Evaluate a projected block by constructing Zebra objects and calling the
/// unchanged upstream `coinbase_is_first` helper.
pub fn evaluate(block: &BlockView) -> Result<RuleResult> {
    let zebra_block = construct_block(block)?;
    check_block(&zebra_block)
}

/// Construct the minimal Zebra object graph required by `coinbase_is_first`.
///
/// The helper does not inspect the header, so a parsed fixture header is reused.
/// Every transparent previous outpoint is built from its raw fields, then checked
/// against the constructed object's underlying input fields without copying it.
pub fn construct_block(view: &BlockView) -> Result<Block> {
    let transactions = view
        .transactions
        .iter()
        .map(construct_transaction)
        .collect::<Vec<_>>();
    let block = Block {
        header: construction_header()?,
        transactions,
    };

    verify_raw_projection(&block, view)?;

    Ok(block)
}

/// Project every transparent previous outpoint from a Zebra block using raw
/// transparent-bundle fields rather than Zebra's input enum variants.
pub fn project_block(block: &Block) -> BlockView {
    BlockView {
        transactions: block
            .transactions
            .iter()
            .map(|transaction| project_transaction(transaction))
            .collect(),
    }
}

/// Independently compare a projection with Zebra's raw transparent inputs.
///
/// This deliberately avoids `Transaction::inputs()` and `transparent::Input`,
/// whose coinbase representation does not carry an explicit outpoint.
pub fn verify_raw_projection(block: &Block, projection: &BlockView) -> Result<()> {
    if block.transactions.len() != projection.transactions.len() {
        bail!(
            "projection changed transaction boundaries: Zebra has {}, projection has {}",
            block.transactions.len(),
            projection.transactions.len()
        )
    }

    for (transaction_index, (transaction, projected_transaction)) in block
        .transactions
        .iter()
        .zip(&projection.transactions)
        .enumerate()
    {
        let raw_inputs = transaction
            .transparent_bundle()
            .map(|bundle| bundle.vin.as_slice())
            .unwrap_or(&[]);
        if raw_inputs.len() != projected_transaction.transparent_inputs.len() {
            bail!(
                "projection changed input count in transaction {transaction_index}: Zebra has {}, projection has {}",
                raw_inputs.len(),
                projected_transaction.transparent_inputs.len()
            )
        }

        for (input_index, (raw_input, projected_prevout)) in raw_inputs
            .iter()
            .zip(&projected_transaction.transparent_inputs)
            .enumerate()
        {
            let raw_prevout = raw_input.prevout();
            let raw_hash: [u8; 32] = *raw_prevout.hash();
            let raw_index = raw_prevout.n();
            if raw_hash != projected_prevout.hash_bytes
                || raw_index != projected_prevout.output_index
            {
                bail!(
                    "projection changed transparent prevout at transaction {transaction_index}, input {input_index}"
                )
            }
        }
    }

    Ok(())
}

/// Load every pinned upstream block and its declared post-parse mutations.
///
/// Each returned case carries the literal normalized result of Zebra's helper,
/// after that result has been checked against the reviewed manifest expectation.
pub fn upstream_cases(root: &Path) -> Result<Vec<Case>> {
    Ok(load_upstream_cases(root)?.cases)
}

/// Materialized upstream data for the executable export command.
#[derive(Debug, Serialize)]
pub struct UpstreamExport {
    /// Cases whose expected values came from the checked upstream helper calls.
    pub cases: Vec<Case>,
    /// Number of original parsed fixture blocks.
    pub entries: usize,
    /// Number of explicit post-parse mutations executed.
    pub mutations: usize,
    /// `true` only after all raw-field projection checks completed.
    pub projection_verified: bool,
}

/// Load upstream cases together with the accounting required by the export
/// protocol. This function has the same semantic checks as [`upstream_cases`].
pub fn export_upstream_cases(root: &Path) -> Result<UpstreamExport> {
    load_upstream_cases(root)
}

fn construct_transaction(view: &TransactionView) -> Arc<Transaction> {
    let inputs = view
        .transparent_inputs
        .iter()
        .map(construct_input)
        .collect();
    Arc::new(Transaction::test_v1(
        inputs,
        Vec::new(),
        LockTime::unlocked(),
    ))
}

fn construct_input(prevout: &Prevout) -> Input {
    if prevout.hash_bytes == NULL_HASH && prevout.output_index == NULL_INDEX {
        Input::Coinbase {
            height: Height(1),
            data: Vec::new(),
            sequence: u32::MAX,
        }
    } else {
        Input::PrevOut {
            outpoint: OutPoint {
                hash: prevout.hash_bytes.into(),
                index: prevout.output_index,
            },
            unlock_script: Script::new(&[]),
            sequence: u32::MAX,
        }
    }
}

fn project_transaction(transaction: &Transaction) -> TransactionView {
    let transparent_inputs = transaction
        .transparent_bundle()
        .map(|bundle| {
            bundle
                .vin
                .iter()
                .map(|input| {
                    let prevout = input.prevout();
                    Prevout {
                        hash_bytes: *prevout.hash(),
                        output_index: prevout.n(),
                    }
                })
                .collect()
        })
        .unwrap_or_default();

    TransactionView { transparent_inputs }
}

fn check_block(block: &Block) -> Result<RuleResult> {
    match zebra_consensus::block::check::coinbase_is_first(block) {
        Ok(_) => Ok(RuleResult::Pass),
        Err(BlockError::NoTransactions) => Ok(RuleResult::NoTransactions),
        Err(BlockError::Transaction(TransactionError::CoinbasePosition)) => {
            Ok(RuleResult::FirstNotCoinbase)
        }
        Err(BlockError::Transaction(TransactionError::CoinbaseAfterFirst)) => {
            Ok(RuleResult::LaterNullPrevout)
        }
        Err(error) => bail!("unexpected coinbase_is_first error: {error:?}"),
    }
}

fn construction_header() -> Result<Arc<Header>> {
    static HEADER: LazyLock<std::result::Result<Arc<Header>, String>> = LazyLock::new(|| {
        let encoded = include_str!("../../../fixtures/upstream/mainnet-000000.hex");
        let compact_hex = encoded.split_whitespace().collect::<String>();
        let bytes = hex::decode(compact_hex)
            .map_err(|error| format!("embedded fixture hex is invalid: {error}"))?;
        let block = Block::zcash_deserialize(&bytes[..]).map_err(|error| {
            format!("embedded fixture does not parse as a Zebra block: {error}")
        })?;
        Ok(block.header)
    });
    let result = &*HEADER;

    result
        .as_ref()
        .map(Arc::clone)
        .map_err(|error| anyhow::anyhow!("{error}"))
}

#[derive(Debug, Deserialize)]
struct UpstreamManifest {
    format_version: u32,
    upstream_repository: String,
    upstream_commit: String,
    license: String,
    fixtures: Vec<FixtureManifest>,
}

#[derive(Debug, Deserialize)]
struct FixtureManifest {
    id: String,
    path: String,
    source_path: String,
    sha256: String,
    network: String,
    height: u32,
    minimum_transactions: usize,
    original_id: u32,
    original_expected: u32,
    mutations: Vec<MutationManifest>,
}

#[derive(Debug, Deserialize)]
struct MutationManifest {
    id: u32,
    kind: String,
    expected: u32,
}

fn load_upstream_cases(root: &Path) -> Result<UpstreamExport> {
    let manifest_path = root.join("manifest.toml");
    let manifest_text = std::fs::read_to_string(&manifest_path)
        .with_context(|| format!("reading upstream manifest {}", manifest_path.display()))?;
    let manifest: UpstreamManifest = toml::from_str(&manifest_text)
        .with_context(|| format!("parsing upstream manifest {}", manifest_path.display()))?;
    validate_manifest(&manifest)?;

    if manifest.fixtures.is_empty() {
        bail!("upstream manifest selects no fixtures")
    }

    let mut cases = Vec::new();
    let mut case_ids = HashSet::new();
    let mut mutation_count = 0;

    for fixture in &manifest.fixtures {
        validate_fixture_metadata(fixture)?;
        let block_bytes = read_fixture_bytes(root, fixture)?;
        let block = Block::zcash_deserialize(&block_bytes[..])
            .with_context(|| format!("parsing upstream fixture {}", fixture.id))?;

        let parsed_height = block
            .coinbase_height()
            .with_context(|| format!("upstream fixture {} has no coinbase height", fixture.id))?;
        if parsed_height.0 != fixture.height {
            bail!(
                "fixture {} height metadata is {}, parsed Zebra height is {}",
                fixture.id,
                fixture.height,
                parsed_height.0
            )
        }
        if block.transactions.len() < fixture.minimum_transactions {
            bail!(
                "fixture {} has {} transactions, fewer than manifest minimum {}",
                fixture.id,
                block.transactions.len(),
                fixture.minimum_transactions
            )
        }

        let original_result = check_block(&block)
            .with_context(|| format!("checking original upstream fixture {}", fixture.id))?;
        let original_expected = result_code(fixture.original_expected)
            .with_context(|| format!("reading original expected result for {}", fixture.id))?;
        if original_result != original_expected {
            bail!(
                "original upstream fixture {} returned {original_result:?}, manifest requires {original_expected:?}",
                fixture.id
            )
        }

        let original_view = project_block(&block);
        verify_raw_projection(&block, &original_view)
            .with_context(|| format!("verifying raw projection for fixture {}", fixture.id))?;
        let constructed_result = evaluate(&original_view).with_context(|| {
            format!("checking constructed projection for fixture {}", fixture.id)
        })?;
        if constructed_result != original_result {
            bail!(
                "constructed projection for fixture {} returned {constructed_result:?}, original Zebra block returned {original_result:?}",
                fixture.id
            )
        }
        insert_case(
            &mut cases,
            &mut case_ids,
            fixture.original_id,
            format!("upstream/{}/original", fixture.id),
            original_view,
            original_result,
        )?;

        for mutation in &fixture.mutations {
            let expected = result_code(mutation.expected).with_context(|| {
                format!(
                    "reading expected result for fixture {} mutation {}",
                    fixture.id, mutation.kind
                )
            })?;
            let mutated = apply_mutation(&block, &mutation.kind).with_context(|| {
                format!("mutating fixture {} with {}", fixture.id, mutation.kind)
            })?;
            let actual = check_block(&mutated).with_context(|| {
                format!(
                    "checking fixture {} mutation {} with Zebra",
                    fixture.id, mutation.kind
                )
            })?;
            if actual != expected {
                bail!(
                    "fixture {} mutation {} returned {actual:?}, manifest requires {expected:?}",
                    fixture.id,
                    mutation.kind
                )
            }

            let projected = project_block(&mutated);
            verify_raw_projection(&mutated, &projected).with_context(|| {
                format!(
                    "verifying raw projection for fixture {} mutation {}",
                    fixture.id, mutation.kind
                )
            })?;
            let constructed_result = evaluate(&projected).with_context(|| {
                format!(
                    "checking constructed projection for fixture {} mutation {}",
                    fixture.id, mutation.kind
                )
            })?;
            if constructed_result != actual {
                bail!(
                    "constructed projection for fixture {} mutation {} returned {constructed_result:?}, parsed Zebra object returned {actual:?}",
                    fixture.id,
                    mutation.kind
                )
            }

            insert_case(
                &mut cases,
                &mut case_ids,
                mutation.id,
                format!("upstream/{}/{}", fixture.id, mutation.kind),
                projected,
                actual,
            )?;
            mutation_count += 1;
        }
    }

    Ok(UpstreamExport {
        entries: manifest.fixtures.len(),
        mutations: mutation_count,
        cases,
        projection_verified: true,
    })
}

fn validate_manifest(manifest: &UpstreamManifest) -> Result<()> {
    if manifest.format_version != 1 {
        bail!(
            "unsupported upstream manifest version {}",
            manifest.format_version
        )
    }
    if manifest.upstream_repository != UPSTREAM_REPOSITORY {
        bail!(
            "upstream manifest repository {} does not match {}",
            manifest.upstream_repository,
            UPSTREAM_REPOSITORY
        )
    }
    if manifest.upstream_commit != UPSTREAM_COMMIT {
        bail!(
            "upstream manifest commit {} does not match pinned {}",
            manifest.upstream_commit,
            UPSTREAM_COMMIT
        )
    }
    if manifest.license != UPSTREAM_LICENSE {
        bail!(
            "upstream manifest license {} does not match {}",
            manifest.license,
            UPSTREAM_LICENSE
        )
    }
    Ok(())
}

fn validate_fixture_metadata(fixture: &FixtureManifest) -> Result<()> {
    if fixture.id.is_empty() || fixture.path.is_empty() || fixture.source_path.is_empty() {
        bail!("upstream fixture metadata must include id, path, and source path")
    }
    if !matches!(fixture.network.as_str(), "mainnet" | "testnet") {
        bail!("unsupported fixture network {}", fixture.network)
    }
    if fixture.minimum_transactions == 0 {
        bail!(
            "fixture {} must require at least one transaction",
            fixture.id
        )
    }
    Ok(())
}

fn read_fixture_bytes(root: &Path, fixture: &FixtureManifest) -> Result<Vec<u8>> {
    let path = root.join(&fixture.path);
    let text = std::fs::read_to_string(&path)
        .with_context(|| format!("reading fixture {}", path.display()))?;
    let compact_hex = text.split_whitespace().collect::<String>();
    let bytes = hex::decode(compact_hex)
        .with_context(|| format!("decoding hex fixture {}", path.display()))?;
    let actual_hash = hex::encode(Sha256::digest(&bytes));
    if actual_hash != fixture.sha256 {
        bail!(
            "fixture {} hash is {}, manifest requires {}",
            fixture.id,
            actual_hash,
            fixture.sha256
        )
    }
    Ok(bytes)
}

fn apply_mutation(block: &Block, kind: &str) -> Result<Block> {
    let mut mutated = block.clone();
    match kind {
        "remove_all_transactions" => mutated.transactions.clear(),
        "clear_first_transparent_inputs" => {
            let first = mutated
                .transactions
                .first()
                .context("fixture has no first transaction")?
                .as_ref()
                .clone();
            mutated.transactions[0] = Arc::new(first.with_transparent_inputs(Vec::new()));
        }
        "append_original_coinbase" => {
            let first = mutated
                .transactions
                .first()
                .cloned()
                .context("fixture has no first transaction")?;
            mutated.transactions.push(first);
        }
        _ => bail!("unknown upstream fixture mutation {kind}"),
    }
    Ok(mutated)
}

fn insert_case(
    cases: &mut Vec<Case>,
    case_ids: &mut HashSet<u32>,
    id: u32,
    suite: String,
    block: BlockView,
    expected: RuleResult,
) -> Result<()> {
    if !case_ids.insert(id) {
        bail!("duplicate upstream case id {id}")
    }
    cases.push(Case {
        id,
        suite,
        block,
        expected,
        seed: None,
        case_index: None,
    });
    Ok(())
}

fn result_code(code: u32) -> Result<RuleResult> {
    RuleResult::try_from(code).map_err(|_| anyhow::anyhow!("invalid rule result code {code}"))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use validation_core::{BlockView, Prevout, RuleResult, TransactionView};

    use super::{construct_block, evaluate, project_block, upstream_cases, verify_raw_projection};

    const NULL: Prevout = Prevout {
        hash_bytes: [0; 32],
        output_index: u32::MAX,
    };
    const ALMOST_NULL: Prevout = Prevout {
        hash_bytes: [0; 32],
        output_index: 0,
    };
    const ORDINARY: Prevout = Prevout {
        hash_bytes: [0x5a; 32],
        output_index: 7,
    };

    #[test]
    fn construction_and_raw_projection_preserve_every_outpoint() {
        let view = BlockView {
            transactions: vec![
                TransactionView {
                    transparent_inputs: vec![NULL, ORDINARY],
                },
                TransactionView {
                    transparent_inputs: Vec::new(),
                },
                TransactionView {
                    transparent_inputs: vec![ALMOST_NULL, NULL, ORDINARY],
                },
            ],
        };

        let block =
            construct_block(&view).expect("synthetic Zebra construction must preserve views");
        assert_eq!(project_block(&block), view);
        verify_raw_projection(&block, &view).expect("raw transparent prevouts must match the view");
    }

    #[test]
    fn evaluate_calls_the_upstream_helper_for_all_normalized_results() {
        assert_eq!(
            evaluate(&BlockView {
                transactions: Vec::new(),
            })
            .expect("Zebra must normalize no-transactions"),
            RuleResult::NoTransactions
        );
        assert_eq!(
            evaluate(&BlockView {
                transactions: vec![TransactionView {
                    transparent_inputs: vec![ORDINARY],
                }],
            })
            .expect("Zebra must normalize an invalid first transaction"),
            RuleResult::FirstNotCoinbase
        );
        assert_eq!(
            evaluate(&BlockView {
                transactions: vec![
                    TransactionView {
                        transparent_inputs: vec![NULL],
                    },
                    TransactionView {
                        transparent_inputs: vec![ORDINARY, NULL],
                    },
                ],
            })
            .expect("Zebra must normalize a later null prevout"),
            RuleResult::LaterNullPrevout
        );
    }

    #[test]
    fn upstream_manifest_executes_originals_and_every_mutation() {
        let root = Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../fixtures/upstream"
        ));
        let cases = upstream_cases(root).expect("all pinned upstream fixtures must load");
        assert_eq!(
            cases.len(),
            12,
            "three originals and nine manifest mutations"
        );
        assert!(
            cases
                .iter()
                .any(|case| case.suite == "upstream/mainnet-1687108/original"),
            "the selected multi-transaction fixture must execute"
        );
        assert!(
            cases
                .iter()
                .any(|case| case.suite.ends_with("append_original_coinbase")),
            "every declared mutation kind must execute"
        );
    }
}

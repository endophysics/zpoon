"""Private Zebra overlay. Only the wall-clock source is an input substitution.

Each original is retained so a detached reader can regenerate the entire delta.
Callbacks observe already-computed values, never supply keys, digests or results.
"""
from difflib import unified_diff
from hashlib import sha256
from pathlib import Path
import shutil

import nu8_transition_state_hooks as state_hooks

PINS = {
    'zebra-chain/src/lib.rs': '1fb73c2e62bc542bce405e97549f313c06743aa1866cc0099830813a3c0665dc',
    'zebra-consensus/src/block.rs': '33eacadada6b14bc780a7a00f161a04b5808689e0383fd1b9cb93d21fd7e7918',
    'zebra-consensus/src/transaction.rs': 'f7deba25651649bd8c0b249865af1dff8b840ad51111c546ed32841f990fd385',
    'zebra-script/src/lib.rs': '2c76d3ab50b6b2df5b6efbdd17f946b922f3da8f53b0eb8b42d6435ef2b33790',
    'zebra-consensus/src/script.rs': '5a223163161f63fdd32b9a2e577b7c11d01fb7c0f7fd72ec700884a320ac8d8a',
    'zebra-consensus/src/primitives/cache.rs': '3c0ab955641cdc8eb5db5e3f9b31e0e0a31ef430905f165f4cc0e287958e853a',
    'zebra-consensus/src/block/transactions.rs': '4d67b00f877d4d2dcf37e3975d4cd48ed623c0f19e116b6e125d8a2006cfaaba',
    'zebra-state/src/service/check.rs': 'b2d96d5090b4c794e93be15a08f7c8e4508118940cccf711b155841c6226978c',
    'zebra-chain/src/parameters/network/subsidy.rs': 'f780fa08ef5a9a23db74b4801bd4573a2e53cbca6f12655c8f6dc3a25dd3ee1d',
}

OBSERVER = (Path(__file__).resolve().parents[1]/'crates/modern-oracle/src/observation.rs').read_text()
POOL = '&format!("{:?}", bundle.bundle_version().value_pool())'
CACHE = '''
        let owner = crate::transaction::OBS.try_with(Clone::clone).ok();
        let kind = item.observation_kind();
        let observe = move |result: &'static str| {
            use zebra_chain::transition::Event;
            if let Some(tx) = &owner {
                match key {
                    Some(CacheKey::Transparent { context, input_index }) =>
                        tx.record(kind, input_index, &context, Event::Cache { result }),
                    Some(CacheKey::Shielded { pool, sighash, .. }) =>
                        tx.record(&format!("{pool:?}"), 0, &sighash, Event::Cache { result }),
                    None => (),
                }
            }
        };
'''


def before(anchor, expression):
    return anchor, expression + '\n' + anchor


def after(anchor, expression):
    return anchor, anchor + '\n' + expression


def note(message):
    return 'observation.note(format_args!(' + message + '));'


PATCHES = {
    'zebra-chain/src/lib.rs': [after('pub mod amount;', OBSERVER)],
    'zebra-consensus/src/block.rs': [
        ('use chrono::Utc;', ''),
        after('let block = request.block();','let observation = zebra_chain::transition::capture();'),
        after('let (sigops, block_miner_fees) = transactions::BlockTransactions {','observation: &observation,'),
        ('check::time_is_valid_at(&block.header, Utc::now(),',
         'check::time_is_valid_at(&block.header, observation.now(),'),
        ('let now = Utc::now();', 'let now = observation.now();\n' + note('"clock {}", now.timestamp()')),
        after('check::difficulty_is_valid(&block.header, &network, &height, &hash)?;', note('"target"')),
        after('check::equihash_solution_is_valid(&block.header)?;', note('"equihash"')),
        after('check::merkle_root_validity(&network, &block, &transaction_hashes)?;', note('"merkle"')),
        after('check::shielded_action_limits_are_valid(&block, &network, height, hash)?;', note('"limits"')),
        after('tx::check::coinbase_outputs_are_decryptable(&coinbase_tx, &network, height)?;', note('"recovery"')),
        before('if sigops > MAX_BLOCK_SIGOPS {', note('"sigops {sigops} {MAX_BLOCK_SIGOPS}"')),
        before('let prepared_block = zs::SemanticallyVerifiedBlock {', note('"verified {}", i64::from(block_miner_fees)')),
        before('record_phase("state_commit", &mut phase_start);\n                    Ok(hash)',
               note('"committed {committed_hash}"')),
    ],
    'zebra-consensus/src/block/transactions.rs': [
        after("pub(super) struct BlockTransactions<'a, V> {",
              "pub(super) observation: &'a zebra_chain::transition::Owner,"),
        after('let Self {','observation,'),
        ('for (&transaction_hash, transaction) in\n            transaction_hashes.iter().zip(block.transactions.iter())',
         'for (ordinal, (&transaction_hash, transaction)) in\n            transaction_hashes.iter().zip(block.transactions.iter()).enumerate()'),
        after('.call(tx::BlockRequest {','observation: observation.transaction(ordinal, transaction_hash.0),'),
    ],
    'zebra-consensus/src/transaction.rs': [
        before('pub mod check;', '''tokio::task_local! {
            pub(crate) static OBS: zebra_chain::transition::Transaction;
        }'''),
        after('pub struct BlockRequest {','/// Read-only identity of this dispatched occurrence.\n    pub observation: zebra_chain::transition::Transaction,'),
        ('async move {\n            tracing::trace!(?transaction_hash, ?req, "got tx verify request");',
         '''OBS.scope(req.observation.clone(), async move {
            let observation = req.observation.owner.clone();
            tracing::trace!(?transaction_hash, ?req, "got tx verify request");
            observation.note(format_args!("tx {}", zebra_chain::transition::digest(&transaction_hash.0)));'''),
        ('sigops,\n            })\n        }\n        .inspect(move |result| {',
         'sigops,\n            })\n        })\n        .inspect(move |result| {'),
        after('Self::block_spent_utxos(tx.clone(), known_utxos, state.clone()).await?;', '''
            for (point, coin) in &spent_utxos {
                use zebra_chain::transition::digest;
                let payload = if let Some(lock) = &coin.pq_lock {
                    format!("pq {} {} {}", lock.format.to_u8(), lock.scheme.to_u8(), digest(&lock.commitment))
                } else {
                    format!("legacy {}", digest(coin.output.lock_script.as_raw_bytes()))
                };
                observation.note(format_args!("spent {} {} {} {} {} {} {}",
                    digest(&transaction_hash.0), digest(&point.hash.0), point.index, coin.height.0,
                    coin.from_coinbase, u64::from(coin.output.value), payload));
            }'''),
        before('Ok(BlockResponse {', note('"checked {} {}", zebra_chain::transition::digest(&transaction_hash.0), miner_fee.map(i64::from).unwrap_or(0)')),
        after('if let Some((bundle, (spend_sighashes, binding_sighash))) = bundle {',
              'let _ = OBS.try_with(|tx| tx.messages("Sapling", &spend_sighashes, &binding_sighash));'),
        after('if let Some((bundle, (action_sighashes, binding_sighash))) = bundle {',
              f'let _ = OBS.try_with(|tx| tx.messages({POOL}, &action_sighashes, &binding_sighash));'),
        before('let item = match wtx_id {', f'let _ = OBS.try_with(|tx| tx.dispatch({POOL}, 0, "shared", &sighash.0));'),
        after('if let Some(bundle) = bundle {\n        let verifier = primitives::sapling::VERIFIER.clone();',
              'let _ = OBS.try_with(|tx| tx.dispatch("Sapling", 0, "shared", &sighash.0));'),
    ],
    'zebra-consensus/src/primitives/cache.rs': [
        after('pub(crate) trait CachedItem {', """fn observation_kind(&self) -> &'static str { "" }"""),
        after('let key = item.cache_key();',CACHE),
        after('self.metrics.hit.increment(1);','observe("hit");'),
        after('self.metrics.miss.increment(1);','observe("miss");'),
        before('// Only successes are recorded: see the module docs.',
               'observe(if result.is_ok() { "verified" } else { "failed" });'),
        after('outcome.report(&metrics);','if outcome.inserted { observe("inserted"); }'),
    ],
    'zebra-consensus/src/script.rs': [
        after('impl CachedItem for Request {', '''
            fn observation_kind(&self) -> &'static str {
                match self.kind { InputKind::Legacy => "Legacy", InputKind::Pq => "Pq" }
            }'''),
        after("fn verify(req: Request) -> BoxFuture<'static, Result<(), BoxError>> {", '''
            let site = crate::transaction::OBS.try_with(|tx| zebra_chain::transition::Script {
                tx: tx.clone(), pool: req.observation_kind(), index: req.input_index,
                context: match req.cache_key() {
                    Some(CacheKey::Transparent { context, .. }) => context,
                    _ => [0; 32],
                },
            }).ok();'''),
        ('spawn_fifo_and_convert(move || match kind {','spawn_fifo_and_convert(move || { let verify = || match kind {'),
        ('InputKind::Pq => cached_ffi_transaction.is_valid_pq(input_index),\n        })',
         '''InputKind::Pq => cached_ffi_transaction.is_valid_pq(input_index),
        }; if let Some(site) = site { site.run(verify) } else { verify() } })'''),
    ],
    'zebra-script/src/lib.rs': [
        before('let checker = PqSignatureChecker {',
               'zebra_chain::transition::callback(zebra_chain::transition::Event::Checker);'),
        before('/// Checks the Bonsai signatures and the lock time of a post-quantum (PQ) input.', '''
/// Interpreter-only control, not an admission path. A true script with no signature opcode.
pub fn conformance_no_signature() -> Result<bool, pq::Error> {
    let spend = pq::SpendingInput::scan(&[1, 0x51])?;
    let no_sighash = |_: &script::Code, _: &zcash_script::signature::HashType| None;
    zebra_chain::transition::callback(zebra_chain::transition::Event::Checker);
    let checker = PqSignatureChecker {
        message: &[0; 32],
        lock_time: CallbackTransactionSignatureChecker {
            sighash: &no_sighash, lock_time: 0, is_final: true,
        },
    };
    pq::eval_script(&spend, &transparent::pq_commitment(spend.body()), BONSAI_SIZES, &checker)
}'''),
        ('Ok(zpq_blake2_160::verify(', 'let accepted = zpq_blake2_160::verify('),
        ('zcash_transparent::bundle::pq::SIGNING_CONTEXT,\n            signature,\n        ))',
         '''zcash_transparent::bundle::pq::SIGNING_CONTEXT,
            signature,
        );
        zebra_chain::transition::bonsai(public_key, self.message,
            zcash_transparent::bundle::pq::SIGNING_CONTEXT, signature, accepted);
        Ok(accepted)'''),
        ('.sighash(our_hash_type, Some((input_index, script_code_vec)))\n                        .0,\n                )',
         '.sighash(our_hash_type, Some((input_index, script_code_vec)))\n                        .0,\n                ).inspect(|msg| { '
         + 'zebra_chain::transition::callback(zebra_chain::transition::Event::Legacy { message: zebra_chain::transition::digest(msg) }); })'),
    ],
    'zebra-state/src/service/check.rs': [
        before('let deferred_pool_balance_change =\n        subsidy::subsidy_is_valid(&contextual.block, network, expected_block_subsidy)',
               'zebra_chain::transition::accounting(format_args!("subsidy {} {} {}", i64::from(parent_chain_value_pools.nsm_amount()), i64::from(expected_block_subsidy), i64::from(block_miner_fees)));'),
    ],
    'zebra-chain/src/parameters/network/subsidy.rs': [
        before('(seed - reissued)? + contributed',
               'crate::transition::accounting(format_args!("reserve {} {} {}", i64::from(seed), i64::from(reissued), i64::from(contributed)));'),
    ],
    **state_hooks.PATCHES,
}


def overlay(name, original):
    pre = sha256(original.encode()).hexdigest()
    if pre != (PINS | state_hooks.PINS)[name]:
        raise ValueError('unselected instrumentation source: ' + name)
    changed = original
    for old, new in PATCHES[name]:
        if changed.count(old) != 1:
            raise ValueError(f'nonunique instrumentation anchor: {name}: {old}')
        changed = changed.replace(old, new)
    diff = ''.join(unified_diff(original.splitlines(True), changed.splitlines(True), 'a/' + name, 'b/' + name))
    return changed, dict(source=original, before=pre, after=sha256(changed.encode()).hexdigest(), diff=diff)


def stage(source: Path, destination: Path):
    shutil.copytree(source, destination, symlinks=True,
                    ignore=shutil.ignore_patterns('.git', 'target', '__pycache__', '.DS_Store'))
    records = {}
    for name in PATCHES:
        changed, records[name] = overlay(name, (source / name).read_text())
        (destination / name).write_text(changed)
    return records


def verify(records):
    if set(records) != set(PATCHES) or any(row != overlay(path, row['source'])[1] for path, row in records.items()):
        raise ValueError('unapproved Zebra instrumentation')

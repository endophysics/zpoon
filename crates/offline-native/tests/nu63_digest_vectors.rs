//! Independent ZIP 229 / ZIP 244 transaction-digest characterizations.
//!
//! Case IDs:
//! - `NU63-DIGEST-001`: a V6 Sapling output-only bundle has no synthetic anchor.
//! - `NU63-DIGEST-002`: a V6 Sapling anchor changes authorizing data, not effects.
//! - `NU63-DIGEST-003`: V6 Orchard and Ironwood anchors use separate present/empty domains.
//! - `NU63-DIGEST-004`: V5 Sapling and Orchard anchors remain effecting data.
//!
//! Each fixture is serialized to bytes and reparsed through Zebra before its ID
//! and authorization commitment are compared to this module's byte-level
//! BLAKE2b-256 preimage construction. The copied Sapling components and the
//! deterministic Orchard-shaped bundles are structural digest vectors only:
//! their proofs and signatures are not valid. Genuine proof verification and
//! transaction authorization remain separate native witnesses; these vectors
//! do not claim block-admission evidence.
//!
//! Reproduce only this characterization with:
//! `cargo test --manifest-path crates/offline-native/Cargo.toml --test nu63_digest_vectors`.
//! It intentionally requires only the pinned Zebra test vectors and local,
//! deterministic structural fixtures; it does not verify proofs, signatures,
//! scripts, chain context, or block admission.

use std::ops::Range;

use zcash_primitives::transaction::TransactionData;
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::ZatBalance,
};
use zebra_chain::{
    block::Block,
    parameters::NetworkUpgrade,
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::{
        arbitrary::shielded::{fake_bundle_for_branch, fake_v6_transaction},
        Transaction, TxVersion,
    },
};

const ACTION_WIRE_SIZE: usize = 32 * 5 + 580 + 80;
const SAPLING_SPEND_PREFIX_SIZE: usize = 32 * 3;
const SAPLING_OUTPUT_PREFIX_SIZE: usize = 32 * 3 + 580 + 80;
const GROTH16_PROOF_SIZE: usize = 192;
const REDDSA_SIGNATURE_SIZE: usize = 64;

const HEADER: &[u8; 16] = b"ZTxIdHeadersHash";
const TRANSPARENT: &[u8; 16] = b"ZTxIdTranspaHash";
const TRANSPARENT_AUTH: &[u8; 16] = b"ZTxAuthTransHash";
const SAPLING: &[u8; 16] = b"ZTxIdSaplingHash";
const SAPLING_SPENDS: &[u8; 16] = b"ZTxIdSSpendsHash";
const SAPLING_SPEND_COMPACT: &[u8; 16] = b"ZTxIdSSpendCHash";
const SAPLING_SPEND_NONCOMPACT_V5: &[u8; 16] = b"ZTxIdSSpendNHash";
const SAPLING_SPEND_NONCOMPACT_V6: &[u8; 16] = b"ZTxIdSSpendNH_v6";
const SAPLING_OUTPUTS: &[u8; 16] = b"ZTxIdSOutputHash";
const SAPLING_OUTPUT_COMPACT: &[u8; 16] = b"ZTxIdSOutC__Hash";
const SAPLING_OUTPUT_MEMOS: &[u8; 16] = b"ZTxIdSOutM__Hash";
const SAPLING_OUTPUT_NONCOMPACT: &[u8; 16] = b"ZTxIdSOutN__Hash";
const SAPLING_AUTH_V5: &[u8; 16] = b"ZTxAuthSapliHash";
const SAPLING_AUTH_V6: &[u8; 16] = b"ZTxAuthSapliH_v6";
const ORCHARD_COMPACT: &[u8; 16] = b"ZTxIdOrcActCHash";
const ORCHARD_MEMOS: &[u8; 16] = b"ZTxIdOrcActMHash";
const ORCHARD_NONCOMPACT: &[u8; 16] = b"ZTxIdOrcActNHash";
const ORCHARD_V5: &[u8; 16] = b"ZTxIdOrchardHash";
const ORCHARD_AUTH_V5: &[u8; 16] = b"ZTxAuthOrchaHash";
const ORCHARD_V6: &[u8; 16] = b"ZTxIdOrchardH_v6";
const ORCHARD_AUTH_V6: &[u8; 16] = b"ZTxAuthOrchaH_v6";
const IRONWOOD_COMPACT: &[u8; 16] = b"ZTxIdIrnActCH_v6";
const IRONWOOD_MEMOS: &[u8; 16] = b"ZTxIdIrnActMH_v6";
const IRONWOOD_NONCOMPACT: &[u8; 16] = b"ZTxIdIrnActNH_v6";
const IRONWOOD_V6: &[u8; 16] = b"ZTxIdIronwd_H_v6";
const IRONWOOD_AUTH_V6: &[u8; 16] = b"ZTxAuthIrnwdH_v6";
const TXID_PREFIX: &[u8; 12] = b"ZcashTxHash_";
const AUTH_PREFIX: &[u8; 12] = b"ZTxAuthHash_";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DigestVersion {
    V5,
    V6,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Component {
    Sapling,
    Orchard,
    Ironwood,
}

#[derive(Clone, Copy)]
struct PoolDomains {
    component: &'static [u8; 16],
    compact: &'static [u8; 16],
    memos: &'static [u8; 16],
    noncompact: &'static [u8; 16],
    auth: &'static [u8; 16],
}

const ORCHARD_V5_DOMAINS: PoolDomains = PoolDomains {
    component: ORCHARD_V5,
    compact: ORCHARD_COMPACT,
    memos: ORCHARD_MEMOS,
    noncompact: ORCHARD_NONCOMPACT,
    auth: ORCHARD_AUTH_V5,
};

const ORCHARD_V6_DOMAINS: PoolDomains = PoolDomains {
    component: ORCHARD_V6,
    compact: ORCHARD_COMPACT,
    memos: ORCHARD_MEMOS,
    noncompact: ORCHARD_NONCOMPACT,
    auth: ORCHARD_AUTH_V6,
};

const IRONWOOD_V6_DOMAINS: PoolDomains = PoolDomains {
    component: IRONWOOD_V6,
    compact: IRONWOOD_COMPACT,
    memos: IRONWOOD_MEMOS,
    noncompact: IRONWOOD_NONCOMPACT,
    auth: IRONWOOD_AUTH_V6,
};

#[derive(Clone, Debug)]
struct SaplingWire {
    spend_count: usize,
    spend_prefix_start: usize,
    output_count: usize,
    output_prefix_start: usize,
    value_balance: Option<Range<usize>>,
    anchor: Option<Range<usize>>,
    spend_proofs: Option<Range<usize>>,
    spend_signatures: Option<Range<usize>>,
    output_proofs: Option<Range<usize>>,
    binding_signature: Option<Range<usize>>,
}

#[derive(Clone, Debug)]
struct PoolWire {
    action_count: usize,
    action_start: usize,
    flags: Option<Range<usize>>,
    value_balance: Option<Range<usize>>,
    anchor: Option<Range<usize>>,
    proof: Option<Range<usize>>,
    spend_signatures: Option<Range<usize>>,
    binding_signature: Option<Range<usize>>,
}

#[derive(Clone, Debug)]
struct WireTransaction {
    header: Range<usize>,
    branch_id: [u8; 4],
    sapling: SaplingWire,
    orchard: PoolWire,
    ironwood: Option<PoolWire>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Digests {
    txid: [u8; 32],
    auth: [u8; 32],
}

fn hasher(personalization: &[u8; 16]) -> blake2b_simd::State {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(personalization)
        .to_state()
}

fn finish(state: blake2b_simd::State) -> [u8; 32] {
    state
        .finalize()
        .as_bytes()
        .try_into()
        .expect("BLAKE2b-256 output is 32 bytes")
}

fn hash_parts<'a>(personalization: &[u8; 16], parts: impl IntoIterator<Item = &'a [u8]>) -> [u8; 32] {
    let mut state = hasher(personalization);
    for part in parts {
        state.update(part);
    }
    finish(state)
}

fn top_personalization(prefix: &[u8; 12], branch_id: &[u8; 4]) -> [u8; 16] {
    let mut personalization = [0; 16];
    personalization[..12].copy_from_slice(prefix);
    personalization[12..].copy_from_slice(branch_id);
    personalization
}

fn take(raw: &[u8], offset: &mut usize, length: usize, name: &str) -> Range<usize> {
    let start = *offset;
    let end = start.checked_add(length).expect("vector offset fits usize");
    assert!(end <= raw.len(), "{name} fits in vector bytes");
    *offset = end;
    start..end
}

fn compact_size(raw: &[u8], offset: &mut usize, name: &str) -> usize {
    let marker = raw
        .get(*offset)
        .copied()
        .unwrap_or_else(|| panic!("{name} CompactSize marker is present"));
    *offset += 1;
    let (value, minimum) = match marker {
        0..=252 => (u64::from(marker), 0),
        253 => {
            let bytes: [u8; 2] = raw[take(raw, offset, 2, name)]
                .try_into()
                .expect("two CompactSize bytes");
            (u64::from(u16::from_le_bytes(bytes)), 253)
        }
        254 => {
            let bytes: [u8; 4] = raw[take(raw, offset, 4, name)]
                .try_into()
                .expect("four CompactSize bytes");
            (u64::from(u32::from_le_bytes(bytes)), 0x1_0000)
        }
        255 => {
            let bytes: [u8; 8] = raw[take(raw, offset, 8, name)]
                .try_into()
                .expect("eight CompactSize bytes");
            (u64::from_le_bytes(bytes), 0x1_0000_0000)
        }
    };
    assert!(value >= minimum, "{name} CompactSize is canonical");
    usize::try_from(value).expect("test-vector count fits usize")
}

fn parse_sapling(raw: &[u8], offset: &mut usize) -> SaplingWire {
    let spend_count = compact_size(raw, offset, "Sapling spend count");
    let spend_prefix_start = *offset;
    take(
        raw,
        offset,
        spend_count
            .checked_mul(SAPLING_SPEND_PREFIX_SIZE)
            .expect("Sapling spend prefixes fit"),
        "Sapling spend prefixes",
    );

    let output_count = compact_size(raw, offset, "Sapling output count");
    let output_prefix_start = *offset;
    take(
        raw,
        offset,
        output_count
            .checked_mul(SAPLING_OUTPUT_PREFIX_SIZE)
            .expect("Sapling output prefixes fit"),
        "Sapling output prefixes",
    );

    if spend_count == 0 && output_count == 0 {
        return SaplingWire {
            spend_count,
            spend_prefix_start,
            output_count,
            output_prefix_start,
            value_balance: None,
            anchor: None,
            spend_proofs: None,
            spend_signatures: None,
            output_proofs: None,
            binding_signature: None,
        };
    }

    let value_balance = take(raw, offset, 8, "Sapling value balance");
    let anchor = (spend_count > 0).then(|| take(raw, offset, 32, "Sapling anchor"));
    let spend_proofs = take(
        raw,
        offset,
        spend_count
            .checked_mul(GROTH16_PROOF_SIZE)
            .expect("Sapling spend proofs fit"),
        "Sapling spend proofs",
    );
    let spend_signatures = take(
        raw,
        offset,
        spend_count
            .checked_mul(REDDSA_SIGNATURE_SIZE)
            .expect("Sapling spend signatures fit"),
        "Sapling spend signatures",
    );
    let output_proofs = take(
        raw,
        offset,
        output_count
            .checked_mul(GROTH16_PROOF_SIZE)
            .expect("Sapling output proofs fit"),
        "Sapling output proofs",
    );
    let binding_signature = take(raw, offset, REDDSA_SIGNATURE_SIZE, "Sapling binding signature");

    SaplingWire {
        spend_count,
        spend_prefix_start,
        output_count,
        output_prefix_start,
        value_balance: Some(value_balance),
        anchor,
        spend_proofs: Some(spend_proofs),
        spend_signatures: Some(spend_signatures),
        output_proofs: Some(output_proofs),
        binding_signature: Some(binding_signature),
    }
}

fn parse_pool(raw: &[u8], offset: &mut usize) -> PoolWire {
    let action_count = compact_size(raw, offset, "pool action count");
    let action_start = *offset;
    take(
        raw,
        offset,
        action_count
            .checked_mul(ACTION_WIRE_SIZE)
            .expect("Action encodings fit"),
        "pool actions",
    );

    if action_count == 0 {
        return PoolWire {
            action_count,
            action_start,
            flags: None,
            value_balance: None,
            anchor: None,
            proof: None,
            spend_signatures: None,
            binding_signature: None,
        };
    }

    let flags = take(raw, offset, 1, "pool flags");
    let value_balance = take(raw, offset, 8, "pool value balance");
    let anchor = take(raw, offset, 32, "pool anchor");
    let proof_length = compact_size(raw, offset, "pool proof length");
    let proof = take(raw, offset, proof_length, "pool proof");
    let spend_signatures = take(
        raw,
        offset,
        action_count
            .checked_mul(REDDSA_SIGNATURE_SIZE)
            .expect("Action signatures fit"),
        "pool spend signatures",
    );
    let binding_signature = take(raw, offset, REDDSA_SIGNATURE_SIZE, "pool binding signature");

    PoolWire {
        action_count,
        action_start,
        flags: Some(flags),
        value_balance: Some(value_balance),
        anchor: Some(anchor),
        proof: Some(proof),
        spend_signatures: Some(spend_signatures),
        binding_signature: Some(binding_signature),
    }
}

fn parse_digest_wire(raw: &[u8], version: DigestVersion) -> WireTransaction {
    assert!(raw.len() >= 22, "V5/V6 header and empty transparent counts fit");
    let encoded_version = u32::from_le_bytes(raw[..4].try_into().expect("version field"));
    assert_eq!(
        encoded_version & 0x7fff_ffff,
        match version {
            DigestVersion::V5 => 5,
            DigestVersion::V6 => 6,
        },
        "fixture transaction version",
    );
    assert_ne!(encoded_version & 0x8000_0000, 0, "V5/V6 overwinter flag");

    let mut offset = 20;
    assert_eq!(compact_size(raw, &mut offset, "transparent input count"), 0);
    assert_eq!(compact_size(raw, &mut offset, "transparent output count"), 0);
    let sapling = parse_sapling(raw, &mut offset);
    let orchard = parse_pool(raw, &mut offset);
    let ironwood = match version {
        DigestVersion::V5 => None,
        DigestVersion::V6 => Some(parse_pool(raw, &mut offset)),
    };
    assert_eq!(offset, raw.len(), "fixture has no unparsed bytes");

    WireTransaction {
        header: 0..20,
        branch_id: raw[8..12].try_into().expect("branch ID field"),
        sapling,
        orchard,
        ironwood,
    }
}

fn sapling_txid(raw: &[u8], sapling: &SaplingWire, version: DigestVersion) -> [u8; 32] {
    if sapling.value_balance.is_none() {
        return hash_parts(SAPLING, []);
    }

    let mut compact = hasher(SAPLING_SPEND_COMPACT);
    let mut noncompact = hasher(match version {
        DigestVersion::V5 => SAPLING_SPEND_NONCOMPACT_V5,
        DigestVersion::V6 => SAPLING_SPEND_NONCOMPACT_V6,
    });
    for index in 0..sapling.spend_count {
        let start = sapling.spend_prefix_start + index * SAPLING_SPEND_PREFIX_SIZE;
        compact.update(&raw[start + 32..start + 64]);
        noncompact.update(&raw[start..start + 32]);
        if version == DigestVersion::V5 {
            noncompact.update(&raw[sapling.anchor.clone().expect("V5 spend anchor")]);
        }
        noncompact.update(&raw[start + 64..start + 96]);
    }
    let spends = if sapling.spend_count == 0 {
        hash_parts(SAPLING_SPENDS, [])
    } else {
        let compact = finish(compact);
        let noncompact = finish(noncompact);
        hash_parts(SAPLING_SPENDS, [&compact[..], &noncompact[..]])
    };

    let mut output_compact = hasher(SAPLING_OUTPUT_COMPACT);
    let mut output_memos = hasher(SAPLING_OUTPUT_MEMOS);
    let mut output_noncompact = hasher(SAPLING_OUTPUT_NONCOMPACT);
    for index in 0..sapling.output_count {
        let start = sapling.output_prefix_start + index * SAPLING_OUTPUT_PREFIX_SIZE;
        let enc_ciphertext = start + 96;
        output_compact.update(&raw[start + 32..start + 64]);
        output_compact.update(&raw[start + 64..start + 96]);
        output_compact.update(&raw[enc_ciphertext..enc_ciphertext + 52]);
        output_memos.update(&raw[enc_ciphertext + 52..enc_ciphertext + 564]);
        output_noncompact.update(&raw[start..start + 32]);
        output_noncompact.update(&raw[enc_ciphertext + 564..enc_ciphertext + 580]);
        output_noncompact.update(&raw[enc_ciphertext + 580..enc_ciphertext + 660]);
    }
    let outputs = if sapling.output_count == 0 {
        hash_parts(SAPLING_OUTPUTS, [])
    } else {
        let compact = finish(output_compact);
        let memos = finish(output_memos);
        let noncompact = finish(output_noncompact);
        hash_parts(SAPLING_OUTPUTS, [&compact[..], &memos[..], &noncompact[..]])
    };

    hash_parts(
        SAPLING,
        [
            &spends[..],
            &outputs[..],
            &raw[sapling.value_balance.clone().expect("Sapling bundle")],
        ],
    )
}

fn sapling_auth(raw: &[u8], sapling: &SaplingWire, version: DigestVersion) -> [u8; 32] {
    let personalization = match version {
        DigestVersion::V5 => SAPLING_AUTH_V5,
        DigestVersion::V6 => SAPLING_AUTH_V6,
    };
    let Some(spend_proofs) = sapling.spend_proofs.clone() else {
        return hash_parts(personalization, []);
    };
    let mut state = hasher(personalization);
    state.update(&raw[spend_proofs]);
    state.update(&raw[sapling.spend_signatures.clone().expect("Sapling bundle")]);
    state.update(&raw[sapling.output_proofs.clone().expect("Sapling bundle")]);
    state.update(&raw[sapling.binding_signature.clone().expect("Sapling bundle")]);
    if version == DigestVersion::V6 {
        if let Some(anchor) = sapling.anchor.clone() {
            state.update(&raw[anchor]);
        }
    }
    finish(state)
}

fn pool_action_digests(raw: &[u8], pool: &PoolWire, domains: PoolDomains) -> ([u8; 32], [u8; 32], [u8; 32]) {
    let mut compact = hasher(domains.compact);
    let mut memos = hasher(domains.memos);
    let mut noncompact = hasher(domains.noncompact);
    for index in 0..pool.action_count {
        let start = pool.action_start + index * ACTION_WIRE_SIZE;
        let enc_ciphertext = start + 160;
        compact.update(&raw[start + 32..start + 64]);
        compact.update(&raw[start + 96..start + 128]);
        compact.update(&raw[start + 128..start + 160]);
        compact.update(&raw[enc_ciphertext..enc_ciphertext + 52]);
        memos.update(&raw[enc_ciphertext + 52..enc_ciphertext + 564]);
        noncompact.update(&raw[start..start + 32]);
        noncompact.update(&raw[start + 64..start + 96]);
        noncompact.update(&raw[enc_ciphertext + 564..enc_ciphertext + 580]);
        noncompact.update(&raw[enc_ciphertext + 580..enc_ciphertext + 660]);
    }
    (finish(compact), finish(memos), finish(noncompact))
}

fn pool_txid(raw: &[u8], pool: &PoolWire, domains: PoolDomains, includes_anchor: bool) -> [u8; 32] {
    if pool.action_count == 0 {
        return hash_parts(domains.component, []);
    }
    let (compact, memos, noncompact) = pool_action_digests(raw, pool, domains);
    let mut state = hasher(domains.component);
    state.update(&compact);
    state.update(&memos);
    state.update(&noncompact);
    state.update(&raw[pool.flags.clone().expect("nonempty pool")]);
    state.update(&raw[pool.value_balance.clone().expect("nonempty pool")]);
    if includes_anchor {
        state.update(&raw[pool.anchor.clone().expect("nonempty pool")]);
    }
    finish(state)
}

fn pool_auth(raw: &[u8], pool: &PoolWire, domains: PoolDomains, includes_anchor: bool) -> [u8; 32] {
    if pool.action_count == 0 {
        return hash_parts(domains.auth, []);
    }
    let mut state = hasher(domains.auth);
    state.update(&raw[pool.proof.clone().expect("nonempty pool")]);
    state.update(&raw[pool.spend_signatures.clone().expect("nonempty pool")]);
    state.update(&raw[pool.binding_signature.clone().expect("nonempty pool")]);
    if includes_anchor {
        state.update(&raw[pool.anchor.clone().expect("nonempty pool")]);
    }
    finish(state)
}

fn top_digest(prefix: &[u8; 12], branch_id: &[u8; 4], children: &[&[u8; 32]]) -> [u8; 32] {
    let personalization = top_personalization(prefix, branch_id);
    hash_parts(&personalization, children.iter().copied().map(|child| &child[..]))
}

fn expected_digests(raw: &[u8], wire: &WireTransaction, version: DigestVersion) -> Digests {
    let header = hash_parts(HEADER, [&raw[wire.header.clone()]]);
    let transparent = hash_parts(TRANSPARENT, []);
    let transparent_auth = hash_parts(TRANSPARENT_AUTH, []);
    let sapling = sapling_txid(raw, &wire.sapling, version);
    let sapling_auth = sapling_auth(raw, &wire.sapling, version);

    match version {
        DigestVersion::V5 => {
            let orchard = pool_txid(raw, &wire.orchard, ORCHARD_V5_DOMAINS, true);
            let orchard_auth = pool_auth(raw, &wire.orchard, ORCHARD_V5_DOMAINS, false);
            Digests {
                txid: top_digest(TXID_PREFIX, &wire.branch_id, &[&header, &transparent, &sapling, &orchard]),
                auth: top_digest(
                    AUTH_PREFIX,
                    &wire.branch_id,
                    &[&transparent_auth, &sapling_auth, &orchard_auth],
                ),
            }
        }
        DigestVersion::V6 => {
            let orchard = pool_txid(raw, &wire.orchard, ORCHARD_V6_DOMAINS, false);
            let orchard_auth = pool_auth(raw, &wire.orchard, ORCHARD_V6_DOMAINS, true);
            let ironwood_wire = wire.ironwood.as_ref().expect("V6 Ironwood component");
            let ironwood = pool_txid(raw, ironwood_wire, IRONWOOD_V6_DOMAINS, false);
            let ironwood_auth = pool_auth(raw, ironwood_wire, IRONWOOD_V6_DOMAINS, true);
            Digests {
                txid: top_digest(
                    TXID_PREFIX,
                    &wire.branch_id,
                    &[&header, &transparent, &sapling, &orchard, &ironwood],
                ),
                auth: top_digest(
                    AUTH_PREFIX,
                    &wire.branch_id,
                    &[&transparent_auth, &sapling_auth, &orchard_auth, &ironwood_auth],
                ),
            }
        }
    }
}

fn zebra_digests(raw: &[u8], version: DigestVersion) -> (WireTransaction, Digests) {
    let transaction = Transaction::zcash_deserialize(raw).expect("fixture reaches Zebra's production decoder");
    assert_eq!(
        transaction
            .zcash_serialize_to_vec()
            .expect("parsed fixture serializes"),
        raw,
        "Zebra preserves exact fixture bytes",
    );
    assert_eq!(
        transaction.tx_version(),
        match version {
            DigestVersion::V5 => TxVersion::V5,
            DigestVersion::V6 => TxVersion::V6,
        },
        "Zebra parsed requested transaction version",
    );
    let wire = parse_digest_wire(raw, version);
    let expected = expected_digests(raw, &wire, version);
    let observed = Digests {
        txid: transaction.hash().0,
        auth: transaction.auth_digest().expect("V5/V6 auth digest").0,
    };
    assert_eq!(observed, expected, "independent ZIP digest preimages match Zebra");
    (wire, observed)
}

fn raw_v6(orchard: Option<usize>, ironwood: Option<usize>) -> Vec<u8> {
    let branch = BranchId::Nu6_3;
    let orchard = orchard.map(|seed| {
        fake_bundle_for_branch(branch, orchard::ValuePool::Orchard, 1, seed as u64)
            .expect("NU6.3 has an Orchard bundle version")
    });
    let ironwood = ironwood.map(|seed| {
        fake_bundle_for_branch(branch, orchard::ValuePool::Ironwood, 1, seed as u64)
            .expect("NU6.3 has an Ironwood bundle version")
    });
    fake_v6_transaction(NetworkUpgrade::Nu6_3, orchard, ironwood)
        .zcash_serialize_to_vec()
        .expect("deterministic V6 structural fixture serializes")
}

fn raw_v5_orchard() -> Vec<u8> {
    let orchard = fake_bundle_for_branch(BranchId::Nu5, orchard::ValuePool::Orchard, 1, 0x50229)
        .expect("NU5 has an Orchard bundle version");
    Transaction::test_v5_with_orchard(
        NetworkUpgrade::Nu5,
        Vec::new(),
        Vec::new(),
        zebra_chain::transaction::LockTime::unlocked(),
        zebra_chain::block::Height::MIN,
        Some(orchard),
    )
    .zcash_serialize_to_vec()
    .expect("deterministic V5 Orchard fixture serializes")
}

type SaplingBundle = sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>;

fn pinned_sapling_bundle(with_spends: bool) -> SaplingBundle {
    let raw = if with_spends {
        &zebra_test::vectors::BLOCK_TESTNET_1842421_BYTES[..]
    } else {
        &zebra_test::vectors::BLOCK_TESTNET_1842432_BYTES[..]
    };
    let block = Block::zcash_deserialize(&raw[..]).expect("pinned Zebra block parses");
    block
        .transactions
        .iter()
        .filter_map(|transaction| transaction.sapling_bundle())
        .find(|bundle| (!bundle.shielded_spends().is_empty()) == with_spends)
        .cloned()
        .unwrap_or_else(|| {
            panic!(
                "pinned Zebra vector contains a Sapling {} bundle",
                if with_spends { "spend" } else { "output-only" },
            )
        })
}

fn raw_sapling(bundle: SaplingBundle, version: DigestVersion) -> Vec<u8> {
    let transaction = match version {
        DigestVersion::V5 => TransactionData::from_parts(
            TxVersion::V5,
            BranchId::Nu5,
            0,
            BlockHeight::from_u32(0),
            None,
            None,
            Some(bundle),
            None,
        ),
        DigestVersion::V6 => TransactionData::from_parts_v6(
            BranchId::Nu6_3,
            0,
            BlockHeight::from_u32(0),
            None,
            Some(bundle),
            None,
            None,
        ),
    }
    .freeze()
    .expect("pinned Sapling component forms a structural transaction");
    let mut raw = Vec::new();
    transaction
        .write(&mut raw)
        .expect("structural transaction serializes");
    raw
}

fn anchor_range(wire: &WireTransaction, component: Component) -> Range<usize> {
    match component {
        Component::Sapling => wire.sapling.anchor.clone().expect("Sapling spend anchor"),
        Component::Orchard => wire.orchard.anchor.clone().expect("Orchard anchor"),
        Component::Ironwood => wire
            .ironwood
            .as_ref()
            .and_then(|pool| pool.anchor.clone())
            .expect("Ironwood anchor"),
    }
}

fn assert_v6_anchor_is_authorizing_only(raw: Vec<u8>, component: Component) {
    let (wire, before) = zebra_digests(&raw, DigestVersion::V6);
    let anchor = anchor_range(&wire, component);
    assert_ne!(&raw[anchor.clone()], &[0; 32], "fixture anchor is mutable");

    let mut reanchored = raw.clone();
    reanchored[anchor].fill(0);
    let (_, after) = zebra_digests(&reanchored, DigestVersion::V6);

    assert_eq!(before.txid, after.txid, "V6 {component:?} anchor is not effecting data");
    assert_ne!(before.auth, after.auth, "V6 {component:?} anchor is authorizing data");
}

fn assert_v5_anchor_remains_effecting(raw: Vec<u8>, component: Component) {
    let (wire, before) = zebra_digests(&raw, DigestVersion::V5);
    let anchor = anchor_range(&wire, component);
    assert_ne!(&raw[anchor.clone()], &[0; 32], "fixture anchor is mutable");

    let mut reanchored = raw.clone();
    reanchored[anchor].fill(0);
    let (_, after) = zebra_digests(&reanchored, DigestVersion::V5);

    assert_ne!(before.txid, after.txid, "V5 {component:?} anchor remains effecting data");
    assert_eq!(before.auth, after.auth, "V5 {component:?} anchor is absent from auth data");
}

#[test]
fn nu63_digest_001_v6_sapling_output_only_omits_anchor() {
    let raw = raw_sapling(pinned_sapling_bundle(false), DigestVersion::V6);
    let (wire, observed) = zebra_digests(&raw, DigestVersion::V6);
    assert_eq!(wire.sapling.spend_count, 0, "pinned bundle is output-only");
    assert!(wire.sapling.output_count > 0, "pinned bundle has an output");
    assert!(wire.sapling.anchor.is_none(), "output-only Sapling serializes no anchor");

    let actual_sapling_auth = sapling_auth(&raw, &wire.sapling, DigestVersion::V6);
    let mut wrong_state = hasher(SAPLING_AUTH_V6);
    wrong_state.update(&raw[wire.sapling.spend_proofs.clone().expect("Sapling bundle")]);
    wrong_state.update(&raw[wire.sapling.spend_signatures.clone().expect("Sapling bundle")]);
    wrong_state.update(&raw[wire.sapling.output_proofs.clone().expect("Sapling bundle")]);
    wrong_state.update(&raw[wire.sapling.binding_signature.clone().expect("Sapling bundle")]);
    wrong_state.update(&[0; 32]);
    let invented_anchor_auth = finish(wrong_state);
    assert_ne!(
        actual_sapling_auth, invented_anchor_auth,
        "an output-only V6 Sapling auth digest does not invent an absent spend anchor",
    );
    assert_eq!(
        observed.auth,
        expected_digests(&raw, &wire, DigestVersion::V6).auth,
        "the full V6 authorization commitment uses the anchor-free Sapling preimage",
    );
}

#[test]
fn nu63_digest_002_v6_sapling_anchor_is_authorizing_only() {
    assert_v6_anchor_is_authorizing_only(
        raw_sapling(pinned_sapling_bundle(true), DigestVersion::V6),
        Component::Sapling,
    );
}

#[test]
fn nu63_digest_003_v6_orchard_and_ironwood_domains_are_separate() {
    let orchard_raw = raw_v6(Some(0x63_0A), None);
    let (orchard_wire, _) = zebra_digests(&orchard_raw, DigestVersion::V6);
    let ironwood_raw = raw_v6(None, Some(0x63_1A));
    let (ironwood_wire, _) = zebra_digests(&ironwood_raw, DigestVersion::V6);

    let ironwood_empty = pool_txid(
        &orchard_raw,
        orchard_wire.ironwood.as_ref().expect("empty Ironwood"),
        IRONWOOD_V6_DOMAINS,
        false,
    );
    let orchard_empty = pool_txid(
        &ironwood_raw,
        &ironwood_wire.orchard,
        ORCHARD_V6_DOMAINS,
        false,
    );
    let orchard_present =
        pool_txid(&orchard_raw, &orchard_wire.orchard, ORCHARD_V6_DOMAINS, false);
    let ironwood_present = pool_txid(
        &ironwood_raw,
        ironwood_wire.ironwood.as_ref().expect("present Ironwood"),
        IRONWOOD_V6_DOMAINS,
        false,
    );
    let orchard_auth_empty = pool_auth(
        &ironwood_raw,
        &ironwood_wire.orchard,
        ORCHARD_V6_DOMAINS,
        true,
    );
    let ironwood_auth_empty = pool_auth(
        &orchard_raw,
        orchard_wire.ironwood.as_ref().expect("empty Ironwood"),
        IRONWOOD_V6_DOMAINS,
        true,
    );
    let orchard_auth_present = pool_auth(
        &orchard_raw,
        &orchard_wire.orchard,
        ORCHARD_V6_DOMAINS,
        true,
    );
    let ironwood_auth_present = pool_auth(
        &ironwood_raw,
        ironwood_wire.ironwood.as_ref().expect("present Ironwood"),
        IRONWOOD_V6_DOMAINS,
        true,
    );

    assert_eq!(orchard_wire.orchard.action_count, 1, "present Orchard component");
    assert_eq!(
        orchard_wire.ironwood.as_ref().expect("V6 Ironwood slot").action_count,
        0
    );
    assert_eq!(ironwood_wire.orchard.action_count, 0, "empty Orchard component");
    assert_eq!(
        ironwood_wire.ironwood.as_ref().expect("V6 Ironwood slot").action_count,
        1
    );
    assert_ne!(orchard_empty, ironwood_empty, "empty Orchard and Ironwood ID domains differ");
    assert_ne!(orchard_present, ironwood_present, "present Orchard and Ironwood ID domains differ");
    assert_ne!(
        orchard_auth_empty, ironwood_auth_empty,
        "empty Orchard and Ironwood authorization domains differ",
    );
    assert_ne!(
        orchard_auth_present, ironwood_auth_present,
        "present Orchard and Ironwood authorization domains differ",
    );

    assert_v6_anchor_is_authorizing_only(orchard_raw, Component::Orchard);
    assert_v6_anchor_is_authorizing_only(ironwood_raw, Component::Ironwood);
}

#[test]
fn nu63_digest_004_v5_anchors_remain_effecting() {
    assert_v5_anchor_remains_effecting(
        raw_sapling(pinned_sapling_bundle(true), DigestVersion::V5),
        Component::Sapling,
    );
    assert_v5_anchor_remains_effecting(raw_v5_orchard(), Component::Orchard);
}

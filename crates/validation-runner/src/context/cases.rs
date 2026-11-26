use super::{one_case, ContextCase};
use anyhow::{ensure, Result};
use std::collections::{BTreeMap, BTreeSet};
use validation_core::context_wire::{self, Outcome};

pub(super) fn fixed_cases(profile: &[u8; 32]) -> Result<Vec<ContextCase>> {
    let mut cases = vec![
        one_case(profile, "compact/fc", context_wire::COMPACT_SIZE, vec![0xfc])?,
        one_case(
            profile,
            "compact/u16",
            context_wire::COMPACT_SIZE,
            vec![0xfd, 0xfd, 0x00],
        )?,
        one_case(
            profile,
            "compact/noncanonical",
            context_wire::COMPACT_SIZE,
            vec![0xfd, 0xfc, 0x00],
        )?,
        one_case(
            profile,
            "compact/message-max",
            context_wire::COMPACT_SIZE,
            vec![0xfe, 0x00, 0x00, 0x20, 0x00],
        )?,
        one_case(
            profile,
            "compact/message-over",
            context_wire::COMPACT_SIZE,
            vec![0xfe, 0x01, 0x00, 0x20, 0x00],
        )?,
        one_case(
            profile,
            "compact/truncated",
            context_wire::COMPACT_SIZE,
            vec![0xff, 0, 0, 0],
        )?,
        one_case(
            profile,
            "compact64/full",
            context_wire::COMPACT_SIZE_64,
            vec![0xff, 0, 0, 0, 0, 1, 0, 0, 0],
        )?,
        one_case(
            profile,
            "compact64/noncanonical",
            context_wire::COMPACT_SIZE_64,
            vec![0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0],
        )?,
        one_case(
            profile,
            "amount/nonnegative-zero",
            context_wire::AMOUNT,
            amount(false, 0),
        )?,
        one_case(
            profile,
            "amount/signed-negative",
            context_wire::AMOUNT,
            amount(true, -1),
        )?,
        one_case(
            profile,
            "amount/nonnegative-negative",
            context_wire::AMOUNT,
            amount(false, -1),
        )?,
        one_case(
            profile,
            "amount/out-of-range",
            context_wire::AMOUNT,
            amount(false, 2_100_000_000_000_001),
        )?,
        one_case(
            profile,
            "arithmetic/signed-add",
            context_wire::ARITHMETIC,
            arithmetic(true, 0, 7, -3),
        )?,
        one_case(
            profile,
            "arithmetic/overflow",
            context_wire::ARITHMETIC,
            arithmetic(false, 0, 2_100_000_000_000_000, 1),
        )?,
        one_case(
            profile,
            "arithmetic/bad-operator",
            context_wire::ARITHMETIC,
            arithmetic(false, 2, 0, 0),
        )?,
        one_case(
            profile,
            "output/opaque-script",
            context_wire::TRANSPARENT_OUTPUT,
            transparent(1, &[0x51, 0xff, 0x00]),
        )?,
        one_case(
            profile,
            "output/p2sh-source",
            context_wire::TRANSPARENT_OUTPUT,
            hex::decode("4065675c0000000017a914c117756dcbe144a12a7c33a77cfa81aa5aeeb38187")?,
        )?,
        one_case(
            profile,
            "output/noncanonical-length",
            context_wire::TRANSPARENT_OUTPUT,
            {
                let mut payload = vec![0u8; 8];
                payload.extend([0xfd, 0x00, 0x00]);
                payload
            },
        )?,
        one_case(
            profile,
            "activation/mainnet-canopy",
            context_wire::ACTIVATION,
            activation(0, 1_046_400),
        )?,
        one_case(
            profile,
            "activation/testnet-nu7",
            context_wire::ACTIVATION,
            activation(1, 4_465_026),
        )?,
        one_case(
            profile,
            "activation/unsupported-network",
            context_wire::ACTIVATION,
            activation(9, 1_046_400),
        )?,
        one_case(
            profile,
            "activation/out-of-range-height",
            context_wire::ACTIVATION,
            activation(0, 2_147_483_648),
        )?,
        one_case(
            profile,
            "accounting/pre-nu6-underclaim",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 1_046_400,
                fees: 1,
                subsidy: 0,
                deferred: 0,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
        )?,
        one_case(
            profile,
            "accounting/nu6-underclaim",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 2_726_400,
                fees: 1,
                subsidy: 0,
                deferred: 0,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
        )?,
        one_case(
            profile,
            "accounting/ironwood",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 3_428_143,
                fees: 0,
                subsidy: 0,
                deferred: 0,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 1,
            }),
        )?,
        one_case(
            profile,
            "timing/strict-height-lock",
            context_wire::TIMING,
            timing(TimingView {
                mode: 0,
                network: 0,
                flags: 0b010,
                height: 100,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 100,
                expiry: 0,
                sequences: &[0],
            }),
        )?,
        one_case(
            profile,
            "timing/missing-time",
            context_wire::TIMING,
            timing(TimingView {
                mode: 0,
                network: 0,
                flags: 0,
                height: 0,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 500_000_000,
                expiry: 0,
                sequences: &[0],
            }),
        )?,
        one_case(
            profile,
            "timing/expired",
            context_wire::TIMING,
            timing(TimingView {
                mode: 2,
                network: 0,
                flags: 0b010,
                height: 100,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 99,
                sequences: &[0],
            }),
        )?,
        one_case(
            profile,
            "timing/unsupported-mode",
            context_wire::TIMING,
            timing(TimingView {
                mode: 9,
                network: 0,
                flags: 0,
                height: 0,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 0,
                sequences: &[],
            }),
        )?,
    ];
    cases.extend([
        one_case(
            profile,
            "extra/amount/signed-max-money",
            context_wire::AMOUNT,
            amount(true, 2_100_000_000_000_000),
        )?,
        one_case(
            profile,
            "extra/amount/signed-min-money",
            context_wire::AMOUNT,
            amount(true, -2_100_000_000_000_000),
        )?,
        one_case(
            profile,
            "extra/amount/signed-over-money",
            context_wire::AMOUNT,
            amount(true, 2_100_000_000_000_001),
        )?,
        one_case(
            profile,
            "extra/amount/signed-under-money",
            context_wire::AMOUNT,
            amount(true, -2_100_000_000_000_001),
        )?,
        one_case(
            profile,
            "extra/amount/i64-min",
            context_wire::AMOUNT,
            amount(true, i64::MIN),
        )?,
        one_case(
            profile,
            "extra/amount/i64-max",
            context_wire::AMOUNT,
            amount(true, i64::MAX),
        )?,
        one_case(
            profile,
            "extra/arithmetic/intermediate-overflow-cancellation",
            context_wire::ARITHMETIC,
            arithmetic(true, 0, 2_100_000_000_000_000, 1),
        )?,
        one_case(
            profile,
            "extra/accounting/deferred-positive",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 2_726_400,
                fees: 0,
                subsidy: 0,
                deferred: 1,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
        )?,
        one_case(
            profile,
            "extra/accounting/deferred-negative",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 2_726_400,
                fees: 0,
                subsidy: 0,
                deferred: -1,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
        )?,
        one_case(
            profile,
            "extra/accounting/nu7-rounding",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 3_543_405,
                fees: 7,
                subsidy: 0,
                deferred: 0,
                outputs: &[0],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
        )?,
        one_case(
            profile,
            "extra/timing/expiry-max",
            context_wire::TIMING,
            timing(TimingView {
                mode: 2,
                network: 0,
                flags: 0b010,
                height: 499_999_999,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 499_999_999,
                sequences: &[0],
            }),
        )?,
        one_case(
            profile,
            "extra/timing/expiry-highbit",
            context_wire::TIMING,
            timing(TimingView {
                mode: 2,
                network: 0,
                flags: 0b010,
                height: 100,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 0x8000_0000,
                sequences: &[0],
            }),
        )?,
    ]);
    const M: i64 = 2_100_000_000_000_000;
    for (name, height, fees, subsidy, deferred, outputs, sapling, orchard, ironwood, expected) in [
        (
            "sapling-cancellation-overflow",
            2_726_400,
            0,
            M,
            0,
            vec![M],
            -1,
            1,
            0,
            Outcome::Reject,
        ),
        (
            "transparent-prefix-cancellation",
            2_726_400,
            0,
            M,
            0,
            vec![M, 1],
            0,
            0,
            1,
            Outcome::Reject,
        ),
        (
            "signed-underflow-cancellation",
            1_046_400,
            0,
            0,
            1,
            vec![0],
            M,
            0,
            1,
            Outcome::Reject,
        ),
        (
            "deferred-contribution-balanced",
            2_726_400,
            0,
            10,
            2,
            vec![8],
            0,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "deferred-disbursement-balanced",
            2_726_400,
            0,
            10,
            -2,
            vec![12],
            0,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "negative-total-pre-nu6",
            1_046_400,
            0,
            0,
            0,
            vec![0],
            1,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "negative-total-nu6",
            2_726_400,
            0,
            0,
            0,
            vec![0],
            1,
            0,
            0,
            Outcome::Reject,
        ),
        (
            "nu7-aggregate-fees-exact",
            3_543_405,
            1001,
            0,
            0,
            vec![401],
            0,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "nu7-aggregate-fees-underclaim",
            3_543_405,
            1001,
            0,
            0,
            vec![400],
            0,
            0,
            0,
            Outcome::Reject,
        ),
        (
            "nu7-aggregate-fees-overclaim",
            3_543_405,
            1001,
            0,
            0,
            vec![402],
            0,
            0,
            0,
            Outcome::Reject,
        ),
        (
            "nu7-maximum-gross-fees",
            3_543_405,
            M,
            0,
            0,
            vec![M * 2 / 5],
            0,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "sapling-negative-payout",
            3_428_143,
            0,
            10,
            0,
            vec![9],
            -1,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "orchard-negative-payout",
            3_428_143,
            0,
            10,
            0,
            vec![9],
            0,
            -1,
            0,
            Outcome::Accept,
        ),
        (
            "ironwood-negative-payout",
            3_428_143,
            0,
            10,
            0,
            vec![9],
            0,
            0,
            -1,
            Outcome::Accept,
        ),
        (
            "sapling-positive-balance",
            3_428_143,
            0,
            10,
            0,
            vec![11],
            1,
            0,
            0,
            Outcome::Accept,
        ),
        (
            "orchard-positive-balance",
            3_428_143,
            0,
            10,
            0,
            vec![11],
            0,
            1,
            0,
            Outcome::Accept,
        ),
        (
            "ironwood-positive-balance",
            3_428_143,
            0,
            10,
            0,
            vec![11],
            0,
            0,
            1,
            Outcome::Accept,
        ),
    ] {
        let mut case = one_case(
            profile,
            format!("accounting/{name}"),
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height,
                fees,
                subsidy,
                deferred,
                outputs: &outputs,
                sapling,
                orchard,
                ironwood,
            }),
        )?;
        case.expected = Some(expected);
        cases.push(case);
    }
    let mut activation_queries = BTreeSet::from([(0, 1_046_400), (1, 4_465_026)]);
    for (network, heights) in [
        (
            0,
            [
                0u32, 1, 347500, 419200, 653600, 903000, 1046400, 1687104, 2726400, 3146400,
                3364600, 3428143, 3543405,
            ],
        ),
        (
            1,
            [
                0u32, 1, 207500, 280000, 584000, 903800, 1028500, 1842420, 2976000, 3536500,
                4052000, 4134000, 4465026,
            ],
        ),
    ] {
        for height in heights {
            for query in [height.checked_sub(1), Some(height), height.checked_add(1)]
                .into_iter()
                .flatten()
            {
                if activation_queries.insert((network, query)) {
                    let mut case = one_case(
                        profile,
                        format!("activation/boundary/{network}/{query}"),
                        context_wire::ACTIVATION,
                        activation(network, query),
                    )?;
                    case.expected = Some(Outcome::Accept);
                    cases.push(case);
                }
            }
        }
    }
    for (name, length, expected) in [
        (
            "output/opaque-script-over-10000",
            10_001usize,
            Outcome::Accept,
        ),
        ("output/opaque-script-max", 2_097_147usize, Outcome::Accept),
        (
            "output/opaque-script-over-max",
            2_097_148usize,
            Outcome::Reject,
        ),
    ] {
        let mut case = one_case(
            profile,
            name,
            context_wire::TRANSPARENT_OUTPUT,
            transparent(1, &vec![0xa5; length]),
        )?;
        case.expected = Some(expected);
        cases.push(case);
    }
    let mut truncated_script = 1i64.to_le_bytes().to_vec();
    truncated_script.extend(compact(2_097_147));
    truncated_script.extend(vec![0xa5; 2_097_146]);
    let mut case = one_case(
        profile,
        "output/opaque-script-max-truncated",
        context_wire::TRANSPARENT_OUTPUT,
        truncated_script,
    )?;
    case.expected = Some(Outcome::Reject);
    cases.push(case);
    append_raw_controls(profile, &mut cases)?;
    append_accounting_controls(profile, &mut cases)?;
    append_timing_controls(profile, &mut cases)?;
    append_r7_normalization_regressions(profile, &mut cases)?;
    ensure!(
        cases
            .iter()
            .filter(|case| case.name.starts_with("r7/"))
            .count()
            == 37,
        "R7 normalization inventory changed"
    );
    for case in &mut cases {
        case.expected = case.expected.or_else(|| expected_outcome(&case.name));
    }
    ensure!(
        cases.iter().filter(|case| case.expected.is_some()).count() >= 20,
        "fixed contextual controls require at least twenty independent expected-outcome assertions"
    );
    ensure!(
        cases
            .iter()
            .map(|case| case.name.as_str())
            .collect::<BTreeSet<_>>()
            .len()
            == cases.len(),
        "duplicate fixed contextual case name"
    );
    let mut raw_inputs = BTreeMap::new();
    for case in &cases {
        let previous = raw_inputs.insert(case.frame.as_slice(), case.name.as_str());
        ensure!(
            previous.is_none(),
            "duplicate contextual raw control input: {} and {previous:?}",
            case.name
        );
    }
    Ok(cases)
}

fn expected_outcome(name: &str) -> Option<Outcome> {
    // These are explicit source-reviewed vector expectations, never inferred
    // from a diagnostic substring or the candidate/reference answer.
    match name {
        "compact/fc"
        | "compact/u16"
        | "compact/message-max"
        | "compact64/full"
        | "amount/nonnegative-zero"
        | "amount/signed-negative"
        | "arithmetic/signed-add"
        | "output/opaque-script"
        | "output/p2sh-source"
        | "activation/mainnet-canopy"
        | "activation/testnet-nu7"
        | "accounting/pre-nu6-underclaim"
        | "extra/amount/signed-max-money"
        | "extra/amount/signed-min-money"
        | "extra/timing/expiry-max" => Some(Outcome::Accept),
        "compact/noncanonical"
        | "compact/message-over"
        | "compact/truncated"
        | "compact64/noncanonical"
        | "amount/nonnegative-negative"
        | "amount/out-of-range"
        | "arithmetic/overflow"
        | "arithmetic/bad-operator"
        | "output/noncanonical-length"
        | "activation/out-of-range-height"
        | "accounting/nu6-underclaim"
        | "accounting/ironwood"
        | "timing/strict-height-lock"
        | "timing/expired"
        | "extra/amount/signed-over-money"
        | "extra/amount/signed-under-money"
        | "extra/amount/i64-min"
        | "extra/amount/i64-max"
        | "extra/arithmetic/intermediate-overflow-cancellation"
        | "extra/accounting/deferred-positive"
        | "extra/accounting/deferred-negative"
        | "extra/accounting/nu7-rounding"
        | "extra/timing/expiry-highbit" => Some(Outcome::Reject),
        "activation/unsupported-network" | "timing/unsupported-mode" => Some(Outcome::Unsupported),
        "timing/missing-time" => Some(Outcome::IncompleteContext),
        _ => None,
    }
}

pub(super) fn amount(signed: bool, value: i64) -> Vec<u8> {
    let mut bytes = vec![u8::from(signed)];
    bytes.extend(value.to_le_bytes());
    bytes
}
fn arithmetic(signed: bool, operator: u8, lhs: i64, rhs: i64) -> Vec<u8> {
    let mut bytes = vec![u8::from(signed), operator];
    bytes.extend(lhs.to_le_bytes());
    bytes.extend(rhs.to_le_bytes());
    bytes
}
fn activation(network: u8, height: u32) -> Vec<u8> {
    let mut bytes = vec![network];
    bytes.extend(height.to_le_bytes());
    bytes
}
pub(super) fn transparent(value: i64, script: &[u8]) -> Vec<u8> {
    let mut bytes = value.to_le_bytes().to_vec();
    bytes.extend(compact(script.len() as u64));
    bytes.extend(script);
    bytes
}
fn compact(value: u64) -> Vec<u8> {
    if value <= 252 {
        vec![value as u8]
    } else if value <= u16::MAX as u64 {
        let mut b = vec![253];
        b.extend((value as u16).to_le_bytes());
        b
    } else if value <= u32::MAX as u64 {
        let mut b = vec![254];
        b.extend((value as u32).to_le_bytes());
        b
    } else {
        let mut b = vec![255];
        b.extend(value.to_le_bytes());
        b
    }
}
#[derive(Clone, Copy)]
struct AccountingProjection<'a> {
    network: u8,
    height: u32,
    fees: i64,
    subsidy: i64,
    deferred: i64,
    outputs: &'a [i64],
    sapling: i64,
    orchard: i64,
    ironwood: i64,
}

fn accounting(input: AccountingProjection<'_>) -> Vec<u8> {
    let AccountingProjection {
        network,
        height,
        fees,
        subsidy,
        deferred,
        outputs,
        sapling,
        orchard,
        ironwood,
    } = input;
    let mut b = vec![network];
    b.extend(height.to_le_bytes());
    for value in [fees, subsidy, deferred] {
        b.extend(value.to_le_bytes());
    }
    b.extend((outputs.len() as u32).to_le_bytes());
    for value in outputs {
        b.extend(value.to_le_bytes());
    }
    for value in [sapling, orchard, ironwood] {
        b.extend(value.to_le_bytes());
    }
    b
}
#[derive(Clone, Copy)]
struct TimingView<'a> {
    mode: u8,
    network: u8,
    flags: u8,
    height: u32,
    block_time: u32,
    version: u8,
    branch: u32,
    lock_time: u32,
    expiry: u32,
    sequences: &'a [u32],
}

fn timing(input: TimingView<'_>) -> Vec<u8> {
    let TimingView {
        mode,
        network,
        flags,
        height,
        block_time,
        version,
        branch,
        lock_time,
        expiry,
        sequences,
    } = input;
    let mut b = vec![mode, network, flags];
    b.extend(height.to_le_bytes());
    b.extend(block_time.to_le_bytes());
    b.push(version);
    b.extend(branch.to_le_bytes());
    b.extend(lock_time.to_le_bytes());
    b.extend(expiry.to_le_bytes());
    b.extend((sequences.len() as u32).to_le_bytes());
    for sequence in sequences {
        b.extend(sequence.to_le_bytes());
    }
    b
}

pub(super) fn generated_payload(tag: u32, state: u64) -> Vec<u8> {
    match tag {
        context_wire::COMPACT_SIZE => compact([0, 252, 253, 65_535, 65_536, 2_097_152][state as usize % 6]),
        context_wire::AMOUNT => amount(state & 1 != 0, (state as i64 % 2_000_000) - 1_000_000),
        context_wire::ARITHMETIC => arithmetic(
            state & 1 != 0,
            ((state >> 8) as u8) & 1,
            state as i64 % 1_000,
            (state >> 32) as i64 % 1_000,
        ),
        context_wire::TRANSPARENT_OUTPUT => transparent(
            (state % 10_000) as i64,
            &[(state >> 8) as u8, (state >> 16) as u8],
        ),
        context_wire::ACTIVATION => activation(
            (state as u8) & 1,
            [1_046_400, 1_687_104, 2_726_400, 3_428_143, 3_543_405][state as usize % 5],
        ),
        context_wire::ACCOUNTING => {
            let network = (state & 1) as u8;
            let fees = (state % 1_000) as i64;
            let claimable = fees - fees * 6 / 10;
            let claim = claimable + i64::from(state & 8 != 0);
            accounting(AccountingProjection {
                network,
                height: if network == 0 { 3_543_405 } else { 4_465_026 },
                fees,
                subsidy: 0,
                deferred: 0,
                outputs: &[claim],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            })
        }
        context_wire::TIMING => generated_timing(state),
        context_wire::COMPACT_SIZE_64 => compact(4_294_967_296 + state % 1_000),
        _ => Vec::new(),
    }
}

fn push_control(
    cases: &mut Vec<ContextCase>,
    profile: &[u8; 32],
    name: impl Into<String>,
    operation: u32,
    payload: Vec<u8>,
    expected: Outcome,
) -> Result<()> {
    let mut case = one_case(profile, name, operation, payload)?;
    case.expected = Some(expected);
    cases.push(case);
    Ok(())
}

fn append_raw_controls(profile: &[u8; 32], cases: &mut Vec<ContextCase>) -> Result<()> {
    for (name, operation, payload, expected) in [
        (
            "compact64/empty",
            context_wire::COMPACT_SIZE_64,
            vec![],
            Outcome::Reject,
        ),
        (
            "compact64/fd-short",
            context_wire::COMPACT_SIZE_64,
            vec![0xfd, 0xfd],
            Outcome::Reject,
        ),
        (
            "compact64/fe-short",
            context_wire::COMPACT_SIZE_64,
            vec![0xfe, 0, 0, 1],
            Outcome::Reject,
        ),
        (
            "compact64/ff-short",
            context_wire::COMPACT_SIZE_64,
            vec![0xff, 0, 0, 0, 0, 1, 0, 0],
            Outcome::Reject,
        ),
        (
            "compact64/u16-upper",
            context_wire::COMPACT_SIZE_64,
            vec![0xfd, 0xff, 0xff],
            Outcome::Accept,
        ),
        (
            "compact64/u32-lower",
            context_wire::COMPACT_SIZE_64,
            vec![0xfe, 0, 0, 1, 0],
            Outcome::Accept,
        ),
        (
            "compact64/u32-upper",
            context_wire::COMPACT_SIZE_64,
            vec![0xfe, 0xff, 0xff, 0xff, 0xff],
            Outcome::Accept,
        ),
        (
            "compact64/u64-max",
            context_wire::COMPACT_SIZE_64,
            vec![0xff; 9],
            Outcome::Accept,
        ),
        (
            "compact64/overlong-u32",
            context_wire::COMPACT_SIZE_64,
            vec![0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0],
            Outcome::Reject,
        ),
        (
            "compact64/prefix-remainder",
            context_wire::COMPACT_SIZE_64,
            vec![0xfd, 0xfd, 0, 0xa5],
            Outcome::Accept,
        ),
        (
            "compact/prefix-remainder",
            context_wire::COMPACT_SIZE,
            vec![0xfd, 0xfd, 0, 0xa5],
            Outcome::Accept,
        ),
        (
            "amount/short",
            context_wire::AMOUNT,
            vec![1, 0, 0, 0, 0, 0, 0, 0],
            Outcome::Reject,
        ),
        ("amount/trailing", context_wire::AMOUNT, vec![0; 10], Outcome::Reject),
        (
            "amount/unknown-constraint",
            context_wire::AMOUNT,
            vec![2, 0, 0, 0, 0, 0, 0, 0, 0],
            Outcome::Reject,
        ),
        (
            "output/negative-money",
            context_wire::TRANSPARENT_OUTPUT,
            transparent(-1, &[]),
            Outcome::Reject,
        ),
        (
            "output/prefix-remainder",
            context_wire::TRANSPARENT_OUTPUT,
            vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 0xa5],
            Outcome::Accept,
        ),
    ] {
        push_control(cases, profile, name, operation, payload, expected)?;
    }
    Ok(())
}

fn append_accounting_controls(profile: &[u8; 32], cases: &mut Vec<ContextCase>) -> Result<()> {
    let base = AccountingProjection {
        network: 0,
        height: 2_726_400,
        fees: 0,
        subsidy: 0,
        deferred: 0,
        outputs: &[],
        sapling: 0,
        orchard: 0,
        ironwood: 0,
    };
    for (name, input) in [
        ("negative-fees", AccountingProjection { fees: -1, ..base }),
        (
            "negative-subsidy",
            AccountingProjection {
                subsidy: -1,
                ..base
            },
        ),
        (
            "negative-output",
            AccountingProjection {
                outputs: &[-1],
                ..base
            },
        ),
        (
            "input-overflow",
            AccountingProjection {
                fees: 1,
                subsidy: 2_100_000_000_000_000,
                outputs: &[2_100_000_000_000_000],
                ..base
            },
        ),
    ] {
        push_control(
            cases,
            profile,
            format!("accounting/{name}"),
            context_wire::ACCOUNTING,
            accounting(input),
            Outcome::Reject,
        )?;
    }
    for (network, activation_height) in [(0, 2_726_400u32), (1, 2_976_000)] {
        for height in [
            activation_height - 1,
            activation_height,
            activation_height + 1,
        ] {
            for claim in [0, 1] {
                if network == 0 && height == activation_height && claim == 0 {
                    continue; // Already the independently reviewed accounting/nu6-underclaim vector.
                }
                let expected = if claim == 1 || height < activation_height {
                    Outcome::Accept
                } else {
                    Outcome::Reject
                };
                let input = AccountingProjection {
                    network,
                    height,
                    fees: 1,
                    outputs: &[claim],
                    ..base
                };
                push_control(
                    cases,
                    profile,
                    format!("accounting/nu6-boundary/{network}/{height}/{claim}"),
                    context_wire::ACCOUNTING,
                    accounting(input),
                    expected,
                )?;
            }
        }
    }
    for (network, activation_height) in [(0, 3_543_405u32), (1, 4_465_026)] {
        for height in [
            activation_height - 1,
            activation_height,
            activation_height + 1,
        ] {
            for claim in [401, 1001] {
                // The original independently reviewed exact NU7 case already covers this input.
                if network == 0 && height == activation_height && claim == 401 {
                    continue;
                }
                let expected = if (height < activation_height && claim == 1001)
                    || (height >= activation_height && claim == 401)
                {
                    Outcome::Accept
                } else {
                    Outcome::Reject
                };
                let input = AccountingProjection {
                    network,
                    height,
                    fees: 1001,
                    outputs: &[claim],
                    ..base
                };
                push_control(
                    cases,
                    profile,
                    format!("accounting/nu7-fee-boundary/{network}/{height}/{claim}"),
                    context_wire::ACCOUNTING,
                    accounting(input),
                    expected,
                )?;
            }
        }
    }
    Ok(())
}

struct VersionBoundary {
    heights: [u32; 2],
    before_branch: u32,
    branch: u32,
    before_versions: &'static [u8],
    versions: &'static [u8],
}

fn append_timing_controls(profile: &[u8; 32], cases: &mut Vec<ContextCase>) -> Result<()> {
    let height_lock = TimingView {
        mode: 0,
        network: 0,
        flags: 2,
        height: 100,
        block_time: 0,
        version: 4,
        branch: 0,
        lock_time: 100,
        expiry: 0,
        sequences: &[0],
    };
    let expiry = TimingView {
        mode: 1,
        flags: 3,
        height: 1_687_104,
        lock_time: 0,
        expiry: 1_687_104,
        ..height_lock
    };
    let ordinary_expiry = TimingView {
        mode: 2,
        lock_time: 0,
        expiry: 100,
        ..height_lock
    };
    for (name, input, expected) in [
        (
            "disabled-zero",
            TimingView {
                lock_time: 0,
                flags: 0,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "disabled-no-inputs",
            TimingView {
                flags: 0,
                sequences: &[],
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "disabled-all-final",
            TimingView {
                flags: 0,
                lock_time: 500_000_000,
                sequences: &[u32::MAX],
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "height-before",
            TimingView {
                height: 99,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "height-after",
            TimingView {
                height: 101,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "mixed-sequence-equal",
            TimingView {
                sequences: &[u32::MAX, 0],
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "mixed-sequence-after",
            TimingView {
                height: 101,
                sequences: &[u32::MAX, 0],
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "timestamp-before",
            TimingView {
                flags: 4,
                lock_time: 500_000_000,
                block_time: 499_999_999,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "timestamp-equal",
            TimingView {
                flags: 4,
                lock_time: 500_000_000,
                block_time: 500_000_000,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "timestamp-after",
            TimingView {
                flags: 4,
                lock_time: 500_000_000,
                block_time: 500_000_001,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "timestamp-height-only-context",
            TimingView {
                lock_time: 500_000_000,
                block_time: 500_000_001,
                ..height_lock
            },
            Outcome::IncompleteContext,
        ),
        (
            "height-time-only-context",
            TimingView {
                flags: 4,
                height: 101,
                ..height_lock
            },
            Outcome::IncompleteContext,
        ),
        (
            "height-threshold-minus-one",
            TimingView {
                lock_time: 499_999_999,
                height: 500_000_000,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "invalid-presence-flags",
            TimingView {
                flags: 8,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "supplied-height-high-bit",
            TimingView {
                height: 0x8000_0000,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "absent-height-is-not-invented",
            TimingView {
                flags: 0,
                height: 0x8000_0000,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "unknown-version",
            TimingView {
                flags: 0,
                version: 3,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Unsupported,
        ),
        (
            "unknown-v5-branch",
            TimingView {
                flags: 0,
                version: 5,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Reject,
        ),
        (
            "v4-does-not-embed-branch",
            TimingView {
                flags: 0,
                branch: u32::MAX,
                lock_time: 0,
                ..height_lock
            },
            Outcome::Accept,
        ),
        (
            "ordinary-expiry-disabled",
            TimingView {
                expiry: 0,
                ..ordinary_expiry
            },
            Outcome::Accept,
        ),
        (
            "ordinary-expiry-before",
            TimingView {
                height: 99,
                ..ordinary_expiry
            },
            Outcome::Accept,
        ),
        ("ordinary-expiry-equal", ordinary_expiry, Outcome::Accept),
        (
            "ordinary-expiry-over-cap",
            TimingView {
                expiry: 500_000_000,
                ..ordinary_expiry
            },
            Outcome::Reject,
        ),
        (
            "ordinary-expiry-missing-height",
            TimingView {
                flags: 0,
                ..ordinary_expiry
            },
            Outcome::IncompleteContext,
        ),
        (
            "coinbase-pre-nu5-zero",
            TimingView {
                height: 1_687_103,
                expiry: 0,
                ..expiry
            },
            Outcome::Accept,
        ),
        (
            "coinbase-pre-nu5-cap",
            TimingView {
                height: 1_687_103,
                expiry: 499_999_999,
                ..expiry
            },
            Outcome::Accept,
        ),
        (
            "coinbase-pre-nu5-over-cap",
            TimingView {
                height: 1_687_103,
                expiry: 500_000_000,
                ..expiry
            },
            Outcome::Reject,
        ),
        ("coinbase-nu5-equal", expiry, Outcome::Accept),
        (
            "coinbase-nu5-under",
            TimingView {
                expiry: 1_687_103,
                ..expiry
            },
            Outcome::Reject,
        ),
        (
            "coinbase-nu5-over",
            TimingView {
                expiry: 1_687_105,
                ..expiry
            },
            Outcome::Reject,
        ),
        (
            "coinbase-nu5-after-equal",
            TimingView {
                height: 1_687_105,
                expiry: 1_687_105,
                ..expiry
            },
            Outcome::Accept,
        ),
        (
            "coinbase-no-old-expiry-cap",
            TimingView {
                height: 500_000_000,
                expiry: 500_000_000,
                version: 6,
                branch: 0x7719_0ad9,
                ..expiry
            },
            Outcome::Accept,
        ),
        (
            "coinbase-missing-network",
            TimingView { flags: 2, ..expiry },
            Outcome::IncompleteContext,
        ),
        (
            "coinbase-missing-height",
            TimingView { flags: 1, ..expiry },
            Outcome::IncompleteContext,
        ),
        (
            "coinbase-unknown-network",
            TimingView {
                network: 2,
                ..expiry
            },
            Outcome::Unsupported,
        ),
        (
            "testnet-coinbase-before-nu5",
            TimingView {
                network: 1,
                height: 1_842_419,
                expiry: 0,
                ..expiry
            },
            Outcome::Accept,
        ),
        (
            "testnet-coinbase-nu5-zero",
            TimingView {
                network: 1,
                height: 1_842_420,
                expiry: 0,
                ..expiry
            },
            Outcome::Reject,
        ),
        (
            "testnet-coinbase-nu5-equal",
            TimingView {
                network: 1,
                height: 1_842_420,
                expiry: 1_842_420,
                ..expiry
            },
            Outcome::Accept,
        ),
    ] {
        push_control(
            cases,
            profile,
            format!("timing/{name}"),
            context_wire::TIMING,
            timing(input),
            expected,
        )?;
    }
    for boundary in [
        VersionBoundary {
            heights: [1_046_400, 1_028_500],
            before_branch: 0xf5b9_230b,
            branch: 0xe9ff_75a6,
            before_versions: &[],
            versions: &[4],
        },
        VersionBoundary {
            heights: [1_687_104, 1_842_420],
            before_branch: 0xe9ff_75a6,
            branch: 0xc2d6_d0b4,
            before_versions: &[4],
            versions: &[4, 5],
        },
        VersionBoundary {
            heights: [2_726_400, 2_976_000],
            before_branch: 0xc2d6_d0b4,
            branch: 0xc8e7_1055,
            before_versions: &[4, 5],
            versions: &[4, 5],
        },
        VersionBoundary {
            heights: [3_146_400, 3_536_500],
            before_branch: 0xc8e7_1055,
            branch: 0x4dec_4df0,
            before_versions: &[4, 5],
            versions: &[4, 5],
        },
        VersionBoundary {
            heights: [3_364_600, 4_052_000],
            before_branch: 0x4dec_4df0,
            branch: 0x5437_f330,
            before_versions: &[4, 5],
            versions: &[4, 5],
        },
        VersionBoundary {
            heights: [3_428_143, 4_134_000],
            before_branch: 0x5437_f330,
            branch: 0x37a5_165b,
            before_versions: &[4, 5],
            versions: &[4, 5, 6],
        },
        VersionBoundary {
            heights: [3_543_405, 4_465_026],
            before_branch: 0x37a5_165b,
            branch: 0x7719_0ad9,
            before_versions: &[4, 5, 6],
            versions: &[5, 6],
        },
    ] {
        for (network, activation_height) in boundary.heights.into_iter().enumerate() {
            for height in [
                activation_height - 1,
                activation_height,
                activation_height + 1,
            ] {
                let before = height < activation_height;
                let versions = if before {
                    boundary.before_versions
                } else {
                    boundary.versions
                };
                let branch = if before {
                    boundary.before_branch
                } else {
                    boundary.branch
                };
                for version in [4, 5, 6] {
                    let expected = if versions.is_empty() {
                        Outcome::Unsupported
                    } else if versions.contains(&version) {
                        Outcome::Accept
                    } else {
                        Outcome::Reject
                    };
                    let input = TimingView {
                        mode: 3,
                        network: network as u8,
                        flags: 3,
                        height,
                        version,
                        branch,
                        lock_time: 0,
                        ..height_lock
                    };
                    push_control(
                        cases,
                        profile,
                        format!("timing/version-boundary/{network}/{height}/v{version}"),
                        context_wire::TIMING,
                        timing(input),
                        expected,
                    )?;
                }
            }
            if boundary.versions.contains(&5) {
                let input = TimingView {
                    mode: 3,
                    network: network as u8,
                    flags: 3,
                    height: activation_height,
                    version: 5,
                    branch: boundary.before_branch,
                    lock_time: 0,
                    ..height_lock
                };
                push_control(
                    cases,
                    profile,
                    format!("timing/old-branch/{network}/{activation_height}"),
                    context_wire::TIMING,
                    timing(input),
                    Outcome::Reject,
                )?;
            }
        }
    }
    Ok(())
}
fn append_r7_normalization_regressions(profile: &[u8; 32], cases: &mut Vec<ContextCase>) -> Result<()> {
    // Concrete review witnesses. Their outcomes are deliberately asserted here,
    // rather than inferred from either worker's response.
    for (name, operation, payload, expected) in [
        (
            "r7/timing/coinbase-unsupported-network-missing-height",
            context_wire::TIMING,
            timing(TimingView {
                mode: 1,
                network: 2,
                flags: 1,
                height: 0,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 0,
                sequences: &[],
            }),
            Outcome::Unsupported,
        ),
        (
            "r7/timing/modern-unsupported-network-missing-height",
            context_wire::TIMING,
            timing(TimingView {
                mode: 3,
                network: 2,
                flags: 1,
                height: 0,
                block_time: 0,
                version: 4,
                branch: 0,
                lock_time: 0,
                expiry: 0,
                sequences: &[],
            }),
            Outcome::Unsupported,
        ),
        (
            "r7/activation/unsupported-network-invalid-height",
            context_wire::ACTIVATION,
            activation(2, 0x8000_0000),
            Outcome::Reject,
        ),
        (
            "r7/accounting/unsupported-network-invalid-amount",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 2,
                height: 2_726_400,
                fees: -1,
                subsidy: 0,
                deferred: 0,
                outputs: &[],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
            Outcome::Unsupported,
        ),
        (
            "r7/accounting/pre-canopy-invalid-amount",
            context_wire::ACCOUNTING,
            accounting(AccountingProjection {
                network: 0,
                height: 1,
                fees: -1,
                subsidy: 0,
                deferred: 0,
                outputs: &[],
                sapling: 0,
                orchard: 0,
                ironwood: 0,
            }),
            Outcome::Unsupported,
        ),
    ] {
        push_control(cases, profile, name, operation, payload, expected)?;
    }

    // Full binary Cartesian matrices over the operation-specific axes. Timing
    // has explicit context but no amount projection; accounting has the amount
    // projection but no omitted-context encoding. Together they cover every
    // requested pairwise combination while retaining fixed expected outcomes.
    for network in [0u8, 2] {
        for height_supplied in [false, true] {
            for height_valid in [false, true] {
                for canopy_or_later in [false, true] {
                    let height = if !height_valid {
                        0x8000_0000
                    } else if canopy_or_later {
                        3_428_143
                    } else {
                        1
                    };
                    let expected = if height_supplied && !height_valid {
                        Outcome::Reject
                    } else if network == 2 {
                        Outcome::Unsupported
                    } else if !height_supplied {
                        Outcome::IncompleteContext
                    } else if !canopy_or_later {
                        Outcome::Unsupported
                    } else {
                        Outcome::Accept
                    };
                    push_control(
                        cases,
                        profile,
                        format!(
                            "r7/matrix/timing/network-{network}/height-present-{height_supplied}/height-valid-{height_valid}/canopy-{canopy_or_later}"
                        ),
                        context_wire::TIMING,
                        timing(TimingView {
                            mode: 3,
                            network,
                            flags: if height_supplied { 3 } else { 1 },
                            height,
                            block_time: if !height_valid && canopy_or_later { 1 } else { 0 },
                            version: 4,
                            branch: 0,
                            lock_time: 0,
                            expiry: 0,
                            sequences: &[],
                        }),
                        expected,
                    )?;
                }
            }
        }
    }
    for network in [0u8, 2] {
        for height_valid in [false, true] {
            for canopy_or_later in [false, true] {
                for amount_valid in [false, true] {
                    let height = if !height_valid {
                        0x8000_0000
                    } else if canopy_or_later {
                        3_428_143
                    } else {
                        2
                    };
                    let expected = if network == 2 {
                        Outcome::Unsupported
                    } else if !height_valid {
                        Outcome::Reject
                    } else if !canopy_or_later {
                        Outcome::Unsupported
                    } else if !amount_valid {
                        Outcome::Reject
                    } else {
                        Outcome::Accept
                    };
                    push_control(
                        cases,
                        profile,
                        format!(
                            "r7/matrix/accounting/network-{network}/height-valid-{height_valid}/canopy-{canopy_or_later}/amount-valid-{amount_valid}"
                        ),
                        context_wire::ACCOUNTING,
                        accounting(AccountingProjection {
                            network,
                            height,
                            fees: if amount_valid { 0 } else { -1 },
                            subsidy: 0,
                            deferred: if !height_valid && canopy_or_later { 1 } else { 0 },
                            outputs: &[],
                            sapling: 0,
                            orchard: 0,
                            ironwood: 0,
                        }),
                        expected,
                    )?;
                }
            }
        }
    }
    Ok(())
}

fn generated_timing(state: u64) -> Vec<u8> {
    let mode = (state % 4) as u8;
    let network = ((state >> 8) & 1) as u8;
    let height = 100 + state as u32 % 100;
    let base = TimingView {
        mode,
        network,
        flags: 2,
        height,
        block_time: 0,
        version: 4,
        branch: 0,
        lock_time: 0,
        expiry: 0,
        sequences: &[0],
    };
    let input = match mode {
        0 => TimingView {
            lock_time: height - u32::from(state & 16 != 0),
            ..base
        },
        1 => {
            let height = if network == 0 { 1_687_104 } else { 1_842_420 } + state as u32 % 10;
            TimingView {
                flags: 3,
                height,
                expiry: if state & 16 == 0 { height } else { height + 1 },
                ..base
            }
        }
        2 => TimingView {
            expiry: if state & 16 == 0 { 0 } else { height - 1 },
            ..base
        },
        _ => TimingView {
            flags: 3,
            height: if network == 0 { 3_428_143 } else { 4_134_000 },
            version: 4 + ((state >> 16) % 3) as u8,
            branch: if state & 16 == 0 {
                0x37a5_165b
            } else {
                0xc2d6_d0b4
            },
            ..base
        },
    };
    timing(input)
}

//! `historical-canopy-reference --note-tree-lines` consumes LF-terminated JSON
//! batches (1–16 requests, 16 KiB per line) and flushes one JSON reply array per
//! batch. Any refusal ends the process with exit 2 and no response for that line;
//! only a mathematical Sinsemilla exception is reported as a null result.
//!
//! `historical-canopy-reference --observe-note-tree` reads one JSON object
//! through EOF (128 KiB): `{"leaves":[], "parentFrontier":"00", "compareTree":true}`.
//! Leaves are raw little-endian Pallas encodings (at most 1024 leaves).
//! The optional parent is canonical `write_frontier_v1` hex, defaulting to empty.
//! The optional flag also runs Zebra's `NoteCommitmentTree` and compares its
//! root, count, position and canonical frontier against the SDK `Frontier`.
//! The result fields are `count`, `position` (null when empty), `root` (numeric
//! big-endian hex) and `frontier` (canonical v1 hex). Malformed input, a full tree
//! refusal, or a comparison mismatch exits with distinct stderr diagnostics.

use std::{
    ffi::OsString,
    io::{self, BufRead, Read, Write},
};

use ff::PrimeField;
use incrementalmerkletree::{frontier::Frontier, Hashable, Level};
use serde::{Deserialize, Serialize};
use serde_json::{json, value::RawValue};
use sinsemilla::HashDomain;
use zcash_primitives::merkle_tree::{read_frontier_v1, write_frontier_v1};
use zebra_chain::orchard::tree::{
    legacy::LegacyFrontier, Node, NoteCommitmentTree, NoteCommitmentUpdate,
};

use super::{nu5_primitives::{orchard_frontier_bytes, parse_sapling_frontier, write_sapling_frontier}, write_frame};

const DOMAIN: &str = "z.cash:Orchard-MerkleCRH";
const MAX_BATCH: usize = 16;
const MAX_LINE_BYTES: usize = 16 * 1024;
const MAX_OBSERVATION_BYTES: usize = 128 * 1024;
const MAX_LEAVES: usize = 1024;
// Optional tag, u64 position, leaf, right-leaf tag, one-byte vector
// length, and at most 32 siblings (including the optional right leaf).
const MAX_FRONTIER_BYTES: usize = 1 + 8 + 32 + 1 + 1 + 32 * 32;
// Two option-tagged leaves, one CompactSize byte, and 31 tagged parents.
const MAX_SAPLING_FRONTIER_BYTES: usize = 2 * 33 + 1 + 31 * 33;

type NoteFrontier = Frontier<Node, 32>;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CompressionRequest {
    // These are association fields, required and range-checked by deserialization.
    #[serde(rename = "job")]
    _job: u64,
    #[serde(rename = "round")]
    _round: u32,
    candidate: String,
    parent: String,
    raw_sha256: String,
    pool: String,
    phase: String,
    position: u32,
    level: u8,
    left: String,
    right: String,
    domain: String,
    message: String,
}

struct CompressionReply<'a> {
    request: &'a RawValue,
    result: Option<[u8; 32]>,
}

// The caller accounts for this exact compact envelope and for each borrowed
// member separately, including commas and LF. RawValue has already passed
// the request grammar; copying it keeps the original association fields.
fn write_compression_reply(
    output: &mut impl Write,
    rows: &[CompressionReply<'_>],
) -> io::Result<()> {
    output.write_all(b"[")?;
    for (index, row) in rows.iter().enumerate() {
        if index != 0 {
            output.write_all(b",")?;
        }
        output.write_all(b"{\"request\":")?;
        output.write_all(row.request.get().as_bytes())?;
        output.write_all(b",\"result\":")?;
        if let Some(node) = row.result {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut quoted = [b'"'; 66];
            for (byte, digits) in node.into_iter().zip(quoted[1..65].chunks_exact_mut(2)) {
                digits[0] = HEX[usize::from(byte >> 4)];
                digits[1] = HEX[usize::from(byte & 15)];
            }
            output.write_all(&quoted)?;
        } else {
            output.write_all(b"null")?;
        }
        output.write_all(b"}")?;
    }
    output.write_all(b"]\n")?;
    output.flush()
}

pub(super) fn run_lines(arguments: &[OsString]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err("--note-tree-lines takes no additional arguments".into());
    }
    let hash = HashDomain::new(DOMAIN);
    serve_compression("note-tree", |line| compress_batch(&hash, line))
}

pub(super) fn run_sapling_lines(arguments: &[OsString]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err("--sapling-tree-lines takes no additional arguments".into());
    }
    serve_compression("sapling-tree", compress_sapling_batch)
}

fn serve_compression(
    label: &str,
    compress: impl for<'a> Fn(&'a [u8]) -> Result<Vec<CompressionReply<'a>>, String>,
) -> Result<(), String> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut line = Vec::new();
    loop {
        line.clear();
        let len = (&mut input).take((MAX_LINE_BYTES + 1) as u64)
            .read_until(b'\n', &mut line)
            .map_err(|error| format!("reading {label} request frame: {error}"))?;
        if len == 0 { return Ok(()); }
        if len > MAX_LINE_BYTES || line.last() != Some(&b'\n') {
            return Err(format!("{label} framing refusal: oversized or unterminated line"));
        }
        let reply = compress(&line).map_err(|error| format!("{label} request refusal: {error}"))?;
        write_compression_reply(&mut output, &reply)
            .map_err(|error| format!("writing {label} reply frame: {error}"))?;
    }
}

fn requests(line: &[u8]) -> Result<Vec<&RawValue>, String> {
    let requests: Vec<&RawValue> = serde_json::from_slice(line)
        .map_err(|error| format!("invalid request array: {error}"))?;
    if !(1..=MAX_BATCH).contains(&requests.len()) {
        return Err(format!("expected 1..={MAX_BATCH} compression requests"));
    }
    Ok(requests)
}

fn compress_sapling_batch(line: &[u8]) -> Result<Vec<CompressionReply<'_>>, String> {
    requests(line)?.into_iter().enumerate().map(|(index, request)| {
        let (level, left, right) = checked_sapling_message(request)
            .map_err(|error| format!("request {index}: {error}"))?;
        let node = sapling_crypto::Node::combine(Level::from(level), &left, &right);
        Ok(CompressionReply { request, result: Some(node.to_bytes()) })
    }).collect()
}

fn checked_sapling_message(raw: &RawValue) -> Result<(u8, sapling_crypto::Node, sapling_crypto::Node), String> {
    let request: CompressionRequest = parse_object(raw.get().as_bytes())?;
    for (field, text) in [("candidate", &request.candidate), ("parent", &request.parent),
        ("rawSha256", &request.raw_sha256)] {
        decode_fixed::<32>(field, text)?;
    }
    if request.pool != "sapling" || request.domain != "Zcash_PH" {
        return Err("unexpected Sapling pool or domain".into());
    }
    if !matches!(request.phase.as_str(), "empty" | "parent" | "append" | "next")
        || (request.phase == "empty" && request.position != 0) || request.level >= 32 {
        return Err("invalid Sapling phase, position or level".into());
    }
    let decode = |field, text: &str| -> Result<sapling_crypto::Node, String> {
        Option::from(sapling_crypto::Node::from_bytes(decode_fixed::<32>(field, text)?))
            .ok_or_else(|| format!("{field}: noncanonical Sapling node"))
    };
    let left = decode("left", &request.left)?;
    let right = decode("right", &request.right)?;
    let message = decode_fixed::<65>("message", &request.message)?;
    if message[64] & 0xf0 != 0
        || (0..6).any(|i| bit(&message, i) != bit(&[request.level], i))
        || (0..255).any(|i| bit(&message, 6 + i) != bit(&left.to_bytes(), i))
        || (0..255).any(|i| bit(&message, 261 + i) != bit(&right.to_bytes(), i)) {
        return Err("message does not encode the supplied Sapling level and ordered children".into());
    }
    Ok((request.level, left, right))
}

fn compress_batch<'a>(hash: &HashDomain, line: &'a [u8]) -> Result<Vec<CompressionReply<'a>>, String> {
    requests(line)?.into_iter().enumerate().map(|(index, request)| {
        let message = checked_message(request)
            .map_err(|error| format!("request {index}: {error}"))?;
        Ok(CompressionReply { request, result: compress(hash, &message) })
    }).collect()
}

fn checked_message(raw: &RawValue) -> Result<[u8; 65], String> {
    let request: CompressionRequest = parse_object(raw.get().as_bytes())
        .map_err(|error| format!("invalid request object: {error}"))?;
    for (field, text) in [
        ("candidate", &request.candidate),
        ("parent", &request.parent),
        ("rawSha256", &request.raw_sha256),
    ] {
        if text.len() != 64 || !is_lower_hex(text) {
            return Err(format!("{field} must be 64 lowercase hex characters"));
        }
    }
    if !matches!(request.pool.as_str(), "shared" | "orchard" | "ironwood") {
        return Err("unknown pool".into());
    }
    if !matches!(request.phase.as_str(), "empty" | "parent" | "append" | "next") {
        return Err("unknown phase".into());
    }
    if request.pool == "shared" && request.phase != "empty" {
        return Err("shared pool requires empty phase".into());
    }
    if request.phase == "empty" && request.position != 0 {
        return Err("empty phase requires position 0".into());
    }
    if request.level >= 32 {
        return Err("level must be in 0..32".into());
    }
    if request.domain != DOMAIN {
        return Err("unexpected Sinsemilla domain".into());
    }
    let left = decode_node("left", &request.left)?.to_repr();
    let right = decode_node("right", &request.right)?.to_repr();
    let message = decode_fixed::<65>("message", &request.message)?;
    if (0..10).any(|i| bit(&message, i) != bit(&[request.level, 0], i))
        || (0..255).any(|i| bit(&message, 10 + i) != bit(&left, i))
        || (0..255).any(|i| bit(&message, 265 + i) != bit(&right, i))
    {
        return Err("message does not encode the supplied level and ordered children".into());
    }
    Ok(message)
}

fn bit(bytes: &[u8], index: usize) -> bool {
    bytes[index / 8] >> (index % 8) & 1 != 0
}

fn compress(hash: &HashDomain, message: &[u8; 65]) -> Option<[u8; 32]> {
    Option::<NoteCommitmentUpdate>::from(hash.hash((0..520).map(|i| bit(message, i))))
        .map(|node| Node::from(node).to_repr())
}

fn is_lower_hex(text: &str) -> bool {
    text.bytes().all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

fn decode_fixed<const N: usize>(field: &str, text: &str) -> Result<[u8; N], String> {
    if text.len() != N * 2 || !is_lower_hex(text) {
        return Err(format!("{field} must be {N} bytes of lowercase hex"));
    }
    let mut bytes = [0; N];
    hex::decode_to_slice(text, &mut bytes).map_err(|error| format!("decoding {field}: {error}"))?;
    Ok(bytes)
}

fn decode_node(field: &str, text: &str) -> Result<Node, String> {
    Node::try_from(decode_fixed::<32>(field, text)?)
        .map_err(|error| format!("{field}: {error}"))
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ObservationRequest {
    leaves: Vec<String>,
    parent_frontier: Option<String>,
    #[serde(default)]
    compare_tree: bool,
}

#[derive(Serialize)]
struct Observation {
    count: u64,
    position: Option<u64>,
    root: String,
    frontier: String,
}

pub(super) fn run_observation(arguments: &[OsString]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err("--observe-note-tree takes no additional arguments".into());
    }
    let mut input = Vec::new();
    io::stdin().lock().take((MAX_OBSERVATION_BYTES + 1) as u64).read_to_end(&mut input)
        .map_err(|error| format!("reading note-tree observation: {error}"))?;
    if input.len() > MAX_OBSERVATION_BYTES {
        return Err("note-tree observation exceeds input bound".into());
    }
    let request = parse_object(&input)
        .map_err(|error| format!("malformed note-tree observation: {error}"))?;
    write_frame(&mut io::stdout().lock(), observe(request)?)
}

pub(super) fn run_sapling_observation(arguments: &[OsString]) -> Result<(), String> {
    if !arguments.is_empty() { return Err("--observe-sapling-tree takes no additional arguments".into()); }
    let mut input = Vec::new();
    io::stdin().lock().take((MAX_OBSERVATION_BYTES + 1) as u64)
        .read_to_end(&mut input).map_err(|e| e.to_string())?;
    if input.len() > MAX_OBSERVATION_BYTES { return Err("Sapling observation exceeds input bound".into()); }
    let request: ObservationRequest = parse_object(&input)?;
    write_frame(&mut io::stdout().lock(), observe_sapling(request)?)
}

fn observe_sapling(request: ObservationRequest) -> Result<Observation, String> {
    if request.leaves.len() > MAX_LEAVES { return Err("Sapling observation exceeds leaf bound".into()); }
    let mut frontier = match request.parent_frontier {
        None => Frontier::empty(),
        Some(text) => {
            if text.is_empty() || text.len() > 2 * MAX_SAPLING_FRONTIER_BYTES || !is_lower_hex(&text) {
                return Err("malformed parentFrontier".into());
            }
            parse_sapling_frontier(&text)?
        }
    };
    let mut zebra: Option<zebra_chain::sapling::tree::NoteCommitmentTree> = if request.compare_tree {
        use zebra_chain::sapling::tree::legacy::LegacyFrontier;
        Some(serde_json::from_value(json!({
            "inner": LegacyFrontier::from(frontier.clone()), "cached_root": null
        })).map_err(|e| format!("constructing Zebra Sapling comparison tree: {e}"))?)
    } else { None };
    for (index, text) in request.leaves.into_iter().enumerate() {
        let bytes = decode_fixed::<32>("leaf", &text)?;
        let leaf = Option::from(sapling_crypto::note::ExtractedNoteCommitment::from_bytes(&bytes))
            .ok_or_else(|| format!("malformed leaf {index}: noncanonical Sapling node"))?;
        let appended = frontier.append(sapling_crypto::Node::from_cmu(&leaf));
        if let Some(tree) = zebra.as_mut() {
            if tree.append(leaf).is_ok() != appended { return Err("Zebra Sapling append mismatch".into()); }
        }
        if !appended { return Err(format!("Sapling capacity refusal at leaf {index}")); }
    }
    let count = frontier.tree_size();
    let position = frontier.value().map(|tip| u64::from(tip.position()));
    let mut root = frontier.root().to_bytes();
    let bytes = write_sapling_frontier(&frontier)?;
    if let Some(tree) = zebra {
        let zebra_root: [u8; 32] = tree.root().into();
        if tree.count() != count || tree.position() != position || zebra_root != root {
            return Err("Zebra Sapling observation comparison mismatch".into());
        }
        let legacy: zebra_chain::sapling::tree::legacy::LegacyNoteCommitmentTree = tree.into();
        let zebra_frontier: Frontier<sapling_crypto::Node, 32> = legacy.inner.into();
        if write_sapling_frontier(&zebra_frontier)? != bytes {
            return Err("Zebra Sapling frontier comparison mismatch".into());
        }
    }
    root.reverse();
    Ok(Observation { count, position, root: hex::encode(root), frontier: hex::encode(bytes) })
}

fn parse_object<'a, T: Deserialize<'a>>(bytes: &'a [u8]) -> Result<T, String> {
    // Serde's derived struct visitor also accepts positional arrays; neither
    // wire protocol allows that representation.
    if bytes.iter().copied().find(|byte| !byte.is_ascii_whitespace()) != Some(b'{') {
        return Err("expected JSON object".into());
    }
    serde_json::from_slice(bytes).map_err(|error| error.to_string())
}

fn read_parent(text: &str) -> Result<NoteFrontier, String> {
    if text.is_empty() || text.len() > 2 * MAX_FRONTIER_BYTES || !is_lower_hex(text) {
        return Err("expected bounded nonempty lowercase hex".into());
    }
    let bytes = hex::decode(text).map_err(|error| error.to_string())?;
    let mut unread = bytes.as_slice();
    let frontier = read_frontier_v1(&mut unread).map_err(|error| error.to_string())?;
    if !unread.is_empty() || frontier_bytes(&frontier)? != bytes {
        return Err("noncanonical write_frontier_v1 encoding".into());
    }
    Ok(frontier)
}

fn frontier_bytes(frontier: &NoteFrontier) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    write_frontier_v1(&mut bytes, frontier)
        .map_err(|error| format!("writing write_frontier_v1: {error}"))?;
    Ok(bytes)
}

fn observe(request: ObservationRequest) -> Result<Observation, String> {
    if request.leaves.len() > MAX_LEAVES {
        return Err(format!("note-tree observation exceeds {MAX_LEAVES} leaves"));
    }
    let mut frontier = match request.parent_frontier {
        None => NoteFrontier::empty(),
        Some(text) => read_parent(&text)
            .map_err(|error| format!("malformed parentFrontier: {error}"))?,
    };
    let mut zebra: Option<NoteCommitmentTree> = if request.compare_tree {
        // Zebra exposes its legacy frontier conversion, but not a tree constructor
        // that takes a Frontier. Use its own serde schema with no cached root.
        Some(serde_json::from_value(json!({
            "inner": LegacyFrontier::from(frontier.clone()),
            "cached_root": null,
        })).map_err(|error| format!("constructing Zebra comparison tree: {error}"))?)
    } else {
        None
    };
    for (index, text) in request.leaves.into_iter().enumerate() {
        let bytes = decode_fixed::<32>("leaf", &text)
            .map_err(|error| format!("malformed leaf {index}: {error}"))?;
        let leaf = Option::<NoteCommitmentUpdate>::from(NoteCommitmentUpdate::from_repr(bytes))
            .ok_or_else(|| format!("malformed leaf {index}: noncanonical Pallas encoding"))?;
        let appended = frontier.append(Node::from(leaf));
        if let Some(tree) = zebra.as_mut() {
            if tree.append(leaf).is_ok() != appended {
                return Err(format!("Zebra append comparison mismatch at leaf {index}"));
            }
        }
        if !appended {
            return Err(format!("note-tree capacity refusal at leaf {index}"));
        }
    }
    let count = frontier.tree_size();
    let position = frontier.value().map(|tip| u64::from(tip.position()));
    let mut root = frontier.root().to_repr();
    let bytes = frontier_bytes(&frontier)?;
    if let Some(tree) = zebra {
        if tree.count() != count || tree.position() != position || tree.hash() != root
            || orchard_frontier_bytes(&tree)? != bytes
        {
            return Err("Zebra note-tree observation comparison mismatch".into());
        }
    }
    root.reverse();
    Ok(Observation { count, position, root: hex::encode(root), frontier: hex::encode(bytes) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compression_uses_exact_packed_bits_and_preserves_request() {
        let leaf = format!("02{}", "00".repeat(31));
        let mut message = [0; 65];
        message[1] = 8; // Left leaf bit 1 occupies message bit 11.
        message[33] = 4; // Right leaf bit 1 occupies message bit 266.
        let mut request = json!({
            "job": u64::MAX, "round": u32::MAX, "candidate": "19".repeat(32),
            "parent": "fa".repeat(32), "rawSha256": "54".repeat(32),
            "pool": "shared", "phase": "empty", "position": 0, "level": 0,
            "left": leaf, "right": leaf, "domain": DOMAIN, "message": hex::encode(message),
        });
        let original = serde_json::to_string_pretty(&request).unwrap();
        let frame = format!("[{original}]");
        let hash = HashDomain::new(DOMAIN);
        let reply = compress_batch(&hash, frame.as_bytes()).unwrap();
        assert_eq!(reply[0].request.get(), original);
        // Pinned Zebra orchard/tests/vectors/tree.rs EMPTY_ROOTS[1], raw LE.
        assert_eq!(
            reply[0].result.map(hex::encode).as_deref(),
            Some("d1ab2507c809c2713c000f525e9fbdcb06c958384e51b9cc7f792dde6c97f411"),
        );
        request["level"] = json!(31);
        assert!(compress_batch(&hash, format!("[{request}]").as_bytes()).is_err());
        let duplicate = format!("[{{\"job\":1,{}", &original[1..]) + "]";
        assert!(compress_batch(&hash, duplicate.as_bytes()).is_err());
    }

    #[test]
    fn maximum_compression_batch_fits_both_frames_in_order() {
        let leaf = format!("02{}", "00".repeat(31));
        let mut message = [0; 65];
        message[0] = 31;
        message[1] = 8; // Left leaf bit 1 occupies message bit 11.
        message[33] = 4; // Right leaf bit 1 occupies message bit 266.
        let requests: Vec<_> = (0..MAX_BATCH).map(|i| json!({
            "job": u64::MAX, "round": u32::MAX - i as u32, "candidate": "19".repeat(32),
            "parent": "fa".repeat(32), "rawSha256": "54".repeat(32),
            "pool": "ironwood", "phase": "parent", "position": u32::MAX, "level": 31,
            "left": leaf, "right": leaf, "domain": DOMAIN, "message": hex::encode(message),
        })).map(|request| request.to_string()).collect();
        let line = format!("[{}]\n", requests.join(","));
        assert_eq!(line.len(), 10_850);
        assert!(line.len() <= MAX_LINE_BYTES);
        let hash = HashDomain::new(DOMAIN);
        let rows = compress_batch(&hash, line.as_bytes()).unwrap();
        let mut reply = Vec::new();
        write_compression_reply(&mut reply, &rows).unwrap();
        assert_eq!(reply.len(), 12_258);
        assert!(reply.len() <= MAX_LINE_BYTES);
        assert_eq!(reply.last(), Some(&b'\n'));
        let echoes: Vec<serde_json::Value> = serde_json::from_slice(&reply).unwrap();
        assert_eq!(echoes.len(), requests.len());
        for (echo, expected) in echoes.iter().zip(requests) {
            assert_eq!(echo["request"].to_string(), expected);
            assert_eq!(echo["result"].as_str().unwrap().len(), 64);
        }
        let oversized = format!("[{},{}]\n", line.trim_end().trim_matches(['[', ']']), rows[0].request.get());
        assert!(compress_batch(&hash, oversized.as_bytes()).is_err());
    }

    #[test]
    fn sapling_message_checks_padding_order_and_discriminator() {
        let leaf = format!("01{}", "00".repeat(31));
        let mut message = [0u8; 65];
        message[0] = 1 << 6;
        message[32] = 1 << 5;
        let mut request = json!({
            "job": 1, "round": 0, "candidate": "19".repeat(32),
            "parent": "fa".repeat(32), "rawSha256": "54".repeat(32),
            "pool": "sapling", "phase": "empty", "position": 0, "level": 0,
            "left": leaf, "right": leaf, "domain": "Zcash_PH", "message": hex::encode(message),
        });
        let check = |value: &serde_json::Value| {
            let raw = serde_json::value::to_raw_value(value).unwrap();
            checked_sapling_message(&raw).is_ok()
        };
        assert!(check(&request));
        let raw = serde_json::to_string(&request).unwrap();
        let duplicate = format!("[{{\"job\":1,{}", &raw[1..]) + "]";
        assert!(compress_sapling_batch(duplicate.as_bytes()).is_err());
        let frame = format!("[{raw}]");
        let reply = compress_sapling_batch(frame.as_bytes()).unwrap();
        assert_eq!(reply[0].request.get(), raw);
        assert!(reply[0].result.is_some());
        message[64] = 0x10;
        request["message"] = json!(hex::encode(message));
        assert!(!check(&request));
        request["pool"] = json!("orchard");
        assert!(!check(&request));
    }

    #[test]
    fn sapling_reader_normalizes_redundant_absent_parent() {
        let leaf = format!("01{}", "00".repeat(31));
        let parent = format!("01{leaf}000100");
        let result = observe_sapling(ObservationRequest {
            leaves: vec![], parent_frontier: Some(parent), compare_tree: true,
        }).unwrap();
        assert_eq!(result.frontier, format!("01{leaf}0000"));
        assert_eq!(result.count, 1);
    }

    #[test]
    fn sapling_supplied_frontier_accepts_last_leaf_then_refuses_excess() {
        let leaf = Option::<sapling_crypto::Node>::from(sapling_crypto::Node::from_bytes({
            let mut raw = [0; 32];
            raw[0] = 1;
            raw
        })).unwrap();
        let parent = Frontier::<_, 32>::from_parts(
            (u64::from(u32::MAX) - 1).into(), leaf, vec![leaf; 31],
        ).unwrap();
        let leaf_hex = hex::encode(leaf.to_bytes());
        let initial = hex::encode(write_sapling_frontier(&parent).unwrap());
        let full = observe_sapling(ObservationRequest {
            leaves: vec![leaf_hex.clone()], parent_frontier: Some(initial), compare_tree: true,
        }).unwrap();
        assert_eq!(full.count, 1u64 << 32);
        let empty = observe_sapling(ObservationRequest {
            leaves: vec![], parent_frontier: Some(full.frontier.clone()), compare_tree: true,
        }).unwrap();
        assert_eq!(empty.frontier, full.frontier);
        assert_eq!(empty.root, full.root);
        assert!(observe_sapling(ObservationRequest {
            leaves: vec![leaf_hex], parent_frontier: Some(full.frontier), compare_tree: true,
        }).err().unwrap().contains("capacity refusal"));
    }

    #[test]
    fn supplied_frontier_allows_last_leaf_and_refuses_first_excess() {
        let leaf = Node::default();
        let parent = NoteFrontier::from_parts(
            (u64::from(u32::MAX) - 1).into(),
            leaf,
            vec![leaf; 31],
        ).unwrap();
        let append = |parent_frontier, leaves| observe(ObservationRequest {
            leaves,
            parent_frontier: Some(parent_frontier),
            compare_tree: true,
        });
        let full = append(hex::encode(frontier_bytes(&parent).unwrap()), vec![
            hex::encode(leaf.to_repr()),
        ]).unwrap();
        assert_eq!(full.count, 1 << 32);
        assert_eq!(full.position, Some(u64::from(u32::MAX)));
        assert_eq!(append(full.frontier.clone(), vec![]).unwrap().root, full.root);
        assert_eq!(
            append(full.frontier, vec![hex::encode(leaf.to_repr())]).err().as_deref(),
            Some("note-tree capacity refusal at leaf 0"),
        );
    }
}

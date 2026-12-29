mod compare;
mod entropy;
#[cfg(test)]
mod tests;

use std::{
    borrow::Cow,
    fmt,
    io::{self, BufRead, Write},
    marker::PhantomData,
    time::Instant,
};

use group::{ff::PrimeField, Group, GroupEncoding};
use pasta_curves::pallas;
use reddsa::{
    batch,
    orchard::{Binding, SpendAuth},
    VerificationKey,
};
use serde::{
    de::{value::MapAccessDeserializer, MapAccess, Visitor},
    Deserialize, Deserializer, Serialize,
};
use serde_json::value::RawValue;

use entropy::DrawHistory;

const MAX_MEMBERS: usize = 16;
const MAX_LINE: usize = 64 * 1024;
const ALGORITHM: &str = "reddsa-0.6.1/redpallas-spendauth";

// Serde's default struct visitor accepts positional arrays as well as maps.
// Keep the NDJSON boundary object-only without materializing another JSON tree.
#[derive(Serialize)]
#[serde(transparent)]
struct Object<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ObjectVisitor<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for ObjectVisitor<T> {
            type Value = Object<T>;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
                T::deserialize(MapAccessDeserializer::new(map)).map(Object)
            }
        }
        deserializer.deserialize_map(ObjectVisitor(PhantomData))
    }
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Pool {
    Ironwood,
}

#[derive(Deserialize, Serialize)]
enum Revision {
    #[serde(rename = "PostNu6_3")]
    PostNu6_3,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
enum Role {
    ActionSignature,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct GroupIdentity<'a> {
    #[serde(borrow)]
    session: Cow<'a, str>,
    #[serde(borrow)]
    generation: &'a RawValue,
    #[serde(borrow)]
    occurrence: &'a RawValue,
    #[serde(borrow)]
    source: Cow<'a, str>,
    #[serde(borrow)]
    context: Cow<'a, str>,
    pool: Pool,
    revision: Revision,
    role: Role,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Member<'a> {
    index: usize,
    #[serde(borrow)]
    key: Cow<'a, str>,
    #[serde(borrow)]
    message: Cow<'a, str>,
    #[serde(borrow)]
    signature: Cow<'a, str>,
}

#[derive(Clone, Copy, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Mode {
    Serial,
    Audit,
    Conditional,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Request<'a> {
    #[serde(borrow)]
    group: Object<GroupIdentity<'a>>,
    #[serde(borrow)]
    members: Vec<Object<Member<'a>>>,
    mode: Mode,
    width: usize,
    #[serde(borrow)]
    quota: &'a RawValue,
}

struct PreparedMember {
    key: VerificationKey<SpendAuth>,
    message: [u8; 32],
    signature: [u8; 64],
}

struct FrozenRequest<'a> {
    request: Request<'a>,
    members: Vec<PreparedMember>,
    quota: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
enum Status {
    Accepted,
    Rejected,
    Operational,
    Unsupported,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
enum OperationalReason {
    Quota,
    Entropy,
    RngContract,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Chunk {
    start: usize,
    count: usize,
    aggregate: Option<bool>,
    individual: Vec<bool>,
    fallback: bool,
    discrepancy: bool,
    random_bytes: usize,
    #[serde(skip)]
    rng_bytes: usize,
    aggregate_ns: u128,
    individual_ns: u128,
}

#[derive(Serialize)]
struct Evaluation<'a> {
    request: Request<'a>,
    status: Status,
    reason: Option<OperationalReason>,
    chunks: Vec<Chunk>,
    algorithm: &'static str,
    randomness: &'static str,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Reply<'a> {
    Evaluated(Evaluation<'a>),
    Unsupported {
        status: Status,
        reason: &'static str,
    },
}

impl Reply<'_> {
    fn unsupported(reason: &'static str) -> Self {
        Self::Unsupported {
            status: Status::Unsupported,
            reason,
        }
    }
}

fn natural(value: &str) -> bool {
    !value.is_empty()
        && (value.len() == 1 || !value.starts_with('0'))
        && value.bytes().all(|c| c.is_ascii_digit())
}

fn lower_hex(value: &str, bytes: usize) -> bool {
    value.len() == 2 * bytes
        && value
            .bytes()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

fn decode<const N: usize>(value: &str, reason: &'static str) -> Result<[u8; N], &'static str> {
    if !lower_hex(value, N) {
        return Err(reason);
    }
    let mut bytes = [0; N];
    hex::decode_to_slice(value, &mut bytes).map_err(|_| reason)?;
    Ok(bytes)
}

impl<'a> FrozenRequest<'a> {
    fn parse(line: &'a [u8]) -> Result<Self, &'static str> {
        let Object(request): Object<Request<'a>> =
            serde_json::from_slice(line).map_err(|_| "envelope")?;
        let group = &request.group.0;
        if !natural(&group.session)
            || !natural(group.generation.get())
            || !natural(group.occurrence.get())
            || !lower_hex(&group.source, 32)
            || !lower_hex(&group.context, 32)
        {
            return Err("group");
        }
        if !(1..=MAX_MEMBERS).contains(&request.width) {
            return Err("width");
        }
        if !(1..=MAX_MEMBERS).contains(&request.members.len()) {
            return Err("member-count");
        }
        let quota = request.quota.get();
        if !natural(quota) {
            return Err("quota");
        }
        // A natural beyond usize::MAX still covers every possible individual check.
        let quota = quota
            .parse::<usize>()
            .unwrap_or(MAX_MEMBERS)
            .min(MAX_MEMBERS);
        let mut members = Vec::with_capacity(request.members.len());
        for (index, Object(member)) in request.members.iter().enumerate() {
            if member.index != index {
                return Err("index");
            }
            let raw = decode::<32>(&member.key, "key")?;
            // Mirror protocol.rs: RedDSA accepts identity keys, but Actions do not.
            let point =
                Option::<pallas::Point>::from(pallas::Point::from_bytes(&raw)).ok_or("key")?;
            if bool::from(point.is_identity()) {
                return Err("key-identity");
            }
            members.push(PreparedMember {
                key: VerificationKey::try_from(raw).map_err(|_| "key")?,
                message: decode(&member.message, "message")?,
                signature: decode(&member.signature, "signature")?,
            });
        }
        Ok(Self {
            request,
            members,
            quota,
        })
    }

    fn evaluate(self, mut fill: impl FnMut(&mut [u8]) -> Result<(), ()>) -> Evaluation<'a> {
        let Self {
            request,
            members,
            mut quota,
        } = self;
        let mode = request.mode;
        let width = request.width;
        let mut result = Evaluation {
            request,
            status: Status::Accepted,
            reason: None,
            chunks: Vec::new(),
            algorithm: ALGORITHM,
            randomness: if mode == Mode::Serial {
                "none"
            } else {
                "os-after-freeze"
            },
        };
        if mode != Mode::Conditional && quota < members.len() {
            return result.operational(OperationalReason::Quota);
        }
        result.chunks.reserve_exact(members.len().div_ceil(width));
        let mut history = DrawHistory::default();
        for (index, members) in members.chunks(width).enumerate() {
            let mut chunk = Chunk::new(index * width, members.len());
            if mode != Mode::Serial {
                let started = Instant::now();
                let outcome = chunk.aggregate(
                    members, PreparedMember::valid_prefix(members), &mut history, &mut fill,
                );
                chunk.aggregate_ns = started.elapsed().as_nanos();
                match outcome {
                    Ok(aggregate) => chunk.aggregate = Some(aggregate),
                    Err(reason) => {
                        result.chunks.push(chunk);
                        return result.operational(reason);
                    }
                }
            }
            if mode != Mode::Conditional || chunk.aggregate == Some(false) {
                if quota < members.len() {
                    result.chunks.push(chunk);
                    return result.operational(OperationalReason::Quota);
                }
                quota -= members.len();
                chunk.check_individual(members, mode);
            }
            if !chunk.accepted() {
                result.status = Status::Rejected;
            }
            result.chunks.push(chunk);
        }
        result
    }
}

impl PreparedMember {
    fn valid_prefix(members: &[Self]) -> usize {
        members.iter().take_while(|m| m.has_canonical_signature_encoding()).count()
    }

    fn verify(&self) -> bool {
        self.key
            .verify(&self.message, &self.signature.into())
            .is_ok()
    }

    // Only sizes the OS allocation. Both actual verdicts come from reddsa.
    fn has_canonical_signature_encoding(&self) -> bool {
        let (r, s) = self.signature.split_at(32);
        bool::from(pallas::Point::from_bytes(r.try_into().unwrap()).is_some())
            && bool::from(pallas::Scalar::from_repr(s.try_into().unwrap()).is_some())
    }
}

impl Chunk {
    fn new(start: usize, count: usize) -> Self {
        Self {
            start,
            count,
            aggregate: None,
            individual: Vec::new(),
            fallback: false,
            discrepancy: false,
            random_bytes: 0,
            rng_bytes: 0,
            aggregate_ns: 0,
            individual_ns: 0,
        }
    }

    fn check_individual(&mut self, members: &[PreparedMember], mode: Mode) {
        self.fallback = mode == Mode::Conditional;
        let started = Instant::now();
        self.individual = members.iter().map(PreparedMember::verify).collect();
        self.individual_ns = started.elapsed().as_nanos();
    }

    fn aggregate(
        &mut self,
        members: &[PreparedMember],
        draws: usize,
        history: &mut DrawHistory,
        fill: impl FnOnce(&mut [u8]) -> Result<(), ()>,
    ) -> Result<bool, OperationalReason> {
        let mut verifier = batch::Verifier::<SpendAuth, Binding>::new();
        for member in members {
            verifier.queue(batch::Item::from_spendauth(
                member.key.into(),
                member.signature.into(),
                &member.message,
            ));
        }
        // 0.6.1 draws after decoding R, S and VK, so a parsing failure consumes
        // only the draws of the encoding-valid prefix, not any later draws.
        let mut coins = history.allocate(draws, fill).map_err(|bytes| {
            self.random_bytes = bytes;
            OperationalReason::Entropy
        })?;
        self.random_bytes = coins.bytes();
        let accepted = verifier.verify(&mut coins).is_ok();
        self.rng_bytes = self.random_bytes - coins.bytes();
        if !coins.finish() {
            return Err(OperationalReason::RngContract);
        }
        Ok(accepted)
    }

    fn accepted(&mut self) -> bool {
        if self.individual.is_empty() {
            // Only a completed positive conditional aggregate omits individuals.
            return self.aggregate == Some(true);
        }
        let individual = self.individual.iter().all(|&ok| ok);
        self.discrepancy = self
            .aggregate
            .is_some_and(|aggregate| aggregate != individual);
        individual
    }
}

impl Evaluation<'_> {
    fn operational(mut self, reason: OperationalReason) -> Self {
        self.status = Status::Operational;
        self.reason = Some(reason);
        self
    }
}

enum Frame {
    End,
    Row,
    Unsupported(&'static str),
}

fn read_frame(reader: &mut impl BufRead, line: &mut Vec<u8>) -> io::Result<Frame> {
    line.clear();
    let mut over_limit = false;
    loop {
        let buf = reader.fill_buf()?;
        if buf.is_empty() {
            return Ok(if over_limit {
                Frame::Unsupported("line-too-long")
            } else if line.is_empty() {
                Frame::End
            } else {
                Frame::Unsupported("missing-newline")
            });
        }
        let newline = buf.iter().position(|&b| b == b'\n');
        let end = newline.unwrap_or(buf.len());
        if !over_limit {
            if end > MAX_LINE - line.len() {
                over_limit = true;
            } else {
                line.extend_from_slice(&buf[..end]);
            }
        }
        reader.consume(end + usize::from(newline.is_some()));
        if newline.is_some() {
            return Ok(if over_limit {
                Frame::Unsupported("line-too-long")
            } else {
                Frame::Row
            });
        }
    }
}

fn serve(reader: &mut impl BufRead, writer: &mut impl Write) -> io::Result<()> {
    let mut line = Vec::new();
    loop {
        let reply = match read_frame(reader, &mut line)? {
            Frame::End => return Ok(()),
            Frame::Unsupported(reason) => Reply::unsupported(reason),
            Frame::Row => match FrozenRequest::parse(&line) {
                Ok(request) => {
                    Reply::Evaluated(request.evaluate(|dst| getrandom::fill(dst).map_err(|_| ())))
                }
                Err(reason) => Reply::unsupported(reason),
            },
        };
        serde_json::to_writer(&mut *writer, &reply)?;
        writer.write_all(b"\n")?;
        writer.flush()?;
    }
}

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let mut reader = io::stdin().lock();
    let mut writer = io::stdout().lock();
    match (args.next(), args.next()) {
        (None, None) => serve(&mut reader, &mut writer),
        (Some(mode), None) if mode == "--compare" => compare::serve(&mut reader, &mut writer),
        _ => Err(io::Error::other("usage: nu8-spend-batch [--compare]")),
    }
}

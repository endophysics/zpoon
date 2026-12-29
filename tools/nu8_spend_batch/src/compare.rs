//! One frozen roster per child. A step authorizes one contiguous entered chunk;
//! the coordinator owns the budget and only reports after checking the Lean result.
use super::*;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Open<'a> {
    session: &'a str,
    epoch: usize,
    plan: &'a str,
    #[serde(borrow)]
    request: &'a RawValue,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Step<'a> {
    session: &'a str,
    epoch: usize,
    plan: &'a str,
    serial: usize,
    start: usize,
    count: usize,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Observation<'a> {
    step: Step<'a>,
    chunk: Chunk,
    prefix: usize,
    allocation: Option<String>,
    rng_bytes: usize,
    reason: Option<&'static str>,
}

fn send(writer: &mut impl Write, value: &impl Serialize) -> io::Result<()> {
    serde_json::to_writer(&mut *writer, value)?;
    writer.write_all(b"\n")?;
    writer.flush()
}

fn framed(reader: &mut impl BufRead, line: &mut Vec<u8>) -> io::Result<bool> {
    match read_frame(reader, line)? {
        Frame::Row => Ok(true),
        Frame::End => Ok(false),
        Frame::Unsupported(reason) => Err(invalid(reason)),
    }
}

fn invalid(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason)
}

pub(super) fn serve(reader: &mut impl BufRead, writer: &mut impl Write) -> io::Result<()> {
    let mut first = Vec::new();
    if !framed(reader, &mut first)? {
        return Ok(());
    }
    let Object(open): Object<Open<'_>> = serde_json::from_slice(&first)?;
    if !lower_hex(open.session, 16) || open.epoch == 0 || !lower_hex(open.plan, 32) {
        return Err(invalid("comparison identity"));
    }
    let frozen = FrozenRequest::parse(open.request.get().as_bytes()).map_err(invalid)?;
    let mode = frozen.request.mode;
    let mut quota = frozen.quota;
    if mode == Mode::Serial || (mode == Mode::Audit && quota < frozen.members.len()) {
        return Err(invalid("comparison mode or quota"));
    }
    send(writer, &open)?;
    let mut line = Vec::new();
    let mut offset = 0;
    let mut last_serial = None;
    let mut history = DrawHistory::default();
    while framed(reader, &mut line)? {
        let Object(step): Object<Step<'_>> = serde_json::from_slice(&line)?;
        let count = (frozen.members.len() - offset).min(frozen.request.width);
        if count == 0 || step.start != offset || step.count != count
            || step.session != open.session || step.epoch != open.epoch || step.plan != open.plan
            || last_serial.is_some_and(|last| step.serial <= last)
        {
            return Err(invalid("comparison step"));
        }
        last_serial = Some(step.serial);
        let members = &frozen.members[offset..offset + count];
        let prefix = PreparedMember::valid_prefix(members);
        let mut allocation = if prefix == 0 { Some(String::new()) } else { None };
        let mut chunk = Chunk::new(offset, count);
        let started = Instant::now();
        let result = chunk.aggregate(members, prefix, &mut history, |dst| {
            getrandom::fill(dst).map_err(|_| ())?;
            allocation = Some(hex::encode(dst));
            Ok(())
        });
        chunk.aggregate_ns = started.elapsed().as_nanos();
        let mut reason = None;
        match result {
            Err(OperationalReason::Entropy) => {
                reason = Some(if allocation.is_some() { "draw-check" } else { "entropy" });
            }
            Err(OperationalReason::RngContract) => reason = Some("rng-contract"),
            Err(OperationalReason::Quota) => unreachable!("aggregate does not check quota"),
            Ok(verdict) => {
                chunk.aggregate = Some(verdict);
                if mode == Mode::Audit || !verdict {
                    if quota < count {
                        reason = Some("quota");
                    } else {
                        quota -= count;
                        chunk.check_individual(members, mode);
                    }
                }
                chunk.accepted();
            }
        }
        send(writer, &Observation {
            step, rng_bytes: chunk.rng_bytes, chunk, prefix, allocation, reason,
        })?;
        if reason.is_some() {
            break;
        }
        offset += count;
    }
    Ok(())
}

//! contextual message framing. This is transport, not a Zcash consensus decoder.
//!
//! Raw Zcash fields and explicit contextual parameters stay in each payload;
//! only the Lean candidate and the unchanged reference operation decide them.

use sha2::{Digest, Sha256};

pub const REQUEST_MAGIC: &[u8; 4] = b"BZPQ";
pub const RESPONSE_MAGIC: &[u8; 4] = b"BZPR";
pub const VERSION: u32 = 1;
pub const MAX_BYTES: usize = 4_194_304;
pub const MAX_RECORDS: usize = 256;
pub const HEADER_BYTES: usize = 44;
pub const COMPACT_SIZE: u32 = 1;
pub const AMOUNT: u32 = 2;
pub const ARITHMETIC: u32 = 3;
pub const TRANSPARENT_OUTPUT: u32 = 4;
pub const ACTIVATION: u32 = 5;
pub const ACCOUNTING: u32 = 6;
pub const TIMING: u32 = 7;
pub const COMPACT_SIZE_64: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Outcome {
    Accept = 0,
    Reject = 1,
    IncompleteContext = 2,
    Unsupported = 3,
}

impl TryFrom<u32> for Outcome {
    type Error = &'static str;

    fn try_from(value: u32) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(Self::Accept),
            1 => Ok(Self::Reject),
            2 => Ok(Self::IncompleteContext),
            3 => Ok(Self::Unsupported),
            _ => Err("unknown contextual outcome"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Record<'a> {
    pub id: u32,
    /// Operation on requests; normalized outcome on responses.
    pub tag: u32,
    pub payload: &'a [u8],
}

#[derive(Debug)]
pub struct Frame<'a> {
    pub digest: [u8; 32],
    pub records: Vec<Record<'a>>,
}

/// A borrowed cursor keeps transport decoding separate from raw field decisions.
#[derive(Clone, Copy)]
pub struct Cursor<'a> {
    source: &'a [u8],
    position: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(source: &'a [u8]) -> Self {
        Self {
            source,
            position: 0,
        }
    }

    pub fn take(&mut self, count: usize) -> Result<&'a [u8], &'static str> {
        let end = self
            .position
            .checked_add(count)
            .ok_or("contextual length overflow")?;
        let bytes = self
            .source
            .get(self.position..end)
            .ok_or("truncated contextual input")?;
        self.position = end;
        Ok(bytes)
    }

    pub fn u8(&mut self) -> Result<u8, &'static str> {
        Ok(self.take(1)?[0])
    }

    pub fn u32(&mut self) -> Result<u32, &'static str> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("four-byte slice"),
        ))
    }

    pub fn i64(&mut self) -> Result<i64, &'static str> {
        Ok(i64::from_le_bytes(
            self.take(8)?.try_into().expect("eight-byte slice"),
        ))
    }

    pub fn position(&self) -> usize {
        self.position
    }

    pub fn finish(self) -> Result<(), &'static str> {
        if self.position == self.source.len() {
            Ok(())
        } else {
            Err("trailing contextual bytes")
        }
    }
}

pub fn encode(
    magic: &[u8; 4],
    digest: &[u8; 32],
    records: &[Record<'_>],
) -> Result<Vec<u8>, &'static str> {
    if records.is_empty() || records.len() > MAX_RECORDS {
        return Err("contextual record count outside transport limits");
    }
    let mut length = HEADER_BYTES;
    for (index, record) in records.iter().enumerate() {
        if records[..index]
            .iter()
            .any(|earlier| earlier.id == record.id)
        {
            return Err("duplicate contextual record id");
        }
        length = length
            .checked_add(12)
            .and_then(|n| n.checked_add(record.payload.len()))
            .filter(|n| *n <= MAX_BYTES)
            .ok_or("contextual frame exceeds transport limit")?;
    }
    let mut bytes = Vec::with_capacity(length);
    bytes.extend_from_slice(magic);
    bytes.extend_from_slice(&VERSION.to_le_bytes());
    bytes.extend_from_slice(digest);
    bytes.extend_from_slice(&(records.len() as u32).to_le_bytes());
    for record in records {
        bytes.extend_from_slice(&record.id.to_le_bytes());
        bytes.extend_from_slice(&record.tag.to_le_bytes());
        bytes.extend_from_slice(&(record.payload.len() as u32).to_le_bytes());
        bytes.extend_from_slice(record.payload);
    }
    Ok(bytes)
}

pub fn decode<'a>(source: &'a [u8], magic: &[u8; 4]) -> Result<Frame<'a>, &'static str> {
    if source.len() > MAX_BYTES {
        return Err("contextual frame exceeds transport limit");
    }
    let mut cursor = Cursor::new(source);
    if cursor.take(4)? != magic {
        return Err("bad contextual magic");
    }
    if cursor.u32()? != VERSION {
        return Err("unsupported contextual version");
    }
    let digest = cursor.take(32)?.try_into().expect("32-byte digest");
    let count = cursor.u32()? as usize;
    if count == 0 || count > MAX_RECORDS {
        return Err("contextual record count outside transport limits");
    }
    let mut records: Vec<Record<'a>> = Vec::with_capacity(count);
    for _ in 0..count {
        let id = cursor.u32()?;
        if records.iter().any(|record| record.id == id) {
            return Err("duplicate contextual record id");
        }
        let tag = cursor.u32()?;
        let length = cursor.u32()? as usize;
        records.push(Record {
            id,
            tag,
            payload: cursor.take(length)?,
        });
    }
    cursor.finish()?;
    Ok(Frame { digest, records })
}

/// Binds exact ordered operation/payload bytes to the immutable profile hash.
pub fn request_digest(profile_sha256: &[u8; 32], records: &[Record<'_>]) -> [u8; 32] {
    let mut digest = Sha256::new();
    digest.update(b"zpoon:context-request:v2\0");
    digest.update(profile_sha256);
    for record in records {
        digest.update(record.id.to_le_bytes());
        digest.update(record.tag.to_le_bytes());
        digest.update((record.payload.len() as u64).to_le_bytes());
        digest.update(record.payload);
    }
    digest.finalize().into()
}

/// Enforces an exact response bijection and opaque request identity.
pub fn validate_response<'a>(
    source: &'a [u8],
    request: &Frame<'_>,
) -> Result<Frame<'a>, &'static str> {
    let response = decode(source, RESPONSE_MAGIC)?;
    if response.digest != request.digest || response.records.len() != request.records.len() {
        return Err("contextual response identity or count mismatch");
    }
    for (got, expected) in response.records.iter().zip(&request.records) {
        if got.id != expected.id {
            return Err("contextual response order or id mismatch");
        }
        let outcome = Outcome::try_from(got.tag)?;
        if outcome != Outcome::Accept && !got.payload.is_empty() {
            return Err("nonaccepting contextual response carries accepted output");
        }
    }
    Ok(response)
}

//! Safety checks for Zebra 7's fixed-integer legacy note-frontier encoding.
//!
//! The pinned SDK's Serde conversions unwrap field elements and `Frontier::from_parts`.
//! Check their finite input domain before invoking them; malformed snapshots remain errors,
//! not panics. Source layouts: zebra-chain/src/{sapling,orchard}/tree/legacy.rs.

use validation_core::offline::types::Hash32;

fn take<const N: usize>(remaining: &mut &[u8]) -> Result<[u8; N], &'static str> {
    let (value, tail) = remaining
        .split_first_chunk::<N>()
        .ok_or("truncated legacy note frontier")?;
    *remaining = tail;
    Ok(*value)
}

fn option(remaining: &mut &[u8]) -> Result<bool, &'static str> {
    match take::<1>(remaining)?[0] {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err("non-canonical legacy frontier option"),
    }
}

fn node(remaining: &mut &[u8], valid_field: &impl Fn(Hash32) -> bool) -> Result<(), &'static str> {
    if valid_field(take::<32>(remaining)?) {
        Ok(())
    } else {
        Err("non-canonical field element in legacy note frontier")
    }
}

/// Check the depth-32 legacy structure and every field, including the serialized cache.
/// This performs no hash, authentication or consensus-validity substitution.
pub(crate) fn validate(
    bytes: &[u8],
    valid_field: impl Fn(Hash32) -> bool,
) -> Result<(), &'static str> {
    let mut remaining = bytes;
    if option(&mut remaining)? {
        // Bincode's fixed integer representation of the legacy usize position is u64.
        let position = u64::from_le_bytes(take::<8>(&mut remaining)?);
        if position >= (1u64 << 32) {
            return Err("legacy frontier position exceeds the depth-32 tree");
        }
        let right = match u32::from_le_bytes(take::<4>(&mut remaining)?) {
            0 => false,
            1 => true,
            _ => return Err("unknown legacy frontier leaf variant"),
        };
        if right != (position & 1 != 0) {
            return Err("legacy frontier leaf does not match position parity");
        }
        node(&mut remaining, &valid_field)?;
        if right {
            node(&mut remaining, &valid_field)?;
        }
        let ommers = u64::from_le_bytes(take::<8>(&mut remaining)?);
        if ommers != u64::from(position.count_ones()) - u64::from(right) {
            return Err("legacy frontier ommer count does not match its position");
        }
        for _ in 0..ommers {
            node(&mut remaining, &valid_field)?;
        }
    }
    if option(&mut remaining)? {
        node(&mut remaining, &valid_field)?;
    }
    if !remaining.is_empty() {
        return Err("trailing legacy note-frontier bytes");
    }
    Ok(())
}

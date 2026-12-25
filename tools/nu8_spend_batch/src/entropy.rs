use std::{convert::Infallible, slice::ChunksExact};

use rand_core::{TryCryptoRng, TryRng};

use super::MAX_MEMBERS;

const DRAW_BYTES: usize = 16;
const WORD_BYTES: usize = size_of::<u64>();

/// One row owns this history; storage is not shared with any other group.
#[derive(Default)]
pub(super) struct DrawHistory {
    draws: [[u8; DRAW_BYTES]; MAX_MEMBERS],
    assigned: usize,
}

impl DrawHistory {
    pub(super) fn allocate(
        &mut self,
        count: usize,
        fill: impl FnOnce(&mut [u8]) -> Result<(), ()>,
    ) -> Result<BatchCoins<'_>, usize> {
        let end = self.assigned + count;
        let (prior, rest) = self.draws.split_at_mut(self.assigned);
        let draws = &mut rest[..count];
        if count != 0 && fill(draws.as_flattened_mut()).is_err() {
            return Err(0);
        }
        for (i, draw) in draws.iter().enumerate() {
            if *draw == [0; DRAW_BYTES] || prior.contains(draw) || draws[..i].contains(draw) {
                return Err(count * DRAW_BYTES);
            }
        }
        self.assigned = end;
        Ok(BatchCoins {
            words: draws.as_flattened().chunks_exact(WORD_BYTES),
        })
    }
}

/// The pinned reddsa sampler reads two u64 words per parsed item. No refill,
/// rewinding, or other RNG call shape is supported by this one-use adapter.
pub(super) struct BatchCoins<'a> {
    words: ChunksExact<'a, u8>,
}

impl BatchCoins<'_> {
    pub(super) fn bytes(&self) -> usize {
        self.words.len() * WORD_BYTES
    }

    pub(super) fn finish(self) -> bool {
        self.words.len() == 0
    }
}

impl TryRng for BatchCoins<'_> {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        unreachable!("pinned reddsa sampler uses only u64 words")
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let word = self.words.next().expect("pinned reddsa sampler draw count");
        Ok(u64::from_le_bytes(word.try_into().unwrap()))
    }

    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), Self::Error> {
        unreachable!("pinned reddsa sampler uses only u64 words")
    }
}

impl TryCryptoRng for BatchCoins<'_> {}

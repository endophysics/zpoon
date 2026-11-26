//! Deterministic, independently retained configured-NU7 generated inputs.
//!
//! This module deliberately only constructs canonical candidates. The caller
//! observes every returned fixture through the ordinary full-Commit and
//! native-validator paths, so it never manufactures source or native outcomes.

use std::time::{Duration, Instant};

use offline_native::{
    CandidateFixtureContext, FixtureError, FixtureExpectation, FixtureFactory, FixtureScope,
    FullBlockFixture,
};

/// Number of accepted/invalid-Equihash generated pairs.
pub const GENERATED_PAIR_COUNT: usize = 16;
/// Exact number of independently observed generated candidates.
pub const GENERATED_POPULATION_BUDGET: usize = GENERATED_PAIR_COUNT * 2;
/// Public algorithm name for the reproducible campaign context stream.
pub const GENERATED_PRNG_ALGORITHM: &str = "xorshift64star-v1";
/// Public non-zero seed for the reproducible campaign context stream.
pub const GENERATED_PRNG_SEED: u64 = 0x6a09_e667_f3bc_c909;

const X64STAR_MULTIPLIER: u64 = 0x2545_f491_4f6c_dd1d;
const MINIMUM_GENERATED_HEIGHT: u32 = 100;
const RANDOM_HEIGHT_SPAN: u32 = 221;
const SAFE_TIME_OFFSET_MAGNITUDE: i64 = 30;
const REQUIRED_LANDMARK_HEIGHTS: [u32; 3] = [100, 144, 288];

const ROW_NAMES: [(&str, &str); GENERATED_PAIR_COUNT] = [
    (
        "generated-00-healthy",
        "generated-00-invalid-equihash",
    ),
    (
        "generated-01-healthy",
        "generated-01-invalid-equihash",
    ),
    (
        "generated-02-healthy",
        "generated-02-invalid-equihash",
    ),
    (
        "generated-03-healthy",
        "generated-03-invalid-equihash",
    ),
    (
        "generated-04-healthy",
        "generated-04-invalid-equihash",
    ),
    (
        "generated-05-healthy",
        "generated-05-invalid-equihash",
    ),
    (
        "generated-06-healthy",
        "generated-06-invalid-equihash",
    ),
    (
        "generated-07-healthy",
        "generated-07-invalid-equihash",
    ),
    (
        "generated-08-healthy",
        "generated-08-invalid-equihash",
    ),
    (
        "generated-09-healthy",
        "generated-09-invalid-equihash",
    ),
    (
        "generated-10-healthy",
        "generated-10-invalid-equihash",
    ),
    (
        "generated-11-healthy",
        "generated-11-invalid-equihash",
    ),
    (
        "generated-12-healthy",
        "generated-12-invalid-equihash",
    ),
    (
        "generated-13-healthy",
        "generated-13-invalid-equihash",
    ),
    (
        "generated-14-healthy",
        "generated-14-invalid-equihash",
    ),
    (
        "generated-15-healthy",
        "generated-15-invalid-equihash",
    ),
];

/// One generated row and its retaining relationship within the campaign.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GeneratedRow {
    /// Stable static label retained in the current offline-check result.
    pub name: &'static str,
    /// The generated context passed to the canonical factory API.
    pub context: CandidateFixtureContext,
    /// The separately observed accepted generated row required by an invalid
    /// Equihash control, or `None` for a healthy row.
    pub healthy_baseline: Option<&'static str>,
    /// Whether this row is the real invalid-Equihash control of its pair.
    pub invalid_equihash: bool,
}

/// The deterministic generated population, in observation order.
///
/// Each accepted row immediately precedes its invalid-Equihash counterpart.
/// That ordering lets the caller use `observe_fixture` to retain and confirm
/// the healthy baseline before it observes the corresponding negative row.
#[derive(Debug)]
pub struct GeneratedPopulation {
    /// All 32 freshly constructed canonical candidates, never setup fixtures
    /// or replayed observations.
    pub fixtures: Vec<FullBlockFixture>,
    /// Per-row reproducibility plan and accepted-baseline relationship.
    pub rows: Vec<GeneratedRow>,
    /// Monotonic wall time spent constructing only this generated population.
    /// The caller must retain this value with its observations; it excludes
    /// prior suite/setup fixture creation and later observation time.
    pub generation_elapsed: Duration,
}

impl GeneratedPopulation {
    /// Returns paired plan metadata and candidates in baseline-first order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&GeneratedRow, &FullBlockFixture)> {
        self.rows.iter().zip(&self.fixtures)
    }
}

/// Builds the complete deterministic 32-input generated campaign.
///
/// Contexts come from the public xorshift64* stream above.  The first three
/// loop iterations are constrained to configured-domain landmarks: NU7
/// activation (100), first configured halving interval (144), and second
/// configured halving interval (288).  The remaining heights, every domain,
/// and every non-zero safe time offset are sampled by the same stream.  Each
/// pair uses one context for a separately retained accepted candidate and a
/// fresh, real invalid-Equihash candidate; no raw candidate is cloned or
/// replayed here.
pub async fn build_generated_population() -> Result<GeneratedPopulation, FixtureError> {
    let generation_started = Instant::now();
    let mut generator = XorShift64Star::new(GENERATED_PRNG_SEED);
    let mut used_domains = [false; 256];
    let mut fixtures = Vec::with_capacity(GENERATED_POPULATION_BUDGET);
    let mut rows = Vec::with_capacity(GENERATED_POPULATION_BUDGET);

    for (pair_index, &(healthy_name, invalid_equihash_name)) in ROW_NAMES.iter().enumerate() {
        let context = next_context(pair_index, &mut generator, &mut used_domains);

        let healthy = FixtureFactory::build_transparent_with_context(
            healthy_name,
            FixtureScope::Generated,
            context,
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?;
        rows.push(GeneratedRow {
            name: healthy_name,
            context,
            healthy_baseline: None,
            invalid_equihash: false,
        });
        fixtures.push(healthy);

        let invalid_equihash = FixtureFactory::build_invalid_equihash_with_context(
            invalid_equihash_name,
            FixtureScope::Generated,
            context,
        )
        .await?;
        rows.push(GeneratedRow {
            name: invalid_equihash_name,
            context,
            healthy_baseline: Some(healthy_name),
            invalid_equihash: true,
        });
        fixtures.push(invalid_equihash);
    }

    debug_assert_eq!(fixtures.len(), GENERATED_POPULATION_BUDGET);
    debug_assert_eq!(rows.len(), GENERATED_POPULATION_BUDGET);
    Ok(GeneratedPopulation {
        fixtures,
        rows,
        generation_elapsed: generation_started.elapsed(),
    })
}

fn next_context(
    pair_index: usize,
    generator: &mut XorShift64Star,
    used_domains: &mut [bool; 256],
) -> CandidateFixtureContext {
    let sampled_height =
        MINIMUM_GENERATED_HEIGHT + bounded_u32(generator.next_u64(), RANDOM_HEIGHT_SPAN);
    let candidate_height = REQUIRED_LANDMARK_HEIGHTS
        .get(pair_index)
        .copied()
        .unwrap_or(sampled_height);

    let domain = loop {
        let candidate = 0x20 + bounded_u32(generator.next_u64(), 64) as u8;
        if !used_domains[candidate as usize] {
            used_domains[candidate as usize] = true;
            break candidate;
        }
    };

    // The source template advances 75 seconds per height.  Strictly bounded,
    // non-zero offsets in [-30, -1] ∪ [1, 30] remain safely between the
    // configured median-past and future-time limits while exercising context.
    let offset_sample = bounded_u32(
        generator.next_u64(),
        (SAFE_TIME_OFFSET_MAGNITUDE * 2) as u32,
    ) as i64;
    let time_offset_seconds = if offset_sample < SAFE_TIME_OFFSET_MAGNITUDE {
        -(offset_sample + 1)
    } else {
        offset_sample - SAFE_TIME_OFFSET_MAGNITUDE + 1
    };

    CandidateFixtureContext {
        candidate_height,
        domain,
        time_offset_seconds,
    }
}

fn bounded_u32(random: u64, upper_bound: u32) -> u32 {
    debug_assert!(upper_bound > 0);
    (random % u64::from(upper_bound)) as u32
}

#[derive(Clone, Copy, Debug)]
struct XorShift64Star {
    state: u64,
}

impl XorShift64Star {
    const fn new(seed: u64) -> Self {
        assert!(seed != 0, "xorshift64* requires a non-zero seed");
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        let mut state = self.state;
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        self.state = state;
        state.wrapping_mul(X64STAR_MULTIPLIER)
    }
}

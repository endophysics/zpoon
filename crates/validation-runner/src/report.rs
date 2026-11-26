use serde::{Deserialize, Serialize};

/// Internal build-cache domain marker, not a qualification profile.
pub const PROFILE_ID: &str = "layout";

/// A bounded, independently executed control observation.
///
/// Controls are internal evidence records; semantic commands emit `result.json`
/// directly instead of constructing a qualification report.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Control {
    pub name: String,
    pub passed: bool,
    pub executed: u64,
    pub detail: String,
    pub elapsed_ms: f64,
}

impl Control {
    pub fn new(
        name: impl Into<String>,
        passed: bool,
        executed: u64,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            name: name.into(),
            passed,
            executed,
            detail: detail.into(),
            elapsed_ms: 0.0,
        }
    }
}

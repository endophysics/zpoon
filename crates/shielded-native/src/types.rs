use serde::{Deserialize, Serialize};

pub type Result<T, E = String> = std::result::Result<T, E>;

/// Refusals are explicit; protocol/representation errors never imply invalidity.
#[derive(Debug, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum InvalidCode {
    FieldEncoding,
    PointEncoding,
    ProofEncoding,
    ProofLength,
    SmallOrder,
    Identity,
    Flags,
}

#[derive(Debug)]
pub enum VerifyError {
    Invalid { code: InvalidCode, site: &'static str, index: Option<usize> },
    Unsupported(&'static str),
    Operational(&'static str),
    Provider(String),
}

impl From<String> for VerifyError {
    fn from(error: String) -> Self { Self::Provider(error) }
}
impl From<&str> for VerifyError {
    fn from(error: &str) -> Self { Self::Provider(error.to_owned()) }
}
pub type VerifyResult<T> = std::result::Result<T, VerifyError>;

pub fn invalid(code: InvalidCode, site: &'static str, index: Option<usize>) -> VerifyError {
    VerifyError::Invalid { code, site, index }
}

pub fn bytes<const N: usize>(hex: &str) -> Result<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(hex, &mut out).map_err(|_| format!("expected {N} bytes"))?;
    Ok(out)
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    pub message: String,
    pub signature: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Spend {
    pub cv: String,
    pub nf: String,
    pub rk: String,
    pub proof: String,
    pub auth: Signature,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    pub cv: String,
    pub cmu: String,
    pub epk: String,
    pub proof: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Sapling {
    pub balance: i64,
    pub anchor: Option<String>,
    pub spends: Vec<Spend>,
    pub outputs: Vec<Output>,
    pub binding: Signature,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Action {
    pub cv: String,
    pub nf: String,
    pub rk: String,
    pub cmx: String,
    pub epk: String,
    pub auth: Signature,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Protocol {
    pub balance: i64,
    pub anchor: String,
    pub flags: u8,
    pub actions: Vec<Action>,
    pub proof: String,
    pub binding: Signature,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "camelCase")]
pub enum Arguments {
    Proof {
        instances: Vec<Vec<String>>,
        proof: String,
    },
    Signature {
        key: String,
        message: String,
        signature: String,
    },
}

#[derive(Serialize)]
pub struct Receipt {
    pub role: &'static str,
    pub index: Option<usize>,
    pub args: Arguments,
    pub accepted: bool,
}

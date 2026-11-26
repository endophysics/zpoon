use thiserror::Error;

#[derive(Clone, Debug, Error, Eq, PartialEq)]
pub enum ProtocolError {
    #[error("invalid {field} limit {value}; maximum is {maximum}")]
    InvalidLimit {
        field: &'static str,
        value: usize,
        maximum: usize,
    },
    #[error("{kind} count {value} is outside {minimum}..={maximum}")]
    InvalidCount {
        kind: &'static str,
        value: usize,
        minimum: usize,
        maximum: usize,
    },
    #[error("{kind} exceeds the configured maximum: {actual} > {maximum}")]
    LimitExceeded {
        kind: &'static str,
        actual: usize,
        maximum: usize,
    },
    #[error("message is too large: {actual} bytes exceeds {maximum}")]
    FileTooLarge { actual: usize, maximum: usize },
    #[error("unsupported protocol version {0}")]
    UnsupportedVersion(u32),
    #[error("unsupported operation {0}")]
    UnsupportedOperation(u32),
    #[error("invalid {message_kind} magic")]
    InvalidMagic { message_kind: &'static str },
    #[error("truncated {field}")]
    Truncated { field: &'static str },
    #[error("length arithmetic overflow while reading {field}")]
    LengthOverflow { field: &'static str },
    #[error("duplicate record ID {0}")]
    DuplicateRecordId(u32),
    #[error("message has trailing bytes")]
    TrailingBytes,
    #[error("invalid result code {0}")]
    InvalidResultCode(u32),
    #[error("response {field} does not match the request")]
    ResponseMismatch { field: &'static str },
    #[error("operation {operation} record {record_id} has invalid {field}")]
    InvalidRecord {
        operation: u32,
        record_id: u32,
        field: &'static str,
    },
}

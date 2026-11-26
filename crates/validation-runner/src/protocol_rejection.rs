use crate::process::{FailureClass, Invocation};

/// A documented application-level malformed-protocol rejection.
///
/// `process::supervise` records any ordinary nonzero exit as
/// `CandidateFailure`. That wrapper classification remains valid; this type
/// recognizes the narrow, documented exit-2 exception without treating a
/// crash, setup failure, timeout, I/O failure, or output-limit failure as a
/// protocol decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeliberateRejection {
    Protocol,
}

/// Classify an invocation as a documented protocol rejection only when its
/// complete observable contract is present.
pub(crate) fn classify(
    invocation: &Invocation,
    protocol_prefix: &[u8],
) -> Option<DeliberateRejection> {
    if invocation.exit_code != Some(2)
        || invocation.signal.is_some()
        || invocation.response.is_some()
        || !matches!(
            invocation.failure,
            None | Some(FailureClass::CandidateFailure)
        )
    {
        return None;
    }
    has_protocol_diagnostic(&invocation.stdout, protocol_prefix)
        .then_some(DeliberateRejection::Protocol)
        .or_else(|| {
            has_protocol_diagnostic(&invocation.stderr, protocol_prefix)
                .then_some(DeliberateRejection::Protocol)
        })
}

fn has_protocol_diagnostic(log: &[u8], prefix: &[u8]) -> bool {
    log.split(|byte| *byte == b'\n' || *byte == b'\r')
        .any(|line| line.starts_with(prefix))
}

use sha2::{Digest, Sha256};

use crate::{
    BlockView, Limits, Prevout, ProtocolError, Request, RequestRecord, Response, ResponseRecord,
    RuleResult, TransactionView,
};

pub const PROTOCOL_VERSION: u32 = 1;
pub const OPERATION_ECHO: u32 = 0;
pub const OPERATION_COINBASE_LAYOUT: u32 = 1;
pub const REQUEST_MAGIC: [u8; 4] = *b"BZCQ";
pub const RESPONSE_MAGIC: [u8; 4] = *b"BZCR";
pub const HEADER_BYTES: usize = 48;
const REQUEST_RECORD_PREFIX_BYTES: usize = 8;
const RESPONSE_RECORD_PREFIX_BYTES: usize = 12;
const PREVOUT_BYTES: usize = 36;

pub fn encode_request(
    operation: u32,
    records: &[RequestRecord],
    limits: &Limits,
) -> Result<Vec<u8>, ProtocolError> {
    limits.validate()?;
    let message_bytes = validate_request_records(operation, records, limits)?;

    let digest = request_digest(operation, records)?;

    let mut encoded = Vec::with_capacity(message_bytes);
    encoded.extend_from_slice(&REQUEST_MAGIC);
    push_u32(&mut encoded, PROTOCOL_VERSION);
    push_u32(&mut encoded, operation);
    encoded.extend_from_slice(&digest);
    push_u32(&mut encoded, count_as_u32(records.len(), "request record")?);
    for record in records {
        push_u32(&mut encoded, record.id);
        push_u32(
            &mut encoded,
            count_as_u32(record.payload.len(), "request payload byte")?,
        );
        encoded.extend_from_slice(&record.payload);
    }

    Ok(encoded)
}

pub fn decode_request(bytes: &[u8], limits: &Limits) -> Result<Request, ProtocolError> {
    limits.validate()?;
    ensure_file_limit(bytes.len(), limits)?;

    let mut cursor = Cursor::new(bytes);
    let magic = cursor.take(4, "request magic")?;
    if magic != REQUEST_MAGIC {
        return Err(ProtocolError::InvalidMagic {
            message_kind: "request",
        });
    }

    let version = cursor.read_u32("request version")?;
    if version != PROTOCOL_VERSION {
        return Err(ProtocolError::UnsupportedVersion(version));
    }

    let operation = cursor.read_u32("request operation")?;
    validate_operation(operation)?;
    let digest = cursor.read_array_32("request digest")?;
    let count = count_as_usize(cursor.read_u32("request record count")?, "request record")?;
    validate_count("request record", count, 1, limits.max_cases)?;

    let mut records: Vec<RequestRecord> = Vec::with_capacity(count);
    let mut total_inputs = 0usize;
    for _ in 0..count {
        let id = cursor.read_u32("request record ID")?;
        if records.iter().any(|record| record.id == id) {
            return Err(ProtocolError::DuplicateRecordId(id));
        }

        let payload_len = count_as_usize(
            cursor.read_u32("request payload length")?,
            "request payload byte",
        )?;
        let payload = cursor.take(payload_len, "request payload")?;
        if operation == OPERATION_COINBASE_LAYOUT {
            let input_count = validate_block_wire(payload, limits)?;
            total_inputs = checked_add(
                total_inputs,
                input_count,
                "aggregate transparent input count",
            )?;
            if total_inputs > limits.max_total_inputs {
                return Err(ProtocolError::LimitExceeded {
                    kind: "aggregate transparent input count",
                    actual: total_inputs,
                    maximum: limits.max_total_inputs,
                });
            }
        }
        records.push(RequestRecord {
            id,
            payload: payload.to_vec(),
        });
    }
    cursor.finish()?;

    let request_bytes = request_message_bytes(&records)?;
    ensure_file_limit(request_bytes, limits)?;
    ensure_echo_response_fits(operation, request_bytes, records.len(), limits)?;

    Ok(Request {
        operation,
        digest,
        records,
    })
}

pub fn encode_response(
    request: &Request,
    records: &[ResponseRecord],
    limits: &Limits,
) -> Result<Vec<u8>, ProtocolError> {
    limits.validate()?;
    validate_request(request, limits)?;
    validate_response_records(request, records, limits)?;

    let message_bytes = response_message_bytes(records)?;
    ensure_file_limit(message_bytes, limits)?;

    let mut encoded = Vec::with_capacity(message_bytes);
    encoded.extend_from_slice(&RESPONSE_MAGIC);
    push_u32(&mut encoded, PROTOCOL_VERSION);
    push_u32(&mut encoded, request.operation);
    encoded.extend_from_slice(&request.digest);
    push_u32(
        &mut encoded,
        count_as_u32(records.len(), "response record")?,
    );
    for record in records {
        push_u32(&mut encoded, record.id);
        push_u32(&mut encoded, record.result_code);
        push_u32(
            &mut encoded,
            count_as_u32(record.output.len(), "response output byte")?,
        );
        encoded.extend_from_slice(&record.output);
    }

    Ok(encoded)
}

pub fn decode_response(
    bytes: &[u8],
    expected: &Request,
    limits: &Limits,
) -> Result<Response, ProtocolError> {
    limits.validate()?;
    ensure_file_limit(bytes.len(), limits)?;
    validate_request(expected, limits)?;

    let mut cursor = Cursor::new(bytes);
    let magic = cursor.take(4, "response magic")?;
    if magic != RESPONSE_MAGIC {
        return Err(ProtocolError::InvalidMagic {
            message_kind: "response",
        });
    }

    let version = cursor.read_u32("response version")?;
    if version != PROTOCOL_VERSION {
        return Err(ProtocolError::UnsupportedVersion(version));
    }

    let operation = cursor.read_u32("response operation")?;
    if operation != expected.operation {
        return Err(ProtocolError::ResponseMismatch { field: "operation" });
    }

    let digest = cursor.read_array_32("response digest")?;
    if digest != expected.digest {
        return Err(ProtocolError::ResponseMismatch { field: "digest" });
    }

    let count = count_as_usize(cursor.read_u32("response record count")?, "response record")?;
    validate_count("response record", count, 1, limits.max_cases)?;
    if count != expected.records.len() {
        return Err(ProtocolError::ResponseMismatch {
            field: "record count",
        });
    }
    let mut records = Vec::with_capacity(count);
    for expected_record in &expected.records {
        let id = cursor.read_u32("response record ID")?;
        if id != expected_record.id {
            return Err(ProtocolError::ResponseMismatch { field: "record ID" });
        }
        let result_code = cursor.read_u32("response result code")?;
        let output_len = count_as_usize(
            cursor.read_u32("response output length")?,
            "response output byte",
        )?;

        let output = match expected.operation {
            OPERATION_ECHO => {
                if result_code != RuleResult::Pass.as_u32() {
                    return Err(ProtocolError::InvalidRecord {
                        operation: expected.operation,
                        record_id: id,
                        field: "echo result code",
                    });
                }
                if output_len != expected_record.payload.len() {
                    return Err(ProtocolError::InvalidRecord {
                        operation: expected.operation,
                        record_id: id,
                        field: "echo output length",
                    });
                }
                let output = cursor.take(output_len, "response output")?;
                if output != expected_record.payload {
                    return Err(ProtocolError::InvalidRecord {
                        operation: expected.operation,
                        record_id: id,
                        field: "echo output",
                    });
                }
                output.to_vec()
            }
            OPERATION_COINBASE_LAYOUT => {
                RuleResult::try_from(result_code)?;
                if output_len != 0 {
                    return Err(ProtocolError::InvalidRecord {
                        operation: expected.operation,
                        record_id: id,
                        field: "coinbase-layout output",
                    });
                }
                Vec::new()
            }
            _ => return Err(ProtocolError::UnsupportedOperation(expected.operation)),
        };
        records.push(ResponseRecord {
            id,
            result_code,
            output,
        });
    }
    cursor.finish()?;

    Ok(Response {
        operation,
        digest,
        records,
    })
}

pub fn encode_block(block: &BlockView, limits: &Limits) -> Result<Vec<u8>, ProtocolError> {
    limits.validate()?;
    let block_bytes = block_encoded_bytes(block, limits)?;
    ensure_file_limit(block_bytes, limits)?;

    let mut encoded = Vec::with_capacity(block_bytes);
    push_u32(
        &mut encoded,
        count_as_u32(block.transactions.len(), "block transaction")?,
    );
    for transaction in &block.transactions {
        push_u32(
            &mut encoded,
            count_as_u32(transaction.transparent_inputs.len(), "transparent input")?,
        );
        for input in &transaction.transparent_inputs {
            encoded.extend_from_slice(&input.hash_bytes);
            push_u32(&mut encoded, input.output_index);
        }
    }

    Ok(encoded)
}

pub fn decode_block(bytes: &[u8], limits: &Limits) -> Result<BlockView, ProtocolError> {
    limits.validate()?;
    ensure_file_limit(bytes.len(), limits)?;

    let mut cursor = Cursor::new(bytes);
    let transaction_count = count_as_usize(
        cursor.read_u32("block transaction count")?,
        "block transaction",
    )?;
    validate_count(
        "block transaction",
        transaction_count,
        0,
        limits.max_transactions,
    )?;

    let mut transactions = Vec::with_capacity(transaction_count);
    for _ in 0..transaction_count {
        let input_count = count_as_usize(
            cursor.read_u32("transparent input count")?,
            "transparent input",
        )?;
        validate_count("transparent input", input_count, 0, limits.max_inputs)?;

        let mut transparent_inputs = Vec::with_capacity(input_count);
        for _ in 0..input_count {
            let hash_bytes = cursor.read_array_32("previous outpoint hash")?;
            let output_index = cursor.read_u32("previous outpoint index")?;
            transparent_inputs.push(Prevout {
                hash_bytes,
                output_index,
            });
        }
        transactions.push(TransactionView { transparent_inputs });
    }
    cursor.finish()?;

    Ok(BlockView { transactions })
}

fn validate_request(request: &Request, limits: &Limits) -> Result<(), ProtocolError> {
    validate_request_records(request.operation, &request.records, limits).map(|_| ())
}

fn validate_request_records(
    operation: u32,
    records: &[RequestRecord],
    limits: &Limits,
) -> Result<usize, ProtocolError> {
    validate_operation(operation)?;
    validate_count("request record", records.len(), 1, limits.max_cases)?;

    let mut total_inputs = 0usize;
    for (index, record) in records.iter().enumerate() {
        if records[..index]
            .iter()
            .any(|previous| previous.id == record.id)
        {
            return Err(ProtocolError::DuplicateRecordId(record.id));
        }
        if operation == OPERATION_COINBASE_LAYOUT {
            let input_count = validate_block_wire(&record.payload, limits)?;
            total_inputs = checked_add(
                total_inputs,
                input_count,
                "aggregate transparent input count",
            )?;
            if total_inputs > limits.max_total_inputs {
                return Err(ProtocolError::LimitExceeded {
                    kind: "aggregate transparent input count",
                    actual: total_inputs,
                    maximum: limits.max_total_inputs,
                });
            }
        }
    }

    let request_bytes = request_message_bytes(records)?;
    ensure_file_limit(request_bytes, limits)?;
    ensure_echo_response_fits(operation, request_bytes, records.len(), limits)?;
    Ok(request_bytes)
}

fn validate_response_records(
    request: &Request,
    records: &[ResponseRecord],
    limits: &Limits,
) -> Result<(), ProtocolError> {
    validate_count("response record", records.len(), 1, limits.max_cases)?;
    if records.len() != request.records.len() {
        return Err(ProtocolError::ResponseMismatch {
            field: "record count",
        });
    }

    for (request_record, response_record) in request.records.iter().zip(records) {
        if response_record.id != request_record.id {
            return Err(ProtocolError::ResponseMismatch { field: "record ID" });
        }

        match request.operation {
            OPERATION_ECHO => {
                if response_record.result_code != RuleResult::Pass.as_u32() {
                    return Err(ProtocolError::InvalidRecord {
                        operation: request.operation,
                        record_id: response_record.id,
                        field: "echo result code",
                    });
                }
                if response_record.output != request_record.payload {
                    return Err(ProtocolError::InvalidRecord {
                        operation: request.operation,
                        record_id: response_record.id,
                        field: "echo output",
                    });
                }
            }
            OPERATION_COINBASE_LAYOUT => {
                RuleResult::try_from(response_record.result_code)?;
                if !response_record.output.is_empty() {
                    return Err(ProtocolError::InvalidRecord {
                        operation: request.operation,
                        record_id: response_record.id,
                        field: "coinbase-layout output",
                    });
                }
            }
            _ => return Err(ProtocolError::UnsupportedOperation(request.operation)),
        }
    }

    Ok(())
}

fn validate_operation(operation: u32) -> Result<(), ProtocolError> {
    match operation {
        OPERATION_ECHO | OPERATION_COINBASE_LAYOUT => Ok(()),
        _ => Err(ProtocolError::UnsupportedOperation(operation)),
    }
}

fn validate_block_wire(payload: &[u8], limits: &Limits) -> Result<usize, ProtocolError> {
    let mut cursor = Cursor::new(payload);
    let transaction_count = count_as_usize(
        cursor.read_u32("block transaction count")?,
        "block transaction",
    )?;
    validate_count(
        "block transaction",
        transaction_count,
        0,
        limits.max_transactions,
    )?;

    let mut total_inputs = 0usize;
    for _ in 0..transaction_count {
        let input_count = count_as_usize(
            cursor.read_u32("transparent input count")?,
            "transparent input",
        )?;
        validate_count("transparent input", input_count, 0, limits.max_inputs)?;
        total_inputs = checked_add(total_inputs, input_count, "block transparent input count")?;
        let input_bytes =
            input_count
                .checked_mul(PREVOUT_BYTES)
                .ok_or(ProtocolError::LengthOverflow {
                    field: "transparent input bytes",
                })?;
        cursor.take(input_bytes, "transparent input")?;
    }
    cursor.finish()?;
    Ok(total_inputs)
}

fn block_encoded_bytes(block: &BlockView, limits: &Limits) -> Result<usize, ProtocolError> {
    validate_count(
        "block transaction",
        block.transactions.len(),
        0,
        limits.max_transactions,
    )?;

    let mut bytes = 4usize;
    for transaction in &block.transactions {
        validate_count(
            "transparent input",
            transaction.transparent_inputs.len(),
            0,
            limits.max_inputs,
        )?;
        let input_bytes = transaction
            .transparent_inputs
            .len()
            .checked_mul(PREVOUT_BYTES)
            .ok_or(ProtocolError::LengthOverflow {
                field: "transparent input bytes",
            })?;
        bytes = checked_add(bytes, 4, "block transaction length")?;
        bytes = checked_add(bytes, input_bytes, "block transaction length")?;
    }
    Ok(bytes)
}

fn ensure_echo_response_fits(
    operation: u32,
    request_bytes: usize,
    record_count: usize,
    limits: &Limits,
) -> Result<(), ProtocolError> {
    if operation != OPERATION_ECHO {
        return Ok(());
    }

    let response_overhead = record_count
        .checked_mul(4)
        .ok_or(ProtocolError::LengthOverflow {
            field: "echo response overhead",
        })?;
    let response_bytes = checked_add(request_bytes, response_overhead, "echo response length")?;
    ensure_file_limit(response_bytes, limits)
}

fn request_message_bytes(records: &[RequestRecord]) -> Result<usize, ProtocolError> {
    let mut bytes = HEADER_BYTES;
    for record in records {
        bytes = checked_add(bytes, REQUEST_RECORD_PREFIX_BYTES, "request record length")?;
        bytes = checked_add(bytes, record.payload.len(), "request record length")?;
    }
    Ok(bytes)
}

fn response_message_bytes(records: &[ResponseRecord]) -> Result<usize, ProtocolError> {
    let mut bytes = HEADER_BYTES;
    for record in records {
        bytes = checked_add(
            bytes,
            RESPONSE_RECORD_PREFIX_BYTES,
            "response record length",
        )?;
        bytes = checked_add(bytes, record.output.len(), "response record length")?;
    }
    Ok(bytes)
}

fn request_digest(operation: u32, records: &[RequestRecord]) -> Result<[u8; 32], ProtocolError> {
    let count = count_as_u32(records.len(), "request record")?;
    let mut digest = Sha256::new();
    digest.update(PROTOCOL_VERSION.to_le_bytes());
    digest.update(operation.to_le_bytes());
    digest.update(count.to_le_bytes());
    for record in records {
        digest.update(record.id.to_le_bytes());
        digest.update(count_as_u32(record.payload.len(), "request payload byte")?.to_le_bytes());
        digest.update(&record.payload);
    }
    Ok(digest.finalize().into())
}

fn validate_count(
    kind: &'static str,
    value: usize,
    minimum: usize,
    maximum: usize,
) -> Result<(), ProtocolError> {
    if value < minimum || value > maximum {
        return Err(ProtocolError::InvalidCount {
            kind,
            value,
            minimum,
            maximum,
        });
    }
    Ok(())
}

fn ensure_file_limit(bytes: usize, limits: &Limits) -> Result<(), ProtocolError> {
    if bytes > limits.max_file_bytes {
        return Err(ProtocolError::FileTooLarge {
            actual: bytes,
            maximum: limits.max_file_bytes,
        });
    }
    Ok(())
}

fn checked_add(left: usize, right: usize, field: &'static str) -> Result<usize, ProtocolError> {
    left.checked_add(right)
        .ok_or(ProtocolError::LengthOverflow { field })
}

fn count_as_u32(value: usize, kind: &'static str) -> Result<u32, ProtocolError> {
    u32::try_from(value).map_err(|_| ProtocolError::LimitExceeded {
        kind,
        actual: value,
        maximum: usize::try_from(u32::MAX).unwrap_or(usize::MAX),
    })
}

fn count_as_usize(value: u32, _kind: &'static str) -> Result<usize, ProtocolError> {
    // Every supported target can represent u32 as usize; keeping this checked
    // makes the boundary explicit for any future smaller target.
    usize::try_from(value).map_err(|_| ProtocolError::LengthOverflow { field: "u32 count" })
}

fn push_u32(target: &mut Vec<u8>, value: u32) {
    target.extend_from_slice(&value.to_le_bytes());
}

struct Cursor<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    fn take(&mut self, length: usize, field: &'static str) -> Result<&'a [u8], ProtocolError> {
        let end = self
            .position
            .checked_add(length)
            .ok_or(ProtocolError::LengthOverflow { field })?;
        if end > self.bytes.len() {
            return Err(ProtocolError::Truncated { field });
        }
        let value = &self.bytes[self.position..end];
        self.position = end;
        Ok(value)
    }

    fn read_u32(&mut self, field: &'static str) -> Result<u32, ProtocolError> {
        let bytes: [u8; 4] = self
            .take(4, field)?
            .try_into()
            .map_err(|_| ProtocolError::Truncated { field })?;
        Ok(u32::from_le_bytes(bytes))
    }

    fn read_array_32(&mut self, field: &'static str) -> Result<[u8; 32], ProtocolError> {
        self.take(32, field)?
            .try_into()
            .map_err(|_| ProtocolError::Truncated { field })
    }

    fn finish(self) -> Result<(), ProtocolError> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err(ProtocolError::TrailingBytes)
        }
    }
}

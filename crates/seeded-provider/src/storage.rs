use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
    path::Path,
    time::Duration,
};

use rusqlite::{
    params, Connection, OpenFlags, OptionalExtension, Transaction, TransactionBehavior,
};
use validation_core::seeded_wire::{
    decode_commit, decode_plan, decode_preparation, decode_transition, encode_changes,
    AcceptedTransition, Block, Change, CommitRecord, Digest, KernelError, OutPoint, ParentId,
    PreparationInput, ReadEntry, Snapshot, Utxo,
};

const SEED_VIEW_GENERATION: u64 = 0;
const PREPARED: i64 = 0;
const FINALIZED: i64 = 1;
const CONSUMED: i64 = 2;
const MAX_MONEY: i64 = 2_100_000_000_000_000;
const MAX_HEIGHT: u32 = 2_147_483_647;
const STATE_KEY_BITS: usize = 288;
const STORAGE_SCHEMA_VERSION: i64 = 2;

type StoredIndexNode = (
    Option<i64>,
    Option<i64>,
    Option<Vec<u8>>,
    Option<u32>,
    Option<i64>,
    Option<Vec<u8>>,
    Option<u32>,
    Option<i64>,
);

/// Errors whose variants are safe to present as state-operation outcomes.
#[derive(Debug)]
pub enum StoreError {
    AlreadyInitialized,
    NotInitialized,
    UnknownView,
    DuplicatePoint,
    InvalidSeed(String),
    IncompatibleSchema(String),
    OperationalLimit(String),
    TicketMissing,
    TicketNotFinalized,
    TicketConsumed,
    StaleParent,
    NativeWorker(String),
    NativeProtocol(String),
    Kernel(KernelError),
    Corrupt(String),
    Sql(rusqlite::Error),
}

impl fmt::Display for StoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AlreadyInitialized => write!(formatter, "database is already initialized"),
            Self::NotInitialized => write!(formatter, "database has not been initialized"),
            Self::UnknownView => write!(formatter, "requested immutable view is unavailable"),
            Self::DuplicatePoint => write!(formatter, "duplicate outpoint in requested footprint"),
            Self::InvalidSeed(reason) => write!(formatter, "invalid seed: {reason}"),
            Self::IncompatibleSchema(reason) => {
                write!(formatter, "seeded storage schema is incompatible: {reason}")
            }
            Self::OperationalLimit(reason) => {
                write!(formatter, "seeded storage operational limit exceeded: {reason}")
            }
            Self::TicketMissing => write!(formatter, "prepared token is unavailable"),
            Self::TicketNotFinalized => {
                write!(formatter, "prepared token has no accepted transition")
            }
            Self::TicketConsumed => write!(formatter, "prepared token has already been consumed"),
            Self::StaleParent => write!(
                formatter,
                "active parent changed or stored state is inconsistent"
            ),
            Self::NativeWorker(reason) => {
                write!(formatter, "native worker operation failed: {reason}")
            }
            Self::NativeProtocol(reason) => {
                write!(formatter, "native protocol operation failed: {reason}")
            }
            Self::Kernel(error) => write!(formatter, "native kernel rejected with {error:?}"),
            Self::Corrupt(reason) => write!(formatter, "persistent seeded state is corrupt: {reason}"),
            Self::Sql(error) => error.fmt(formatter),
        }
    }
}

impl Error for StoreError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Sql(error) => Some(error),
            _ => None,
        }
    }
}

impl From<rusqlite::Error> for StoreError {
    fn from(error: rusqlite::Error) -> Self {
        Self::Sql(error)
    }
}

type StoreResult<T> = std::result::Result<T, StoreError>;

/// A canonical ticket saved after native preparation, before finalization or commit.
#[derive(Clone, Debug)]
pub struct PreparedTicket {
    pub input: PreparationInput,
    pub plan: validation_core::seeded_wire::Plan,
    pub acceptance: Option<AcceptedTransition>,
}

/// The state selected for a SQL compare-and-swap operation.
#[derive(Clone, Debug)]
pub struct CommitWork {
    pub current: ParentId,
    pub input: PreparationInput,
    pub transition: AcceptedTransition,
}

/// Durable SQLite MVCC store. Each immutable view roots a copy-on-write binary
/// outpoint trie, so any view lookup visits at most 289 indexed nodes.
pub struct Store {
    connection: Connection,
}

impl Store {
    pub fn open(path: &Path) -> StoreResult<Self> {
        let connection = Connection::open_with_flags(
            path,
            OpenFlags::SQLITE_OPEN_READ_WRITE
                | OpenFlags::SQLITE_OPEN_CREATE
                | OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )?;
        connection.busy_timeout(Duration::from_secs(15))?;
        connection.pragma_update(None, "foreign_keys", "ON")?;
        connection.pragma_update(None, "journal_mode", "WAL")?;
        connection.pragma_update(None, "synchronous", "FULL")?;
        let mut store = Self { connection };
        store.create_schema()?;
        Ok(store)
    }

    fn create_schema(&mut self) -> StoreResult<()> {
        let has_schema = table_exists(&self.connection, "seeded_v2_schema")?;
        if has_schema {
            let version: Option<i64> = self
                .connection
                .query_row(
                    "SELECT version FROM seeded_v2_schema WHERE singleton = 1",
                    [],
                    |row| row.get(0),
                )
                .optional()?;
            if version != Some(STORAGE_SCHEMA_VERSION) {
                return Err(StoreError::IncompatibleSchema(format!(
                    "expected version {STORAGE_SCHEMA_VERSION}, found {}",
                    version
                        .map(|version| version.to_string())
                        .unwrap_or_else(|| "no version row".into())
                )));
            }
            return verify_schema(&self.connection);
        }
        if has_user_tables(&self.connection)? {
            return Err(StoreError::IncompatibleSchema(
                "database has user tables but not this seeded storage schema".into(),
            ));
        }
        let transaction = self
            .connection
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        transaction.execute_batch(
            "
            CREATE TABLE seeded_v2_schema (
                singleton INTEGER PRIMARY KEY CHECK(singleton = 1),
                version INTEGER NOT NULL
            ) WITHOUT ROWID;

            CREATE TABLE seeded_v2_state_nodes (
                id INTEGER PRIMARY KEY,
                left_id INTEGER REFERENCES seeded_v2_state_nodes(id),
                right_id INTEGER REFERENCES seeded_v2_state_nodes(id),
                point_hash BLOB CHECK(point_hash IS NULL OR length(point_hash) = 32),
                point_index INTEGER CHECK(point_index IS NULL OR point_index BETWEEN 0 AND 4294967295),
                value INTEGER,
                script BLOB,
                origin_height INTEGER,
                coinbase INTEGER,
                CHECK(
                    (point_hash IS NULL AND point_index IS NULL
                     AND value IS NULL AND script IS NULL AND origin_height IS NULL AND coinbase IS NULL
                     AND (left_id IS NOT NULL OR right_id IS NOT NULL))
                    OR
                    (point_hash IS NOT NULL AND point_index IS NOT NULL
                     AND value BETWEEN 0 AND 2100000000000000
                     AND script IS NOT NULL
                     AND origin_height BETWEEN 1 AND 2147483647
                     AND coinbase IN (0, 1)
                     AND left_id IS NULL AND right_id IS NULL)
                )
            );

            CREATE TABLE seeded_v2_views (
                id INTEGER PRIMARY KEY,
                parent_id INTEGER REFERENCES seeded_v2_views(id),
                state_root INTEGER REFERENCES seeded_v2_state_nodes(id),
                network INTEGER NOT NULL CHECK(network BETWEEN 0 AND 255),
                block_hash BLOB NOT NULL CHECK(length(block_hash) = 32),
                height INTEGER NOT NULL CHECK(height BETWEEN 1 AND 2147483647),
                commitment BLOB NOT NULL UNIQUE CHECK(length(commitment) = 32),
                created_generation BLOB NOT NULL CHECK(length(created_generation) = 8)
            );

            CREATE TABLE seeded_v2_active (
                singleton INTEGER PRIMARY KEY CHECK(singleton = 1),
                view_id INTEGER NOT NULL REFERENCES seeded_v2_views(id),
                generation BLOB NOT NULL CHECK(length(generation) = 8)
            );

            CREATE TABLE seeded_v2_view_rows (
                view_id INTEGER NOT NULL REFERENCES seeded_v2_views(id),
                point_hash BLOB NOT NULL CHECK(length(point_hash) = 32),
                point_index INTEGER NOT NULL CHECK(point_index BETWEEN 0 AND 4294967295),
                has_value INTEGER NOT NULL CHECK(has_value IN (0, 1)),
                value INTEGER,
                script BLOB,
                origin_height INTEGER,
                coinbase INTEGER,
                PRIMARY KEY(view_id, point_hash, point_index),
                CHECK(
                    (has_value = 0 AND value IS NULL AND script IS NULL
                     AND origin_height IS NULL AND coinbase IS NULL)
                    OR
                    (has_value = 1 AND value BETWEEN 0 AND 2100000000000000
                     AND script IS NOT NULL
                     AND origin_height BETWEEN 1 AND 2147483647
                     AND coinbase IN (0, 1))
                )
            ) WITHOUT ROWID;

            CREATE TABLE seeded_v2_tickets (
                token BLOB PRIMARY KEY CHECK(length(token) = 32),
                input BLOB NOT NULL,
                plan BLOB NOT NULL,
                acceptance BLOB,
                state INTEGER NOT NULL CHECK(state IN (0, 1, 2)),
                CHECK((state = 0 AND acceptance IS NULL) OR (state IN (1, 2) AND acceptance IS NOT NULL))
            ) WITHOUT ROWID;

            CREATE TABLE seeded_v2_commits (
                view_id INTEGER PRIMARY KEY REFERENCES seeded_v2_views(id),
                token BLOB NOT NULL UNIQUE REFERENCES seeded_v2_tickets(token),
                input BLOB NOT NULL,
                record BLOB NOT NULL,
                changes BLOB NOT NULL,
                undo BLOB NOT NULL
            );
            ",
        )?;
        transaction.execute(
            "INSERT INTO seeded_v2_schema(singleton, version) VALUES(1, ?1)",
            [STORAGE_SCHEMA_VERSION],
        )?;
        transaction.commit()?;
        Ok(())
    }

    /// Seeds the one base view. The caller supplies a content-derived commitment,
    /// which is persisted rather than accepting the request's commitment label.
    pub fn initialize(
        &mut self,
        mut parent: ParentId,
        entries: &[ReadEntry],
        seed_commitment: Digest,
    ) -> StoreResult<ParentId> {
        let transaction = self
            .connection
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        if transaction
            .query_row(
                "SELECT 1 FROM seeded_v2_active WHERE singleton = 1",
                [],
                |_| Ok(()),
            )
            .optional()?
            .is_some()
        {
            return Err(StoreError::AlreadyInitialized);
        }
        validate_initial_parent(&parent)?;
        validate_seed(&parent, entries)?;
        let mut state_root = None;
        for entry in entries {
            if let Some(utxo) = &entry.value {
                state_root = update_state_root(&transaction, state_root, &entry.point, Some(utxo))?;
            }
        }
        parent.commitment = seed_commitment;
        parent.generation = SEED_VIEW_GENERATION;
        let view_id = insert_view(
            &transaction,
            None,
            state_root,
            &parent,
            SEED_VIEW_GENERATION,
        )?;
        for entry in entries {
            if entry.value.is_some() {
                insert_row(&transaction, view_id, entry)?;
            }
        }
        transaction.execute(
            "INSERT INTO seeded_v2_active(singleton, view_id, generation) VALUES(1, ?1, ?2)",
            params![view_id, generation_bytes(parent.generation).as_slice()],
        )?;
        transaction.commit()?;
        Ok(parent)
    }

    /// Returns a fixed read transaction's active parent and exactly the touched
    /// footprint of `block`; it never enumerates an entire UTXO view.
    pub fn active_snapshot_for_block(&mut self, block: &Block) -> StoreResult<Snapshot> {
        let points = block_footprint(block)?;
        self.snapshot_inner(None, &points)
    }

    /// Selects the current view for `None`, or an immutable historical view for a
    /// commitment. Explicit historical views retain their creation epoch.
    pub fn snapshot(&mut self, view: Option<Digest>, points: &[OutPoint]) -> StoreResult<Snapshot> {
        ensure_unique_points(points)?;
        self.snapshot_inner(view, points)
    }

    fn snapshot_inner(
        &mut self,
        view: Option<Digest>,
        points: &[OutPoint],
    ) -> StoreResult<Snapshot> {
        let transaction = self
            .connection
            .transaction_with_behavior(TransactionBehavior::Deferred)?;
        let (view_id, identity) = match view {
            None => active_identity(&transaction)?,
            Some(commitment) => historical_identity(&transaction, &commitment)?,
        };
        let state_root = view_state_root(&transaction, view_id)?;
        let mut entries = Vec::with_capacity(points.len());
        for point in points {
            entries.push(ReadEntry {
                point: point.clone(),
                value: lookup(&transaction, state_root, point)?,
            });
        }
        transaction.commit()?;
        Ok(Snapshot { identity, entries })
    }

    pub fn store_prepared(&mut self, token: Digest, input: &[u8], plan: &[u8]) -> StoreResult<()> {
        let changed = self.connection.execute(
            "INSERT INTO seeded_v2_tickets(token, input, plan, acceptance, state)
             VALUES(?1, ?2, ?3, NULL, ?4)
             ON CONFLICT(token) DO NOTHING",
            params![token.as_slice(), input, plan, PREPARED],
        )?;
        if changed == 0 {
            let (stored_input, stored_plan): (Vec<u8>, Vec<u8>) = self.connection.query_row(
                "SELECT input, plan FROM seeded_v2_tickets WHERE token = ?1",
                params![token.as_slice()],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )?;
            if stored_input != input || stored_plan != plan {
                return Err(StoreError::Corrupt(
                    "content token resolves to different canonical preparation bytes".into(),
                ));
            }
        }
        Ok(())
    }

    pub fn prepared_ticket(&self, token: &Digest) -> StoreResult<PreparedTicket> {
        let (input, plan, acceptance): (Vec<u8>, Vec<u8>, Option<Vec<u8>>) = self
            .connection
            .query_row(
                "SELECT input, plan, acceptance FROM seeded_v2_tickets WHERE token = ?1",
                params![token.as_slice()],
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
            )
            .optional()?
            .ok_or(StoreError::TicketMissing)?;
        decode_ticket(input, plan, acceptance)
    }

    /// Persists only an accepted native result. Repeated finalization returns the
    /// exact first stored acceptance rather than allowing replacement bytes.
    pub fn store_acceptance(&mut self, token: &Digest, acceptance: &[u8]) -> StoreResult<()> {
        let changed = self.connection.execute(
            "UPDATE seeded_v2_tickets SET acceptance = ?1, state = ?2
             WHERE token = ?3 AND state = ?4",
            params![acceptance, FINALIZED, token.as_slice(), PREPARED],
        )?;
        if changed == 1 {
            return Ok(());
        }
        let (stored, state): (Option<Vec<u8>>, i64) = self
            .connection
            .query_row(
                "SELECT acceptance, state FROM seeded_v2_tickets WHERE token = ?1",
                params![token.as_slice()],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )
            .optional()?
            .ok_or(StoreError::TicketMissing)?;
        match state {
            FINALIZED | CONSUMED if stored.as_deref() == Some(acceptance) => Ok(()),
            FINALIZED | CONSUMED => Err(StoreError::Corrupt(
                "an accepted token was offered replacement result bytes".into(),
            )),
            _ => Err(StoreError::Corrupt(
                "ticket state violates acceptance invariant".into(),
            )),
        }
    }

    /// Holds SQLite's writer lock through native `checkCommit`, then performs the
    /// parent/generation compare-and-swap, ordered journal write, ticket consume,
    /// and active-tip publication in one SQL transaction.
    pub fn commit<F>(&mut self, token: &Digest, check: F) -> StoreResult<CommitRecord>
    where
        F: FnOnce(CommitWork) -> StoreResult<CommitRecord>,
    {
        let transaction = self
            .connection
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let (input_bytes, _plan_bytes, acceptance_bytes, state): (
            Vec<u8>,
            Vec<u8>,
            Option<Vec<u8>>,
            i64,
        ) = transaction
            .query_row(
                "SELECT input, plan, acceptance, state FROM seeded_v2_tickets WHERE token = ?1",
                params![token.as_slice()],
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
            )
            .optional()?
            .ok_or(StoreError::TicketMissing)?;
        match state {
            PREPARED => return Err(StoreError::TicketNotFinalized),
            CONSUMED => return Err(StoreError::TicketConsumed),
            FINALIZED => {}
            _ => return Err(StoreError::Corrupt("unknown ticket state".into())),
        }
        let input = decode_preparation(&input_bytes).map_err(|error| {
            StoreError::Corrupt(format!("decoding stored preparation: {error}"))
        })?;
        let transition = decode_transition(
            acceptance_bytes
                .as_deref()
                .ok_or_else(|| StoreError::Corrupt("finalized ticket lacks acceptance".into()))?,
        )
        .map_err(|error| StoreError::Corrupt(format!("decoding stored acceptance: {error}")))?;
        let (active_view, current) = active_identity(&transaction)?;
        let record = check(CommitWork {
            current: current.clone(),
            input: input.clone(),
            transition: transition.clone(),
        })?;
        validate_commit_record(&current, &input, &transition, &record)?;
        validate_transition_state(&current, &record, &transition)?;
        validation_core::seeded_wire::reserve_undo_capacity(&input, &record)
            .map_err(StoreError::OperationalLimit)?;
        let active_root = view_state_root(&transaction, active_view)?;
        let mut staged: BTreeMap<OutPoint, Option<Utxo>> = BTreeMap::new();
        for change in &transition.plan.changes {
            let observed = match staged.get(&change.point) {
                Some(value) => value.clone(),
                None => lookup(&transaction, active_root, &change.point)?,
            };
            if observed != change.before {
                return Err(StoreError::StaleParent);
            }
            staged.insert(change.point.clone(), change.after.clone());
        }
        let mut state_root = active_root;
        for change in &transition.plan.changes {
            state_root = update_state_root(
                &transaction,
                state_root,
                &change.point,
                change.after.as_ref(),
            )?;
        }
        let new_view = insert_view(
            &transaction,
            Some(active_view),
            state_root,
            &record.committed,
            record.committed.generation,
        )?;
        for change in &transition.plan.changes {
            insert_change_row(&transaction, new_view, change)?;
        }
        let inverse = reverse_changes(&transition.plan.changes);
        let changes_bytes = encode_changes(&transition.plan.changes)
            .map_err(|error| StoreError::Corrupt(format!("encoding committed journal: {error}")))?;
        let undo_bytes = encode_changes(&inverse)
            .map_err(|error| StoreError::Corrupt(format!("encoding inverse journal: {error}")))?;
        let record_bytes = validation_core::seeded_wire::encode_commit(&record)
            .map_err(|error| StoreError::Corrupt(format!("encoding commit record: {error}")))?;
        transaction.execute(
            "INSERT INTO seeded_v2_commits(view_id, token, input, record, changes, undo)
             VALUES(?1, ?2, ?3, ?4, ?5, ?6)",
            params![
                new_view,
                token.as_slice(),
                input_bytes,
                record_bytes,
                changes_bytes,
                undo_bytes
            ],
        )?;
        let consumed = transaction.execute(
            "UPDATE seeded_v2_tickets SET state = ?1 WHERE token = ?2 AND state = ?3",
            params![CONSUMED, token.as_slice(), FINALIZED],
        )?;
        if consumed != 1 {
            return Err(StoreError::StaleParent);
        }
        let published = transaction.execute(
            "UPDATE seeded_v2_active SET view_id = ?1, generation = ?2
             WHERE singleton = 1 AND view_id = ?3 AND generation = ?4",
            params![
                new_view,
                generation_bytes(record.committed.generation).as_slice(),
                active_view,
                generation_bytes(current.generation).as_slice(),
            ],
        )?;
        if published != 1 {
            return Err(StoreError::StaleParent);
        }
        transaction.commit()?;
        Ok(record)
    }

    /// Holds the writer lock through native `checkUndo` and switches only the
    /// active logical parent. No historical row is altered and the generation
    /// comes solely from Lean's monotone undo result.
    pub fn undo<F>(
        &mut self,
        token: &Digest,
        check: F,
    ) -> StoreResult<validation_core::seeded_wire::UndoOutput>
    where
        F: FnOnce(
            ParentId,
            PreparationInput,
            CommitRecord,
        ) -> StoreResult<validation_core::seeded_wire::UndoOutput>,
    {
        let transaction = self
            .connection
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let (active_view, current) = active_identity(&transaction)?;
        let (stored_token_bytes, input_bytes, record_bytes): (Vec<u8>, Vec<u8>, Vec<u8>) =
            transaction
                .query_row(
                    "SELECT c.token, c.input, c.record FROM seeded_v2_commits c WHERE c.view_id = ?1",
                    params![active_view],
                    |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
                )
                .optional()?
                .ok_or(StoreError::StaleParent)?;
        let stored_token = digest_from_slice(&stored_token_bytes)?;
        if &stored_token != token {
            return Err(StoreError::StaleParent);
        }
        let input = decode_preparation(&input_bytes).map_err(|error| {
            StoreError::Corrupt(format!("decoding stored preparation: {error}"))
        })?;
        let record = decode_commit(&record_bytes).map_err(|error| {
            StoreError::Corrupt(format!("decoding stored commit record: {error}"))
        })?;
        if !undo_matches_view(&current, &record.committed) {
            return Err(StoreError::StaleParent);
        }
        current.generation.checked_add(1).ok_or_else(|| {
            StoreError::OperationalLimit("undo would exhaust the storage generation".into())
        })?;
        let output = check(current.clone(), input, record.clone())?;
        validate_undo_output(&current, &record, &output)?;
        let restored_view: i64 = transaction
            .query_row(
                "SELECT parent_id FROM seeded_v2_views WHERE id = ?1",
                params![active_view],
                |row| row.get(0),
            )
            .map_err(|error| StoreError::Corrupt(format!("reading active parent view: {error}")))?;

        let stored_restored =
            view_identity(&transaction, restored_view, output.restored.generation)?;
        if stored_restored.network != output.restored.network
            || stored_restored.block_hash != output.restored.block_hash
            || stored_restored.height != output.restored.height
            || stored_restored.commitment != output.restored.commitment
        {
            return Err(StoreError::StaleParent);
        }
        let published = transaction.execute(
            "UPDATE seeded_v2_active SET view_id = ?1, generation = ?2
             WHERE singleton = 1 AND view_id = ?3 AND generation = ?4",
            params![
                restored_view,
                generation_bytes(output.restored.generation).as_slice(),
                active_view,
                generation_bytes(current.generation).as_slice(),
            ],
        )?;
        if published != 1 {
            return Err(StoreError::StaleParent);
        }
        transaction.commit()?;
        Ok(output)
    }
}

fn table_exists(connection: &Connection, table: &str) -> StoreResult<bool> {
    connection
        .query_row(
            "SELECT EXISTS(
                 SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = ?1
             )",
            [table],
            |row| row.get(0),
        )
        .map_err(StoreError::from)
}

fn has_user_tables(connection: &Connection) -> StoreResult<bool> {
    connection
        .query_row(
            "SELECT EXISTS(
                 SELECT 1 FROM sqlite_schema
                 WHERE type = 'table' AND name NOT GLOB 'sqlite_*'
             )",
            [],
            |row| row.get(0),
        )
        .map_err(StoreError::from)
}

fn verify_schema(connection: &Connection) -> StoreResult<()> {
    const TABLES: &[(&str, &[&str])] = &[
        ("seeded_v2_schema", &["singleton", "version"]),
        (
            "seeded_v2_state_nodes",
            &[
                "id",
                "left_id",
                "right_id",
                "point_hash",
                "point_index",
                "value",
                "script",
                "origin_height",
                "coinbase",
            ],
        ),
        (
            "seeded_v2_views",
            &[
                "id",
                "parent_id",
                "state_root",
                "network",
                "block_hash",
                "height",
                "commitment",
                "created_generation",
            ],
        ),
        ("seeded_v2_active", &["singleton", "view_id", "generation"]),
        (
            "seeded_v2_view_rows",
            &[
                "view_id",
                "point_hash",
                "point_index",
                "has_value",
                "value",
                "script",
                "origin_height",
                "coinbase",
            ],
        ),
        (
            "seeded_v2_tickets",
            &["token", "input", "plan", "acceptance", "state"],
        ),
        (
            "seeded_v2_commits",
            &["view_id", "token", "input", "record", "changes", "undo"],
        ),
    ];
    for (table, required_columns) in TABLES {
        let mut statement = connection.prepare(&format!("PRAGMA table_info({table})"))?;
        let columns = statement
            .query_map([], |row| row.get::<_, String>(1))?
            .collect::<Result<BTreeSet<_>, _>>()?;
        let missing: Vec<_> = required_columns
            .iter()
            .filter(|column| !columns.contains::<str>(**column))
            .copied()
            .collect();
        if !missing.is_empty() {
            return Err(StoreError::IncompatibleSchema(format!(
                "table {table} lacks required columns {}",
                missing.join(", ")
            )));
        }
    }
    Ok(())
}

/// A snapshot at `MAX_HEIGHT` is a valid immutable root. It cannot be advanced:
/// `commit` requires a strictly lower parent before publishing a child.
fn validate_initial_parent(parent: &ParentId) -> StoreResult<()> {
    if parent.network != 2 {
        return Err(StoreError::InvalidSeed(
            "seeded accepts only raw regtest network 2".into(),
        ));
    }
    if parent.height == 0 {
        return Err(StoreError::InvalidSeed(
            "initial parent height must be at least one".into(),
        ));
    }
    if parent.height > MAX_HEIGHT {
        return Err(StoreError::InvalidSeed(format!(
            "initial parent height exceeds supported maximum {MAX_HEIGHT}"
        )));
    }
    Ok(())
}

fn validate_seed(parent: &ParentId, entries: &[ReadEntry]) -> StoreResult<()> {
    let mut previous: Option<&OutPoint> = None;
    for entry in entries {
        if let Some(previous) = previous {
            if entry.point <= *previous {
                return Err(StoreError::InvalidSeed(
                    "outpoints must be in strictly increasing canonical order".into(),
                ));
            }
        }
        previous = Some(&entry.point);
        if let Some(utxo) = &entry.value {
            if utxo.height == 0 {
                return Err(StoreError::InvalidSeed(
                    "UTXO origin height must be positive".into(),
                ));
            }
            if utxo.height > parent.height {
                return Err(StoreError::InvalidSeed(
                    "UTXO origin is above the initial parent height".into(),
                ));
            }
            if let Some(reason) = stored_utxo_problem(utxo) {
                return Err(StoreError::InvalidSeed(reason.into()));
            }
        }
    }
    Ok(())
}

fn ensure_unique_points(points: &[OutPoint]) -> StoreResult<()> {
    let mut seen = BTreeSet::new();
    for point in points {
        if !seen.insert(point_storage_key(point)) {
            return Err(StoreError::DuplicatePoint);
        }
    }
    Ok(())
}

fn block_footprint(block: &Block) -> StoreResult<Vec<OutPoint>> {
    let mut points = Vec::new();
    for (tx_index, transaction) in block.transactions.iter().enumerate() {
        for input in &transaction.inputs {
            if !(tx_index == 0 && is_null_outpoint(&input.point)) {
                points.push(input.point.clone());
            }
        }
        for output_index in 0..transaction.outputs.len() {
            let index = u32::try_from(output_index)
                .map_err(|_| StoreError::Corrupt("transaction has too many outputs".into()))?;
            points.push(OutPoint {
                hash: transaction.id,
                index,
            });
        }
    }
    points.sort_unstable_by(point_order);
    points.dedup_by(|left, right| left == right);
    Ok(points)
}

fn point_order(left: &OutPoint, right: &OutPoint) -> Ordering {
    // Digest raw bytes are little-endian bits, while Lean's OutPoint.key orders
    // the corresponding natural numbers. Compare most significant raw bytes first.
    for (left, right) in left.hash.iter().rev().zip(right.hash.iter().rev()) {
        match left.cmp(right) {
            Ordering::Equal => {}
            different => return different,
        }
    }
    left.index.cmp(&right.index)
}

fn is_null_outpoint(point: &OutPoint) -> bool {
    point.hash == [0; 32] && point.index == u32::MAX
}

fn point_storage_key(point: &OutPoint) -> ([u8; 32], u32) {
    (point.hash, point.index)
}

fn active_identity(transaction: &Transaction<'_>) -> StoreResult<(i64, ParentId)> {
    let (view_id, generation): (i64, Vec<u8>) = transaction
        .query_row(
            "SELECT view_id, generation FROM seeded_v2_active WHERE singleton = 1",
            [],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .optional()?
        .ok_or(StoreError::NotInitialized)?;
    let generation = generation_from_slice(&generation)?;
    let identity = view_identity(transaction, view_id, generation)?;
    Ok((view_id, identity))
}

fn historical_identity(
    transaction: &Transaction<'_>,
    commitment: &Digest,
) -> StoreResult<(i64, ParentId)> {
    let (view_id, created_generation): (i64, Vec<u8>) = transaction
        .query_row(
            "SELECT id, created_generation FROM seeded_v2_views WHERE commitment = ?1",
            params![commitment.as_slice()],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .optional()?
        .ok_or(StoreError::UnknownView)?;
    Ok((
        view_id,
        view_identity(
            transaction,
            view_id,
            generation_from_slice(&created_generation)?,
        )?,
    ))
}

fn view_identity(
    transaction: &Transaction<'_>,
    view_id: i64,
    generation: u64,
) -> StoreResult<ParentId> {
    let (network, block_hash, height, commitment): (u8, Vec<u8>, u32, Vec<u8>) = transaction
        .query_row(
            "SELECT network, block_hash, height, commitment FROM seeded_v2_views WHERE id = ?1",
            params![view_id],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
        )
        .optional()?
        .ok_or(StoreError::UnknownView)?;
    Ok(ParentId {
        network,
        block_hash: digest_from_slice(&block_hash)?,
        height,
        commitment: digest_from_slice(&commitment)?,
        generation,
    })
}

fn view_state_root(transaction: &Transaction<'_>, view_id: i64) -> StoreResult<Option<i64>> {
    transaction
        .query_row(
            "SELECT state_root FROM seeded_v2_views WHERE id = ?1",
            params![view_id],
            |row| row.get(0),
        )
        .optional()?
        .ok_or(StoreError::UnknownView)
}

#[derive(Debug)]
enum StateNode {
    Branch {
        left: Option<i64>,
        right: Option<i64>,
    },
    Leaf {
        point: OutPoint,
        utxo: Utxo,
    },
}

#[derive(Clone, Copy)]
struct StatePath {
    bit: bool,
    sibling: Option<i64>,
}

fn lookup(
    transaction: &Transaction<'_>,
    root: Option<i64>,
    point: &OutPoint,
) -> StoreResult<Option<Utxo>> {
    lookup_with_read_count(transaction, root, point, None)
}

fn lookup_with_read_count(
    transaction: &Transaction<'_>,
    root: Option<i64>,
    point: &OutPoint,
    mut node_reads: Option<&mut usize>,
) -> StoreResult<Option<Utxo>> {
    let mut node_id = root;
    for depth in 0..STATE_KEY_BITS {
        let Some(current) = node_id else {
            return Ok(None);
        };
        if let Some(node_reads) = node_reads.as_deref_mut() {
            *node_reads += 1;
        }
        let StateNode::Branch { left, right } = load_state_node(transaction, current)? else {
            return Err(StoreError::Corrupt(
                "state trie leaf occurs before its full outpoint key".into(),
            ));
        };
        node_id = if state_key_bit(point, depth) {
            right
        } else {
            left
        };
    }
    let Some(node_id) = node_id else {
        return Ok(None);
    };
    if let Some(node_reads) = node_reads {
        *node_reads += 1;
    }
    match load_state_node(transaction, node_id)? {
        StateNode::Leaf {
            point: stored_point,
            utxo,
        } if stored_point == *point => Ok(Some(utxo)),
        StateNode::Leaf { .. } => Err(StoreError::Corrupt(
            "state trie leaf does not match its key path".into(),
        )),
        StateNode::Branch { .. } => Err(StoreError::Corrupt(
            "state trie branch occurs after its full outpoint key".into(),
        )),
    }
}

fn update_state_root(
    transaction: &Transaction<'_>,
    root: Option<i64>,
    point: &OutPoint,
    replacement: Option<&Utxo>,
) -> StoreResult<Option<i64>> {
    let mut path = [StatePath {
        bit: false,
        sibling: None,
    }; STATE_KEY_BITS];
    let mut path_length = 0;
    let mut node_id = root;
    for depth in 0..STATE_KEY_BITS {
        let Some(current) = node_id else {
            for remaining in depth..STATE_KEY_BITS {
                path[path_length] = StatePath {
                    bit: state_key_bit(point, remaining),
                    sibling: None,
                };
                path_length += 1;
            }
            break;
        };
        let StateNode::Branch { left, right } = load_state_node(transaction, current)? else {
            return Err(StoreError::Corrupt(
                "state trie leaf occurs before its full outpoint key".into(),
            ));
        };
        let bit = state_key_bit(point, depth);
        let (next, sibling) = if bit { (right, left) } else { (left, right) };
        path[path_length] = StatePath { bit, sibling };
        path_length += 1;
        node_id = next;
    }
    if path_length != STATE_KEY_BITS {
        return Err(StoreError::Corrupt(
            "state trie path is not a full outpoint key".into(),
        ));
    }
    let existing = match node_id {
        None => None,
        Some(node_id) => match load_state_node(transaction, node_id)? {
            StateNode::Leaf {
                point: stored_point,
                utxo,
            } if stored_point == *point => Some(utxo),
            StateNode::Leaf { .. } => {
                return Err(StoreError::Corrupt(
                    "state trie leaf does not match its key path".into(),
                ));
            }
            StateNode::Branch { .. } => {
                return Err(StoreError::Corrupt(
                    "state trie branch occurs after its full outpoint key".into(),
                ));
            }
        },
    };
    if existing.as_ref() == replacement {
        return Ok(root);
    }
    let mut child = replacement
        .map(|utxo| insert_state_leaf(transaction, point, utxo))
        .transpose()?;
    for state_path in path.into_iter().rev() {
        let (left, right) = if state_path.bit {
            (state_path.sibling, child)
        } else {
            (child, state_path.sibling)
        };
        child = match (left, right) {
            (None, None) => None,
            _ => Some(insert_state_branch(transaction, left, right)?),
        };
    }
    Ok(child)
}

fn load_state_node(transaction: &Transaction<'_>, node_id: i64) -> StoreResult<StateNode> {
    let (left, right, point_hash, point_index, value, script, origin_height, coinbase): StoredIndexNode = transaction
        .query_row(
            "SELECT left_id, right_id, point_hash, point_index, value, script, origin_height, coinbase
             FROM seeded_v2_state_nodes WHERE id = ?1",
            params![node_id],
            |row| {
                Ok((
                    row.get(0)?,
                    row.get(1)?,
                    row.get(2)?,
                    row.get(3)?,
                    row.get(4)?,
                    row.get(5)?,
                    row.get(6)?,
                    row.get(7)?,
                ))
            },
        )
        .optional()?
        .ok_or_else(|| StoreError::Corrupt(format!("state trie node {node_id} is missing")))?;
    let Some(point_hash) = point_hash else {
        if point_index.is_some()
            || value.is_some()
            || script.is_some()
            || origin_height.is_some()
            || coinbase.is_some()
            || (left.is_none() && right.is_none())
        {
            return Err(StoreError::Corrupt(
                "state trie branch has invalid columns".into(),
            ));
        }
        return Ok(StateNode::Branch { left, right });
    };
    if left.is_some() || right.is_some() {
        return Err(StoreError::Corrupt(
            "state trie leaf has child pointers".into(),
        ));
    }
    let (Some(point_index), Some(value), Some(script), Some(origin_height), Some(coinbase)) =
        (point_index, value, script, origin_height, coinbase)
    else {
        return Err(StoreError::Corrupt(
            "state trie leaf has incomplete UTXO columns".into(),
        ));
    };
    let coinbase = match coinbase {
        0 => false,
        1 => true,
        _ => {
            return Err(StoreError::Corrupt(
                "state trie coinbase flag is invalid".into(),
            ))
        }
    };
    let utxo = Utxo {
        output: validation_core::seeded_wire::Output { value, script },
        height: origin_height,
        coinbase,
    };
    if let Some(reason) = stored_utxo_problem(&utxo) {
        return Err(StoreError::Corrupt(reason.into()));
    }
    Ok(StateNode::Leaf {
        point: OutPoint {
            hash: digest_from_slice(&point_hash)?,
            index: point_index,
        },
        utxo,
    })
}

fn insert_state_leaf(
    transaction: &Transaction<'_>,
    point: &OutPoint,
    utxo: &Utxo,
) -> StoreResult<i64> {
    if let Some(reason) = stored_utxo_problem(utxo) {
        return Err(StoreError::Corrupt(reason.into()));
    }
    transaction.execute(
        "INSERT INTO seeded_v2_state_nodes(
             left_id, right_id, point_hash, point_index, value, script, origin_height, coinbase
         ) VALUES(NULL, NULL, ?1, ?2, ?3, ?4, ?5, ?6)",
        params![
            point.hash.as_slice(),
            i64::from(point.index),
            utxo.output.value,
            utxo.output.script.as_slice(),
            i64::from(utxo.height),
            i64::from(u8::from(utxo.coinbase)),
        ],
    )?;
    Ok(transaction.last_insert_rowid())
}

fn insert_state_branch(
    transaction: &Transaction<'_>,
    left: Option<i64>,
    right: Option<i64>,
) -> StoreResult<i64> {
    transaction.execute(
        "INSERT INTO seeded_v2_state_nodes(
             left_id, right_id, point_hash, point_index, value, script, origin_height, coinbase
         ) VALUES(?1, ?2, NULL, NULL, NULL, NULL, NULL, NULL)",
        params![left, right],
    )?;
    Ok(transaction.last_insert_rowid())
}

fn state_key_bit(point: &OutPoint, depth: usize) -> bool {
    let byte = if depth < 256 {
        point.hash[depth / 8]
    } else {
        let index_bit = depth - 256;
        ((point.index >> (24 - 8 * (index_bit / 8))) & 0xff) as u8
    };
    (byte & (1 << (7 - (depth % 8)))) != 0
}

fn stored_utxo_problem(utxo: &Utxo) -> Option<&'static str> {
    if !(0..=MAX_MONEY).contains(&utxo.output.value) {
        Some("transparent output value is outside Zcash range")
    } else if utxo.height == 0 {
        Some("UTXO origin height must be positive")
    } else if utxo.height > MAX_HEIGHT {
        Some("UTXO origin height exceeds supported maximum")
    } else {
        None
    }
}

fn insert_view(
    transaction: &Transaction<'_>,
    parent_id: Option<i64>,
    state_root: Option<i64>,
    identity: &ParentId,
    created_generation: u64,
) -> StoreResult<i64> {
    transaction.execute(
        "INSERT INTO seeded_v2_views(
             parent_id, state_root, network, block_hash, height, commitment, created_generation
         ) VALUES(?1, ?2, ?3, ?4, ?5, ?6, ?7)",
        params![
            parent_id,
            state_root,
            i64::from(identity.network),
            identity.block_hash.as_slice(),
            i64::from(identity.height),
            identity.commitment.as_slice(),
            generation_bytes(created_generation).as_slice(),
        ],
    )?;
    Ok(transaction.last_insert_rowid())
}

fn insert_row(transaction: &Transaction<'_>, view_id: i64, entry: &ReadEntry) -> StoreResult<()> {
    let Some(utxo) = &entry.value else {
        return Ok(());
    };
    transaction.execute(
        "INSERT INTO seeded_v2_view_rows(
             view_id, point_hash, point_index, has_value, value, script, origin_height, coinbase
         ) VALUES(?1, ?2, ?3, 1, ?4, ?5, ?6, ?7)",
        params![
            view_id,
            entry.point.hash.as_slice(),
            i64::from(entry.point.index),
            utxo.output.value,
            utxo.output.script.as_slice(),
            i64::from(utxo.height),
            i64::from(u8::from(utxo.coinbase)),
        ],
    )?;
    Ok(())
}

fn insert_change_row(
    transaction: &Transaction<'_>,
    view_id: i64,
    change: &Change,
) -> StoreResult<()> {
    let (has_value, value, script, height, coinbase) = match &change.after {
        None => (0, None, None, None, None),
        Some(utxo) => (
            1,
            Some(utxo.output.value),
            Some(utxo.output.script.as_slice()),
            Some(i64::from(utxo.height)),
            Some(i64::from(u8::from(utxo.coinbase))),
        ),
    };
    transaction.execute(
        "INSERT INTO seeded_v2_view_rows(
             view_id, point_hash, point_index, has_value, value, script, origin_height, coinbase
         ) VALUES(?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)
         ON CONFLICT(view_id, point_hash, point_index) DO UPDATE SET
             has_value = excluded.has_value,
             value = excluded.value,
             script = excluded.script,
             origin_height = excluded.origin_height,
             coinbase = excluded.coinbase",
        params![
            view_id,
            change.point.hash.as_slice(),
            i64::from(change.point.index),
            has_value,
            value,
            script,
            height,
            coinbase,
        ],
    )?;
    Ok(())
}

fn decode_ticket(
    input: Vec<u8>,
    plan: Vec<u8>,
    acceptance: Option<Vec<u8>>,
) -> StoreResult<PreparedTicket> {
    let input = decode_preparation(&input)
        .map_err(|error| StoreError::Corrupt(format!("decoding stored preparation: {error}")))?;
    let plan = decode_plan(&plan)
        .map_err(|error| StoreError::Corrupt(format!("decoding stored plan: {error}")))?;
    let acceptance = acceptance
        .as_deref()
        .map(|bytes| {
            decode_transition(bytes).map_err(|error| {
                StoreError::Corrupt(format!("decoding stored acceptance: {error}"))
            })
        })
        .transpose()?;
    Ok(PreparedTicket {
        input,
        plan,
        acceptance,
    })
}

fn parent_in_domain(parent: &ParentId) -> bool {
    parent.network == 2 && (1..=MAX_HEIGHT).contains(&parent.height)
}

fn validate_commit_record(
    current: &ParentId,
    input: &PreparationInput,
    transition: &AcceptedTransition,
    record: &CommitRecord,
) -> StoreResult<()> {
    if !parent_in_domain(current) || !parent_in_domain(&record.committed) {
        return Err(StoreError::StaleParent);
    }
    if &record.transition != transition {
        return Err(StoreError::StaleParent);
    }
    if transition.plan.binding.parent != *current || input.snapshot.identity != *current {
        return Err(StoreError::StaleParent);
    }
    let generation = current
        .generation
        .checked_add(1)
        .ok_or(StoreError::StaleParent)?;
    let height = current
        .height
        .checked_add(1)
        .filter(|height| *height <= MAX_HEIGHT)
        .ok_or(StoreError::StaleParent)?;
    if record.committed.generation != generation
        || record.committed.network != current.network
        || record.committed.block_hash != input.block.id
        || record.committed.height != height
        || transition.plan.height != height
        || record.committed.commitment != transition.commitment
    {
        return Err(StoreError::StaleParent);
    }
    Ok(())
}

fn validate_transition_state(
    current: &ParentId,
    record: &CommitRecord,
    transition: &AcceptedTransition,
) -> StoreResult<()> {
    if !parent_in_domain(current) || !parent_in_domain(&record.committed) {
        return Err(StoreError::StaleParent);
    }
    for change in &transition.plan.changes {
        match (&change.before, &change.after) {
            (None, Some(utxo)) => {
                if utxo.height != record.committed.height || stored_utxo_problem(utxo).is_some() {
                    return Err(StoreError::StaleParent);
                }
            }
            (Some(_), None) => {}
            _ => return Err(StoreError::StaleParent),
        }
    }
    Ok(())
}

fn undo_matches_view(current: &ParentId, committed: &ParentId) -> bool {
    current.network == committed.network
        && current.block_hash == committed.block_hash
        && current.height == committed.height
        && current.commitment == committed.commitment
        && committed.generation <= current.generation
}

fn validate_undo_output(
    current: &ParentId,
    record: &CommitRecord,
    output: &validation_core::seeded_wire::UndoOutput,
) -> StoreResult<()> {
    if !parent_in_domain(current)
        || !parent_in_domain(&record.committed)
        || !parent_in_domain(&output.restored)
        || !undo_matches_view(current, &record.committed)
    {
        return Err(StoreError::StaleParent);
    }
    let generation = current
        .generation
        .checked_add(1)
        .ok_or(StoreError::StaleParent)?;
    if output.restored.generation != generation {
        return Err(StoreError::StaleParent);
    }
    if output.changes != reverse_changes(&record.transition.plan.changes) {
        return Err(StoreError::StaleParent);
    }
    Ok(())
}

fn reverse_changes(changes: &[Change]) -> Vec<Change> {
    changes
        .iter()
        .rev()
        .map(|change| Change {
            point: change.point.clone(),
            before: change.after.clone(),
            after: change.before.clone(),
        })
        .collect()
}

fn generation_bytes(generation: u64) -> [u8; 8] {
    generation.to_le_bytes()
}

fn generation_from_slice(bytes: &[u8]) -> StoreResult<u64> {
    let bytes: [u8; 8] = bytes
        .try_into()
        .map_err(|_| StoreError::Corrupt("generation is not exactly eight bytes".into()))?;
    Ok(u64::from_le_bytes(bytes))
}

fn digest_from_slice(bytes: &[u8]) -> StoreResult<Digest> {
    bytes
        .try_into()
        .map_err(|_| StoreError::Corrupt("digest is not exactly 32 bytes".into()))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use tempfile::NamedTempFile;
    use validation_core::seeded_wire::{
        encode_plan, encode_preparation, encode_transition, Binding, Output, Plan, UndoOutput,
    };

    use super::*;

    fn database_path() -> tempfile::TempPath {
        NamedTempFile::new()
            .expect("creating temporary database path")
            .into_temp_path()
    }

    fn open_store(path: &Path) -> Store {
        Store::open(path).expect("opening test store")
    }

    fn parent(height: u32, marker: u8) -> ParentId {
        ParentId {
            network: 2,
            block_hash: [marker; 32],
            height,
            commitment: [0; 32],
            generation: 0,
        }
    }

    fn point(marker: u8) -> OutPoint {
        OutPoint {
            hash: [marker; 32],
            index: 0,
        }
    }

    fn utxo(height: u32) -> Utxo {
        Utxo {
            output: Output {
                value: 1,
                script: vec![0x51],
            },
            height,
            coinbase: false,
        }
    }

    fn entry(point: OutPoint, value: Option<Utxo>) -> ReadEntry {
        ReadEntry { point, value }
    }

    fn assert_invalid_seed(parent: ParentId, entries: Vec<ReadEntry>) {
        let path = database_path();
        {
            let mut store = open_store(&path);
            assert!(matches!(
                store.initialize(parent, &entries, [0x5a; 32]),
                Err(StoreError::InvalidSeed(_))
            ));
        }
        let mut reopened = open_store(&path);
        assert!(matches!(
            reopened.snapshot(None, &[]),
            Err(StoreError::NotInitialized)
        ));
    }

    fn active_parent(store: &mut Store) -> ParentId {
        store
            .snapshot(None, &[])
            .expect("reading active identity")
            .identity
    }

    fn prepare_change(store: &mut Store, token: Digest, change: Change) -> CommitRecord {
        let current = active_parent(store);
        let height = current
            .height
            .checked_add(1)
            .expect("test parent height has a u32 successor");
        let block = Block {
            id: token,
            parent_hash: current.block_hash,
            time: 0,
            transactions: vec![],
        };
        let input = PreparationInput {
            snapshot: Snapshot {
                identity: current.clone(),
                entries: vec![],
            },
            block: block.clone(),
            package: 0,
            profile_id: [0; 32],
            package_id: [0; 32],
            input_id: [0; 32],
        };
        let plan = Plan {
            binding: Binding {
                parent: current.clone(),
                profile_id: [0; 32],
                package_id: [0; 32],
                input_id: [0; 32],
                block_id: block.id,
                package: 0,
            },
            height,
            fees: 0,
            subsidy: 0,
            changes: vec![change],
            contexts: vec![],
            jobs: vec![],
        };
        let transition = AcceptedTransition {
            plan: plan.clone(),
            results: vec![],
            commitment: token.map(|byte| byte ^ 0x5a),
        };
        let record = CommitRecord {
            transition: transition.clone(),
            committed: ParentId {
                network: 2,
                block_hash: block.id,
                height,
                commitment: transition.commitment,
                generation: current.generation.checked_add(1).unwrap(),
            },
        };
        store
            .store_prepared(
                token,
                &encode_preparation(&input).expect("encoding test preparation"),
                &encode_plan(&plan).expect("encoding test plan"),
            )
            .expect("saving test preparation");
        store
            .store_acceptance(
                &token,
                &encode_transition(&transition).expect("encoding test acceptance"),
            )
            .expect("saving test acceptance");
        record
    }

    fn commit_change(store: &mut Store, token: Digest, change: Change) -> CommitRecord {
        let record = prepare_change(store, token, change);
        let committed = store
            .commit(&token, |_| Ok(record.clone()))
            .expect("committing valid test transition");
        assert_eq!(committed, record);
        committed
    }

    fn undo_commit(
        store: &mut Store,
        token: Digest,
        record: &CommitRecord,
        restored: ParentId,
    ) -> UndoOutput {
        let mut restored = restored;
        restored.generation = active_parent(store)
            .generation
            .checked_add(1)
            .expect("test undo generation is available");
        let expected = UndoOutput {
            restored,
            changes: reverse_changes(&record.transition.plan.changes),
        };
        let output = store
            .undo(&token, |_, _, _| Ok(expected.clone()))
            .expect("undoing valid test transition");
        assert_eq!(output, expected);
        output
    }

    fn snapshot_values(
        store: &mut Store,
        view: Option<Digest>,
        points: &[OutPoint],
    ) -> Vec<Option<Utxo>> {
        store
            .snapshot(view, points)
            .expect("reading snapshot")
            .entries
            .into_iter()
            .map(|entry| entry.value)
            .collect()
    }

    /// Counts the actual `seeded_v2_state_nodes` point-lookups executed by the storage
    /// query path, not a static SQL-text estimate.
    fn active_lookup_node_reads(store: &mut Store, point: &OutPoint) -> (Option<Utxo>, usize) {
        let transaction = store
            .connection
            .transaction_with_behavior(TransactionBehavior::Deferred)
            .expect("opening lookup transaction");
        let (view_id, _) = active_identity(&transaction).expect("reading active view");
        let root = view_state_root(&transaction, view_id).expect("reading active state root");
        let mut reads = 0;
        let value =
            lookup_with_read_count(&transaction, root, point, Some(&mut reads)).expect("lookup");
        transaction.commit().expect("closing lookup transaction");
        (value, reads)
    }

    #[test]
    fn initialization_enforces_the_complete_seed_domain_before_publication() {
        assert_invalid_seed(parent(199, 1), vec![entry(point(1), Some(utxo(0)))]);
        assert_invalid_seed(parent(199, 2), vec![entry(point(2), Some(utxo(200)))]);
        assert_invalid_seed(parent(MAX_HEIGHT + 1, 3), vec![]);
        assert_invalid_seed(
            parent(199, 4),
            vec![
                entry(point(2), Some(utxo(1))),
                entry(point(1), Some(utxo(1))),
            ],
        );
        assert_invalid_seed(
            parent(199, 5),
            vec![entry(point(1), Some(utxo(1))), entry(point(1), None)],
        );
        let mut invalid_amount = utxo(1);
        invalid_amount.output.value = MAX_MONEY + 1;
        assert_invalid_seed(parent(199, 6), vec![entry(point(1), Some(invalid_amount))]);

        let path = database_path();
        let terminal_point = point(9);
        let terminal_utxo = utxo(MAX_HEIGHT);
        let terminal = {
            let mut store = open_store(&path);
            store
                .initialize(
                    parent(MAX_HEIGHT, 9),
                    &[entry(terminal_point.clone(), Some(terminal_utxo.clone()))],
                    [9; 32],
                )
                .expect("terminal snapshot remains admissible")
        };
        assert_eq!(terminal.height, MAX_HEIGHT);
        let mut reopened = open_store(&path);
        assert_eq!(
            snapshot_values(&mut reopened, None, &[terminal_point]),
            vec![Some(terminal_utxo)]
        );
    }

    #[test]
    fn commit_refuses_invalid_or_terminal_children_without_publication() {
        let path = database_path();
        let mut store = open_store(&path);
        store
            .initialize(parent(10, 1), &[], [1; 32])
            .expect("initializing test store");
        let before = active_parent(&mut store);
        let created = point(7);
        let record = prepare_change(
            &mut store,
            [7; 32],
            Change {
                point: created.clone(),
                before: None,
                after: Some(utxo(0)),
            },
        );
        assert!(matches!(
            store.commit(&[7; 32], |_| Ok(record.clone())),
            Err(StoreError::StaleParent)
        ));
        assert_eq!(active_parent(&mut store), before);
        assert_eq!(snapshot_values(&mut store, None, &[created]), vec![None]);

        let terminal_path = database_path();
        let mut terminal_store = open_store(&terminal_path);
        terminal_store
            .initialize(parent(MAX_HEIGHT, 2), &[], [2; 32])
            .expect("initializing terminal store");
        let terminal_before = active_parent(&mut terminal_store);
        let terminal_record = prepare_change(
            &mut terminal_store,
            [8; 32],
            Change {
                point: point(8),
                before: None,
                after: Some(utxo(MAX_HEIGHT + 1)),
            },
        );
        assert!(matches!(
            terminal_store.commit(&[8; 32], |_| Ok(terminal_record.clone())),
            Err(StoreError::StaleParent)
        ));
        assert_eq!(active_parent(&mut terminal_store), terminal_before);
    }

    #[test]
    fn persistent_forks_survive_commit_undo_and_reopen() {
        let path = database_path();
        let old = point(1);
        let recent = point(2);
        let fork_only = point(3);
        let old_utxo = utxo(1);
        let (a, b) = {
            let mut store = open_store(&path);
            store
                .initialize(
                    parent(10, 9),
                    &[entry(old.clone(), Some(old_utxo.clone()))],
                    [9; 32],
                )
                .expect("initializing fork test");
            let a = commit_change(
                &mut store,
                [11; 32],
                Change {
                    point: recent.clone(),
                    before: None,
                    after: Some(utxo(11)),
                },
            );
            let b = commit_change(
                &mut store,
                [12; 32],
                Change {
                    point: old.clone(),
                    before: Some(old_utxo.clone()),
                    after: None,
                },
            );
            (a, b)
        };

        let mut store = open_store(&path);
        assert_eq!(
            snapshot_values(
                &mut store,
                Some(b.committed.commitment),
                &[old.clone(), recent.clone(), fork_only.clone()],
            ),
            vec![None, Some(utxo(11)), None]
        );
        undo_commit(&mut store, [12; 32], &b, a.committed.clone());
        let c = commit_change(
            &mut store,
            [13; 32],
            Change {
                point: fork_only.clone(),
                before: None,
                after: Some(utxo(12)),
            },
        );
        drop(store);

        let mut reopened = open_store(&path);
        assert_eq!(
            snapshot_values(
                &mut reopened,
                Some(a.committed.commitment),
                &[old.clone(), recent.clone(), fork_only.clone()],
            ),
            vec![Some(old_utxo.clone()), Some(utxo(11)), None]
        );
        assert_eq!(
            snapshot_values(
                &mut reopened,
                Some(b.committed.commitment),
                &[old.clone(), recent.clone(), fork_only.clone()],
            ),
            vec![None, Some(utxo(11)), None]
        );
        assert_eq!(
            snapshot_values(
                &mut reopened,
                Some(c.committed.commitment),
                &[old, recent, fork_only]
            ),
            vec![Some(old_utxo), Some(utxo(11)), Some(utxo(12))]
        );
    }

    #[test]
    fn persistent_lookup_query_work_is_bounded_across_history_depths() {
        for depth in [100_usize, 1_000, 10_000] {
            let path = database_path();
            let mut store = open_store(&path);
            let old = point(1);
            let spent = point(2);
            let old_utxo = utxo(1);
            store
                .initialize(
                    parent(10, 1),
                    &[entry(old.clone(), Some(old_utxo.clone()))],
                    [1; 32],
                )
                .expect("initializing lookup benchmark");
            let spent_utxo = utxo(11);
            commit_change(
                &mut store,
                [40; 32],
                Change {
                    point: spent.clone(),
                    before: None,
                    after: Some(spent_utxo.clone()),
                },
            );
            commit_change(
                &mut store,
                [41; 32],
                Change {
                    point: spent.clone(),
                    before: Some(spent_utxo),
                    after: None,
                },
            );
            let mut recent = None;
            for offset in 0..depth {
                let current = active_parent(&mut store);
                let mut hash = [0xa5; 32];
                hash[..8].copy_from_slice(
                    &u64::try_from(offset)
                        .expect("benchmark offset fits u64")
                        .to_le_bytes(),
                );
                let point = OutPoint { hash, index: 0 };
                let mut token = hash;
                token[31] ^= 0xff;
                commit_change(
                    &mut store,
                    token,
                    Change {
                        point: point.clone(),
                        before: None,
                        after: Some(utxo(current.height + 1)),
                    },
                );
                recent = Some(point);
            }
            let recent = recent.expect("nonempty benchmark depth");
            let absent = point(250);
            let absent_result = active_lookup_node_reads(&mut store, &absent);
            let recent_result = active_lookup_node_reads(&mut store, &recent);
            let old_result = active_lookup_node_reads(&mut store, &old);
            let spent_result = active_lookup_node_reads(&mut store, &spent);
            assert_eq!(absent_result.0, None);
            assert!(recent_result.0.is_some());
            assert_eq!(old_result.0, Some(old_utxo));
            assert_eq!(spent_result.0, None);
            let reads = [
                absent_result.1,
                recent_result.1,
                old_result.1,
                spent_result.1,
            ];
            assert!(
                reads
                    .iter()
                    .all(|reads| *reads <= STATE_KEY_BITS.saturating_add(1)),
                "persistent lookup exceeded its fixed trie bound at history depth {depth}: {reads:?}"
            );
            println!(
                "persistent lookup node reads at depth {depth}: absent={}, recent={}, old-unspent={}, spent={}",
                absent_result.1, recent_result.1, old_result.1, spent_result.1
            );
        }
    }

    #[test]
    fn initialized_database_without_current_schema_is_rejected() {
        let path = database_path();
        let connection = Connection::open(&path).expect("opening initialized database");
        connection
            .execute_batch("CREATE TABLE unrelated_state (id INTEGER PRIMARY KEY)")
            .expect("creating unrelated schema marker");
        drop(connection);
        assert!(matches!(
            Store::open(&path),
            Err(StoreError::IncompatibleSchema(_))
        ));
    }
}

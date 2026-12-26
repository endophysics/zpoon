//! Controlled fixture qualification only. No ordinary consensus endpoint has these openers.

use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
use orchard::{
    bundle::{Authorization, Authorized},
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, NoteVersion, Nullifier, RandomSeed},
    note_encryption::{IronwoodDomain, OrchardDomain},
    tree::{MerkleHashOrchard, MerklePath},
    value::NoteValue,
    Action, Address, Note,
};
use serde::Serialize;
use std::{env, error::Error, fs, io, path::Path};
use zcash_note_encryption::{try_note_decryption, try_output_recovery_with_ovk};
use zebra_chain::{block::Block, serialization::ZcashDeserialize};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
type Tree = CommitmentTree<MerkleHashOrchard, 32>;
type Witness = IncrementalWitness<MerkleHashOrchard, 32>;
type WireAction = Action<<Authorized as Authorization>::SpendAuth>;
type Coordinate = (usize, usize);
const LAST_HEIGHT: usize = 428;

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
enum Pool {
    Orchard,
    Ironwood,
}
use Pool::{Ironwood, Orchard};

impl Pool {
    fn other(self) -> Self {
        match self {
            Orchard => Ironwood,
            Ironwood => Orchard,
        }
    }

    fn version(self) -> NoteVersion {
        match self {
            Orchard => NoteVersion::V2,
            Ironwood => NoteVersion::V3,
        }
    }
}

// Only the deterministic material used by the original fixture builders.
// Seed identities and private openings never appear in JSON or diagnostics.
#[derive(Clone, Copy)]
enum Opener {
    Nu5,
    Nu62,
    Activation,
    Transfer,
}
use Opener::{Activation, Nu5, Nu62, Transfer};
use Scope::{External, Internal};

impl Opener {
    fn fvk(self) -> Result<FullViewingKey> {
        let byte = match self {
            Nu5 => 0x32,
            Nu62 => 0xd0,
            Activation => 0xe0,
            Transfer => 0xe8,
        };
        let key = Option::<SpendingKey>::from(SpendingKey::from_bytes([byte; 32]))
            .ok_or("invalid configured fixture opener")?;
        Ok(FullViewingKey::from(&key))
    }

    fn wrong(self) -> Self {
        match self {
            Nu5 => Nu62,
            _ => Nu5,
        }
    }
}

struct Expected {
    pool: Pool,
    create: Coordinate,
    spend: Coordinate,
    anchor_height: usize,
    opener: Opener,
    scope: Scope,
    diversifier_index: u32,
}

// The anchor height is the tree actually built by the fixture producer, not
// the closest equal root. Actions are resolved by decryption and nullifier,
// never by assuming the spend and output occupied the same slot.
const EXPECTED: &[Expected] = &{
    const fn row(
        pool: Pool,
        create: Coordinate,
        spend: Coordinate,
        anchor_height: usize,
        opener: Opener,
        scope: Scope,
    ) -> Expected {
        Expected {
            pool,
            create,
            spend,
            anchor_height,
            opener,
            scope,
            diversifier_index: match scope {
                External => 0,
                Internal => 1,
            },
        }
    }
    [
        // nu5_fixture.rs → reward_fixture.rs → nu61_fixture.rs → nu62_fixture.rs
        row(Orchard, (108, 0), (109, 1), 108, Nu5, External),
        row(Orchard, (109, 1), (110, 1), 109, Nu5, Internal),
        row(Orchard, (110, 1), (281, 1), 280, Nu5, Internal),
        row(Orchard, (281, 1), (297, 1), 281, Nu5, Internal),
        row(Orchard, (297, 1), (407, 1), 297, Nu5, Internal),
        row(Orchard, (407, 1), (413, 1), 407, Nu5, Internal),
        row(Orchard, (412, 0), (413, 2), 412, Nu62, External),
        row(Orchard, (413, 1), (415, 1), 413, Nu5, Internal),
        // nu63_fixture.rs
        row(Orchard, (413, 2), (422, 1), 419, Nu62, Internal),
        row(Ironwood, (420, 0), (421, 1), 420, Activation, External),
        row(Ironwood, (421, 1), (428, 1), 421, Activation, Internal),
        row(Orchard, (422, 1), (424, 1), 422, Nu62, Internal),
        row(Ironwood, (424, 1), (426, 1), 424, Transfer, External),
        row(Ironwood, (426, 1), (428, 2), 426, Transfer, Internal),
    ]
};

#[derive(Clone, Copy)]
struct Event {
    coordinate: Coordinate,
    action: usize,
    cmx: ExtractedNoteCommitment,
    nullifier: Nullifier,
    anchor: orchard::Anchor,
    spends_enabled: bool,
    outputs_enabled: bool,
    balance: i64,
}

struct Stream {
    events: Vec<Event>,
    tree: Tree,
    // Cut c contains the first c blocks, including genesis. Cut 0 is empty.
    cuts: Vec<(usize, MerkleHashOrchard)>,
}

impl Stream {
    fn new() -> Self {
        let tree = Tree::empty();
        let cuts = vec![(0, tree.root())];
        Self { events: Vec::new(), tree, cuts }
    }

    fn cut(&mut self) {
        let (leaves, root) = self.cuts[self.cuts.len() - 1];
        let count = self.events.len();
        self.cuts.push((count, if leaves == count { root } else { self.tree.root() }));
    }

    fn append(&mut self, event: Event) -> Result<()> {
        self.tree.append(MerkleHashOrchard::from_cmx(&event.cmx)).map_err(|()| "tree overflow")?;
        self.events.push(event);
        Ok(())
    }

    fn witness(&self, position: usize, count: usize) -> Result<Witness> {
        require(position < count, "position is not occupied at anchor cut")?;
        let mut tree = Tree::empty();
        for event in &self.events[..=position] {
            tree.append(MerkleHashOrchard::from_cmx(&event.cmx)).map_err(|()| "witness tree overflow")?;
        }
        let mut witness = Witness::from_tree(tree).ok_or("witness not available")?;
        self.update(&mut witness, position + 1, count)?;
        Ok(witness)
    }

    fn update(&self, witness: &mut Witness, from: usize, to: usize) -> Result<()> {
        for event in &self.events[from..to] {
            witness.append(MerkleHashOrchard::from_cmx(&event.cmx)).map_err(|()| "witness update overflow")?;
        }
        Ok(())
    }
}

fn require(ok: bool, message: &'static str) -> Result<()> {
    if ok { Ok(()) } else { Err(message.into()) }
}

fn decrypt(pool: Pool, action: &WireAction, fvk: &FullViewingKey, scope: Scope) -> Option<Note> {
    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(scope));
    let (note, recipient, _) = match pool {
        Orchard => try_note_decryption(&OrchardDomain::for_action(action), &ivk, action),
        Ironwood => try_note_decryption(&IronwoodDomain::for_action(action), &ivk, action),
    }?;
    (note.recipient() == recipient).then_some(note)
}

fn readback(
    pool: Pool,
    note: &Note,
    recipient: Address,
    value: u64,
    creator: &Event,
    spender: &Event,
    fvk: &FullViewingKey,
) -> std::result::Result<(), &'static str> {
    if note.value().inner() == 0 {
        return Err("zero-value");
    }
    if note.version() != pool.version() || note.recipient() != recipient || note.value().inner() != value {
        return Err("plaintext");
    }
    if note.rho().to_bytes() != creator.nullifier.to_bytes() {
        return Err("rho");
    }
    if ExtractedNoteCommitment::from(note.commitment()) != creator.cmx {
        return Err("commitment");
    }
    if !spender.spends_enabled || note.nullifier(fvk) != spender.nullifier {
        return Err("nullifier");
    }
    Ok(())
}

fn from_parts(note: &Note, value: NoteValue, rseed: [u8; 32]) -> Result<Note> {
    let rho = note.rho();
    let rseed = Option::from(RandomSeed::from_bytes(rseed, &rho)).ok_or("invalid comparison seed")?;
    Ok(Option::from(Note::from_parts(note.recipient(), value, rho, rseed, note.version()))
        .ok_or("invalid comparison opening")?)
}

fn check_path(witness: &Witness, position: usize, cmx: ExtractedNoteCommitment, root: MerkleHashOrchard) -> Result<()> {
    let path: MerklePath = witness.path().ok_or("missing reconstructed path")?.into();
    require(path.position() as usize == position && path.root(cmx) == root.into() && witness.root() == root,
        "note path does not match the recorded pool cut")
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Row {
    pool: Pool,
    create_height: usize,
    create_tx: usize,
    create_action: usize,
    spend_height: usize,
    spend_tx: usize,
    spend_action: usize,
    position: usize,
    anchor_cut: usize,
    equivalent_anchor_cuts: Vec<usize>,
    cmx: String,
    rho: String,
    nullifier: String,
    anchor: String,
    value: u64,
    leaves_at_anchor: usize,
    parent_leaves: usize,
    parent_anchor: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Dummy {
    pool: Pool,
    height: usize,
    tx: usize,
    action: usize,
    nullifier: String,
    kind: &'static str,
}

fn extract(inputs: &Path) -> Result<serde_json::Value> {
    let mut streams = [Stream::new(), Stream::new()];
    let mut opened = vec![None; EXPECTED.len()];
    let mut zero_outputs = Vec::new();
    let mut previous_hash = None;
    for height in 0..=LAST_HEIGHT {
        let raw = fs::read(inputs.join(format!("{height:010}.raw")))?;
        let mut input = raw.as_slice();
        let block = Block::zcash_deserialize(&mut input)?;
        require(input.is_empty(), "trailing block bytes")?;
        require(block.coinbase_height().map(|h| h.0 as usize) == Some(height), "wrong block height")?;
        require(previous_hash.is_none_or(|hash| hash == block.header.previous_block_hash), "noncontiguous branch")?;
        previous_hash = Some(block.hash());
        for (tx, transaction) in block.transactions.iter().enumerate() {
            for (pool, bundle) in [(Orchard, transaction.orchard_bundle()), (Ironwood, transaction.ironwood_bundle())] {
                let Some(bundle) = bundle else { continue };
                let stream = &mut streams[pool as usize];
                for (action, wire) in bundle.actions().iter().enumerate() {
                    for (i, spec) in EXPECTED.iter().enumerate().filter(|(_, s)| s.pool == pool && s.create == (height, tx)) {
                        let fvk = spec.opener.fvk()?;
                        let Some(note) = decrypt(pool, wire, &fvk, spec.scope) else { continue };
                        require(decrypt(pool, wire, &spec.opener.wrong().fvk()?, spec.scope).is_none(), "wrong key decrypted output")?;
                        require(decrypt(pool.other(), wire, &fvk, spec.scope).is_none(), "wrong pool domain decrypted output")?;
                        if note.value().inner() == 0 {
                            zero_outputs.push(serde_json::json!({
                                "pool": pool, "height": height, "tx": tx, "action": action,
                                "position": stream.events.len(), "cmx": hex::encode(wire.cmx().to_bytes()),
                                "rho": hex::encode(note.rho().to_bytes()), "value": 0,
                            }));
                            continue;
                        }
                        if opened[i].replace((stream.events.len(), note)).is_some() {
                            return Err(format!("ambiguous nonzero controlled output at ({height}, {tx})").into());
                        }
                        if tx == 0 {
                            let ovk = OutgoingViewingKey::from([0; 32]);
                            let out = &wire.encrypted_note().out_ciphertext;
                            let (recovered, recipient, _) = match pool {
                                Orchard => try_output_recovery_with_ovk(&OrchardDomain::for_action(wire), &ovk, wire, wire.cv_net(), out),
                                Ironwood => try_output_recovery_with_ovk(&IronwoodDomain::for_action(wire), &ovk, wire, wire.cv_net(), out),
                            }.ok_or("zero-OVK positive recovery failed")?;
                            require(recipient == note.recipient() && recovered.rho() == note.rho()
                                && recovered.rseed().as_bytes() == note.rseed().as_bytes()
                                && recovered.value() == note.value() && recovered.version() == note.version(),
                                "incoming and outgoing opening readback disagree")?;
                        }
                    }
                    stream.append(Event {
                        coordinate: (height, tx), action, cmx: *wire.cmx(), nullifier: *wire.nullifier(),
                        anchor: *bundle.anchor(), spends_enabled: bundle.flags().spends_enabled(),
                        outputs_enabled: bundle.flags().outputs_enabled(), balance: (*bundle.value_balance()).into(),
                    })?;
                }
            }
        }
        for stream in &mut streams {
            stream.cut();
        }
    }

    let mut notes: Vec<Row> = Vec::with_capacity(EXPECTED.len());
    for (spec, opening) in EXPECTED.iter().zip(opened) {
        let pool = spec.pool;
        let stream = &streams[pool as usize];
        let (position, note) = opening.ok_or_else(|| format!("missing controlled opening at {:?}", spec.create))?;
        let creator = &stream.events[position];
        let fvk = spec.opener.fvk()?;
        let nullifier = note.nullifier(&fvk);
        let mut uses = stream.events.iter().filter(|e| e.nullifier == nullifier);
        let spender = uses.next().ok_or("controlled spend not located")?;
        require(uses.next().is_none() && spender.coordinate == spec.spend && creator.coordinate == spec.create
            && spec.create.0 < spec.spend.0 && creator.outputs_enabled, "unexpected creator/spender occurrence")?;
        let recipient = fvk.address_at(spec.diversifier_index, spec.scope);
        // Every selected creator has exactly one genuine output in its pool.
        // Derive its value from the source balance and the earlier checked input,
        // or from the deposit alone for coinbase / the Ironwood side of H424.
        let inputs = notes.iter().find(|r| r.pool == pool && (r.spend_height, r.spend_tx) == spec.create)
            .map_or(0, |row| row.value);
        let value: u64 = (i64::try_from(inputs)? - creator.balance).try_into()?;
        let seed = *note.rseed().as_bytes();
        let rebuilt = from_parts(&note, note.value(), seed)?;
        readback(pool, &rebuilt, recipient, value, creator, spender, &fvk)?;
        let mut changed_seed = seed;
        changed_seed[0] ^= 1;
        let changed = from_parts(&note, note.value(), changed_seed)?;
        let zero = from_parts(&note, NoteValue::from_raw(0), seed)?;
        require(readback(pool, &changed, recipient, value, creator, spender, &fvk) == Err("commitment"), "wrong opening passed")?;
        require(readback(pool, &zero, recipient, value, creator, spender, &fvk) == Err("zero-value"), "zero opening passed")?;
        require(readback(pool, &rebuilt, recipient, value, creator, spender, &spec.opener.wrong().fvk()?) == Err("nullifier"),
            "wrong nullifier authority passed")?;
        require(readback(pool.other(), &rebuilt, recipient, value, creator, spender, &fvk) == Err("plaintext"),
            "wrong pool plaintext passed")?;

        let anchor_cut = spec.anchor_height + 1;
        let parent_cut = spec.spend.0;
        require(spec.create.0 < anchor_cut && anchor_cut <= parent_cut, "anchor is outside the owning parent")?;
        let (leaves_at_anchor, anchor) = stream.cuts[anchor_cut];
        let (parent_leaves, parent_root) = stream.cuts[parent_cut];
        require(spender.anchor == anchor.into(), "serialized anchor is not the selected pool cut root")?;
        let mut witness = stream.witness(position, leaves_at_anchor)?;
        check_path(&witness, position, creator.cmx, anchor)?;
        stream.update(&mut witness, leaves_at_anchor, parent_leaves)?;
        check_path(&witness, position, creator.cmx, parent_root)?;
        require(leaves_at_anchor == parent_leaves || parent_root != anchor, "intervening appends did not distinguish anchors")?;
        notes.push(Row {
            pool, create_height: spec.create.0, create_tx: spec.create.1, create_action: creator.action,
            spend_height: spec.spend.0, spend_tx: spec.spend.1, spend_action: spender.action, position,
            // Public lifecycle cuts count positive-height records only.
            anchor_cut: spec.anchor_height,
            equivalent_anchor_cuts: (1..=parent_cut).filter(|&cut| stream.cuts[cut].1 == anchor).map(|cut| cut - 1).collect(),
            cmx: hex::encode(creator.cmx.to_bytes()), rho: hex::encode(note.rho().to_bytes()),
            nullifier: hex::encode(nullifier.to_bytes()), anchor: hex::encode(spender.anchor.to_bytes()),
            value, leaves_at_anchor, parent_leaves, parent_anchor: hex::encode(parent_root.to_bytes()),
        });
    }

    let mut dummies = Vec::new();
    // Sole explicit spends in the named padded/multi-output fixture builders
    // were matched above. H424's Ironwood builder adds no Ironwood spend.
    for (pool, height, tx, count, real, kind) in [
        (Orchard, 108, 0, 1, 0, "spends-disabled"),
        (Orchard, 280, 0, 1, 0, "spends-disabled"),
        (Orchard, 412, 0, 1, 0, "spends-disabled"),
        (Orchard, 415, 1, 2, 1, "fixture-padding"),
        (Ironwood, 420, 0, 1, 0, "spends-disabled"),
        (Orchard, 422, 1, 2, 1, "fixture-padding"),
        (Orchard, 424, 1, 2, 1, "fixture-padding"),
        (Ironwood, 424, 1, 1, 0, "fixture-padding"),
        (Ironwood, 428, 2, 2, 1, "fixture-padding"),
    ] {
        let mut seen = 0;
        let mut matched = 0;
        for event in streams[pool as usize].events.iter().filter(|e| e.coordinate == (height, tx)) {
            seen += 1;
            require(event.spends_enabled == (kind == "fixture-padding"), "fixture spend flag mismatch")?;
            if notes.iter().any(|r| (r.pool, r.spend_height, r.spend_tx, r.spend_action) == (pool, height, tx, event.action)) {
                matched += 1;
            } else {
                require(event.nullifier.to_bytes() != [0; 32], "dummy nullifier control lost nonzero wire bytes")?;
                dummies.push(Dummy { pool, height, tx, action: event.action, kind, nullifier: hex::encode(event.nullifier.to_bytes()) });
            }
        }
        require((seen, matched) == (count, real), "fixture dummy/real action inventory differs")?;
    }

    require(
        notes.len() + dummies.len() == streams.iter().map(|stream| stream.events.len()).sum::<usize>(),
        "real/dummy spend classification does not cover the original Action inventory",
    )?;
    require(!zero_outputs.is_empty(), "expected a real zero-output decryption control")?;
    let tree_cuts = streams.each_ref().map(|stream| {
        stream.cuts[1..].iter().enumerate()
            .filter(|&(height, &(count, _))| height == 0 || count != stream.cuts[height].0)
            .map(|(height, (count, root))| (height, count, hex::encode(root.to_bytes())))
            .collect::<Vec<_>>()
    });
    Ok(serde_json::json!({
        "scope": "controlled-fixture-prover-hints-not-consensus-facts",
        "notes": notes,
        "dummySpends": dummies,
        "zeroOutputs": zero_outputs,
        "treeCuts": {"orchard": tree_cuts[Orchard as usize], "ironwood": tree_cuts[Ironwood as usize]},
        "checks": {"perNote": ["recipient-value-rho-commitment-nullifier-readback", "wrong-key-decryption", "wrong-nullifier-authority",
            "wrong-commitment-opening", "wrong-pool-domain", "zero-value", "anchor-path-and-parent-update"], "coinbase": "zero-ovk-readback"},
    }))
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let blocks = args.next().ok_or("usage: lifecycle_notes BLOCKS_DIRECTORY")?;
    require(args.next().is_none(), "usage: lifecycle_notes BLOCKS_DIRECTORY")?;
    serde_json::to_writer(io::stdout().lock(), &extract(Path::new(&blocks))?)?;
    println!();
    Ok(())
}

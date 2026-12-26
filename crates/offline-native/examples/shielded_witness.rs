//! Bounded comparison for source-derived Orchard and Ironwood leaves.
//!
//! Both commitment trees use the Orchard Merkle CRH. Pool separation comes
//! from two independent commitment streams, never from changing the CRH.

use incrementalmerkletree::{
    frontier::CommitmentTree, witness::IncrementalWitness, Hashable, Level,
};
use orchard::tree::MerkleHashOrchard;
use serde::{Deserialize, Serialize};
use std::{cell::RefCell, collections::BTreeMap, io, process::ExitCode};

const DEPTH: u8 = 32;
type Result<T, E = &'static str> = std::result::Result<T, E>;
type Key = (u8, MerkleHashOrchard, MerkleHashOrchard);
type Tree = CommitmentTree<Node, DEPTH>;
type WireRow = (u8, String, String, String);

thread_local! {
    static TABLE: RefCell<BTreeMap<Key, MerkleHashOrchard>> = const { RefCell::new(BTreeMap::new()) };
}

#[derive(Clone, Copy, Debug)]
struct Node(MerkleHashOrchard);

impl Hashable for Node {
    fn empty_leaf() -> Self {
        Self(MerkleHashOrchard::empty_leaf())
    }

    fn empty_root(level: Level) -> Self {
        Self(MerkleHashOrchard::empty_root(level))
    }

    fn combine(level: Level, left: &Self, right: &Self) -> Self {
        let key = (u8::from(level), left.0, right.0);
        TABLE.with_borrow_mut(|table| {
            Self(
                *table
                    .entry(key)
                    .or_insert_with(|| MerkleHashOrchard::combine(level, &left.0, &right.0)),
            )
        })
    }
}

fn decode(wire: &str) -> Result<Node> {
    let mut repr = [0; 32];
    hex::decode_to_slice(wire, &mut repr).map_err(|_| "invalid leaf encoding")?;
    if hex::encode(repr) != wire {
        return Err("noncanonical leaf encoding");
    }
    Option::from(MerkleHashOrchard::from_bytes(&repr))
        .map(Node)
        .ok_or("invalid leaf node")
}

fn wire(node: MerkleHashOrchard) -> String {
    hex::encode(node.to_bytes())
}

#[derive(Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pools<T> {
    orchard: T,
    ironwood: T,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Pool {
    Orchard,
    Ironwood,
}

impl<T> Pools<T> {
    fn get(&self, pool: Pool) -> &T {
        match pool {
            Pool::Orchard => &self.orchard,
            Pool::Ironwood => &self.ironwood,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Checkpoint {
    pool: Pool,
    count: usize,
    position: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    pools: Pools<Vec<String>>,
    checkpoints: Vec<Checkpoint>,
}

#[derive(Serialize)]
struct Path {
    position: u64,
    root: String,
    siblings: Vec<String>,
}

#[derive(Serialize)]
struct Reply {
    roots: Pools<Vec<String>>,
    paths: Vec<Option<Path>>,
    table: Vec<WireRow>,
}

fn roots(leaves: &[Node]) -> Result<Vec<String>> {
    let mut tree = Tree::empty();
    let mut roots = vec![wire(tree.root().0)];
    for &leaf in leaves {
        tree.append(leaf).map_err(|()| "tree full")?;
        roots.push(wire(tree.root().0));
    }
    Ok(roots)
}

fn path(leaves: &[Node], count: usize, position: usize) -> Result<Option<Path>> {
    let leaves = leaves
        .get(..count)
        .ok_or("checkpoint outside source leaves")?;
    let Some(&leaf) = leaves.get(position) else {
        return Ok(None);
    };
    let mut tree = Tree::empty();
    for &node in &leaves[..=position] {
        tree.append(node).map_err(|()| "tree full")?;
    }
    let mut witness = IncrementalWitness::from_tree(tree).ok_or("missing witnessed leaf")?;
    for &node in &leaves[position + 1..] {
        witness.append(node).map_err(|()| "witness full")?;
    }
    let path = witness.path().ok_or("missing SDK path")?;
    let root = path.root(leaf).0;
    if root != witness.root().0 || u64::from(path.position()) != position as u64 {
        return Err("inconsistent SDK path");
    }
    Ok(Some(Path {
        position: u64::from(path.position()),
        root: wire(root),
        siblings: path.path_elems().iter().map(|n| wire(n.0)).collect(),
    }))
}

fn run() -> Result<()> {
    let request: Request =
        serde_json::from_reader(io::stdin().lock()).map_err(|_| "invalid request")?;
    if request.checkpoints.len() > 1024
        || request.pools.orchard.len() > 1024
        || request.pools.ironwood.len() > 1024
    {
        return Err("comparison limit exceeded");
    }
    let leaves = Pools {
        orchard: request
            .pools
            .orchard
            .iter()
            .map(|s| decode(s))
            .collect::<Result<Vec<_>>>()?,
        ironwood: request
            .pools
            .ironwood
            .iter()
            .map(|s| decode(s))
            .collect::<Result<Vec<_>>>()?,
    };
    // SDK padding normally uses a cached lookup. Record every actual empty
    // preimage as well, so the pure consumer never needs an alleged root.
    let mut empty = Node::empty_leaf();
    for level in 0..DEPTH {
        empty = Node::combine(Level::from(level), &empty, &empty);
        if empty.0 != Node::empty_root(Level::from(level + 1)).0 {
            return Err("inconsistent SDK padding");
        }
    }
    let root_lists = Pools {
        orchard: roots(&leaves.orchard)?,
        ironwood: roots(&leaves.ironwood)?,
    };
    let paths = request
        .checkpoints
        .into_iter()
        .map(|query| path(leaves.get(query.pool), query.count, query.position))
        .collect::<Result<Vec<_>>>()?;
    let table = TABLE
        .take()
        .into_iter()
        .map(|((level, left, right), result)| (level, wire(left), wire(right), wire(result)))
        .collect();
    let reply = Reply {
        roots: root_lists,
        paths,
        table,
    };
    serde_json::to_writer(io::stdout().lock(), &reply).map_err(|_| "could not write reply")
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("Shielded witness comparison: {reason}");
            ExitCode::FAILURE
        }
    }
}

//! Direct observations of the locked zcash_history 0.6.0 APIs, not block admission.
use sha2::{Digest, Sha256};
use zcash_history::{Entry, EntryLink, Tree, Version, V1, V2, V3};

// Independently frozen ZIP field packing, recursive perfect subtrees and left
// bagging with hashlib, also consumed by tests/history_reference_controls.py.
// Each checkpoint is (internal root, digest of LE32-position / padded-entry pairs).
const VECTORS: [[(&str, &str); 2]; 3] = [
    [
        ("01e76e4d9266fecbe4ed2c361a1f563fce7212153cfd3004a4c4b04ce5848529", "d54c90dc53121f2bc7f4fa14db69412defe343f15eb8af1c28e46f9ddd723c35"),
        ("7a90bdcac2a03895d80d8e28cbf688ca8dfda7bbb1f4980ac1ae1b71262b795a", "72241b193f54d66b4ed9212481acff1f0669954e94e4a561288b2399019f9b4d"),
    ],
    [
        ("801f0eca64dda545e5a6ad31681351f41a19187b46b499ec5b564c45df660e09", "cbb97b491b56db8d4b5bd12af521c37b7813c57e193da32ce6970ee0f9a1ca7e"),
        ("f833f4b622bbf4f657b8611b5372d9cada066d5bc91cfac042524c84d014681a", "259b42110bc52143ddf7e2a169b96c02ab79d43c162fbacd012b856f31f0f36b"),
    ],
    [
        ("49d26abc447ddb3fcba6ad52d695e845a2b79cecbcf8e9f58fcf53b23c593a03", "994fd5052341c2b210b6e38d5035651e3865056ecd48d4c3a36e6b4ff1343725"),
        ("32766a265517524649c64dceda78868b198c76005dc8dce70a6137e1ff2755c0", "03afe94898f8f4bef589ff2888f1e57318c41296f581e39a5eb690ce37ef10d0"),
    ],
];

fn leaf(version: u8, i: u8) -> Vec<u8> {
    let mut wire = vec![i; 32];
    let time = (100 - u32::from(i)).to_le_bytes();
    let bits = (0x1f001000 + u32::from(i)).to_le_bytes();
    wire.extend([time, time, bits, bits].concat());
    wire.extend([80 + i; 64]);
    wire.push(i + 3);
    wire.extend([0; 31]);
    wire.extend([i + 10, i + 10, i % 3]);
    for pool in 1..version {
        wire.extend([80 + 16 * pool + i; 64]);
        wire.push((i + pool) % 3);
    }
    wire
}

fn padded_entry<V: Version>(tree: &Tree<V>, index: u32, width: usize) -> Vec<u8> {
    let mut bytes = vec![0; width];
    tree.resolve_link(EntryLink::Stored(index))
        .unwrap()
        .node()
        .write(&mut bytes.as_mut_slice())
        .unwrap();
    bytes
}

fn check_tree<V: Version>(version: u8) {
    let branch = 0x10203040 + u32::from(version);
    let width = [180, 253, 326][usize::from(version - 1)];
    let first = V::from_bytes(branch, leaf(version, 0)).unwrap();
    let mut tree = Tree::<V>::new(1, vec![(0, Entry::new_leaf(first))], vec![]);
    for i in 0u8..64 {
        let n = u32::from(i) + 1;
        let wire = leaf(version, i);
        let data = V::from_bytes(branch, &wire).unwrap();
        assert_eq!(V::to_bytes(&data), wire);
        if i != 0 {
            let start = tree.len();
            let links = tree.append_leaf(data).unwrap();
            assert_eq!(links.len(), 1 + n.trailing_zeros() as usize);
            for (offset, link) in links.into_iter().enumerate() {
                assert!(matches!(link, EntryLink::Stored(index) if index == start + offset as u32));
            }
        }
        assert_eq!(tree.len(), 2 * n - n.count_ones());
        let root = tree.root_node().unwrap();
        assert_eq!(root.node().leaf_count(), u64::from(n));
        // Recreate from *only* the exposed persistent peaks, not bagging nodes.
        // get_peaks is private in 0.6.0, so use fixed separating positions.
        let (row, positions): (usize, &[u32]) = match n {
            11 => (0, &[14, 17, 18]),
            64 => (1, &[126]),
            _ => continue,
        };
        let (root_hex, cache_hex) = VECTORS[usize::from(version - 1)][row];
        assert_eq!(hex::encode(V::hash(root.data())), root_hex);
        let mut digest = Sha256::new();
        let peaks = positions.iter().map(|&position| {
            let bytes = padded_entry(&tree, position, width);
            digest.update(position.to_le_bytes());
            digest.update(&bytes);
            (position, Entry::<V>::from_bytes(branch, bytes).unwrap())
        }).collect();
        assert_eq!(hex::encode(digest.finalize()), cache_hex);
        let reloaded = Tree::<V>::new(tree.len(), peaks, vec![]);
        assert_eq!(V::to_bytes(reloaded.root_node().unwrap().data()), V::to_bytes(root.data()));
    }
}

#[test]
fn native_versioned_append_root_and_cache() {
    check_tree::<V1>(1);
    check_tree::<V2>(2);
    check_tree::<V3>(3);
}

fn check_codec<V: Version>(version: u8) {
    let branch = 0x37a5165b;
    let first = leaf(version, 0);
    for compact in ["fc", "fdfd00", "fdffff", "fe00000100", "feffffffff",
                    "ff0000000001000000", "ffffffffffffffffff"] {
        let field = hex::decode(compact).unwrap();
        let mut bytes = first[..144].to_vec();
        bytes.extend(field.repeat(3));
        for pool in 1..version {
            bytes.extend([80 + 16 * pool; 64]);
            bytes.extend(&field);
        }
        let data = V::from_bytes(branch, &bytes).unwrap();
        assert_eq!(V::to_bytes(&data), bytes);
        if field.len() == 9 {
            assert_eq!(bytes.len(), [171, 244, 317][usize::from(version - 1)]);
        }
    }
    let mut overlong_height = first.clone();
    drop(overlong_height.splice(144..145, [0xfd, 10, 0]));
    assert!(V::from_bytes(branch, overlong_height).is_err());
    // The pinned convenience decoder consumes only a prefix. It is not a
    // replacement for exact format, width, or padding checks at cache import.
    let mut trailing = first.clone();
    trailing.push(0xff);
    assert_eq!(V::to_bytes(&V::from_bytes(branch, trailing).unwrap()), first);
    let a = V::from_bytes(branch, &first).unwrap();
    let second = leaf(version, 1);
    let b = V::from_bytes(branch, &second).unwrap();
    let combined = V::to_bytes(&V::combine(&a, &b));
    assert_eq!(combined[112], 7);
    assert_eq!(combined[113..144], [0; 31]);

    // Out-of-domain native comparison: primitive_types::U256 addition in
    // NodeData::combine_inner panics rather than applying ZIP 221 work wrap.
    let mut max_work = first;
    max_work[112..144].fill(0xff);
    assert!(std::panic::catch_unwind(|| {
        let left = V::from_bytes(branch, max_work).unwrap();
        let right = V::from_bytes(branch, second).unwrap();
        V::combine(&left, &right)
    }).is_err());
}

#[test]
fn native_compact_bounds_and_work_overflow_discrepancy() {
    check_codec::<V1>(1);
    check_codec::<V2>(2);
    check_codec::<V3>(3);
}

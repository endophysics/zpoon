"""Verify the standalone Lean-only Action representative observations."""

import vectors
import vectors_reference as ref


def _note(lit):
    gd, pk = ref.point_repr(lit.q[0]), ref.point_repr(lit.r[0])
    value, rho, psi = 0x0102030405060708, 23, 42
    bits = ref.source_bits((ref.from_le(gd), 256), (ref.from_le(pk), 256),
                           (value, 64), (rho, 255), (psi, 255))
    hashed = ref.fold(lit.s, lit.q[1], ref.words(bits))
    ref.require(hashed is not None, 'representatives: undefined note fixture')
    rows = []
    for raw in (ref.R, ref.R + 1, 2**255 - 1):
        reduced = raw % ref.R
        point = ref.point_repr(ref.add(hashed, ref.scale(reduced, lit.r[0])))
        rows.append({'raw_r': ref.hex32(raw), 'reduced_r': ref.hex32(reduced),
                     'raw_point': point, 'reduced_point': point})
    return {'raw_origin': 'specialize/Primitives.noteCommit (raw ScalarBits)',
            'comparison_origin': 'Sinsemilla.commit (reduced Scalar)',
            'gd': gd, 'pk': pk, 'value': str(value), 'rho': ref.hex32(rho),
            'psi': ref.hex32(psi), 'randomizers': rows}


def _merkle(lit):
    level, left, right = 3, ref.Q, 7
    reduced = left % ref.Q

    def root(n):
        bits = ref.source_bits((level, 10), (n, 255), (right, 255))
        return ref.extract(ref.fold(lit.s, lit.q[0], ref.words(bits)))

    raw_root, reduced_root = root(left), root(reduced)
    ref.require(raw_root is not None and reduced_root is not None and raw_root != reduced_root,
                'representatives: Merkle fixture does not distinguish raw and reduced bits')
    return {'raw_origin': 'specialize/Primitives.merkleCRH (raw left bits)',
            'comparison_origin': 'specialize/Primitives.merkleCRH (reduced left bits)',
            'level': level, 'raw_left': ref.hex32(left), 'reduced_left': ref.hex32(reduced),
            'right': ref.hex32(right), 'raw_root': raw_root, 'reduced_root': reduced_root}


def verify(evidence, primitive):
    """Check both observations in each pair against the pinned affine oracle."""
    ref.require(not (evidence / 'lean.stderr').read_bytes(), 'representatives: nonempty Lean stderr')
    actual = vectors.read_json(evidence / 'lean.stdout')
    lit = ref.literals(primitive / 'literals', vectors.read_json(vectors.FROZEN))
    ref.require(isinstance(actual, dict) and set(actual) == {'note', 'merkle'},
                'representatives: invalid observation shape')
    note = _note(lit)
    ref.require(actual['note'] == note, 'representatives: NoteCommit observations differ from oracle')
    ref.require(vectors.canonical(actual['merkle']) == vectors.canonical(_merkle(lit)),
                'representatives: raw/canonical Merkle observations differ from oracle')
    return {'lean_randomizer_pairs': len(note['randomizers']), 'lean_merkle_pairs': 1,
            'native_observations': 0}

"""Supplied configured Testnet contexts only. No raw ancestry or block admission.

Use a pre-existing, independent integer source calculator and the separately
frozen implementation literals. H102 is a required discrepancy, not agreement.
The adapter compiles the original Zebra adjustment module without edits.
"""
import historical_difficulty_vectors as vectors


def cases(root):
    for vector in vectors.VECTORS:
        if vector.selector.kind != 'configuredTestnet':
            continue
        request = vector.as_json()
        selector = request.pop('selector')
        request.pop('id')
        request.update(nu7Activation=selector['nu7Activation'], powLimitBits=selector['powLimitBits'])
        literal = vectors.EXPECTED_OBSERVATIONS[vector.id]
        if vectors.source_bits(vector) != literal.source_bits:
            raise ValueError(f'independent source drift: {vector.id}')
        if vector.id == 'short-window-h103-agreement':
            yield 'missing-history', dict(request, history=[]), {'status': 'precondition', 'stage': 'history'}
        window = 102 if vector.candidate_height >= vector.selector.nu7_activation else 17
        yield vector.id, request, {'status': 'ok', 'window': window, 'bits': literal.native_bits}

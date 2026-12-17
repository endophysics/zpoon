"""Bind every mutation to one Lean invocation; check local proofs where required."""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

from observations import canonical_hash, identity
from v7_reference import compare
from v7_module_units import add_import

ROOT = Path(__file__).resolve().parents[1]
ENVELOPE = 'Zcash.Transaction.V7.Envelope.'
SHIELDED = 'Zcash.Transaction.V7.Shielded.'
TRANSPARENT = 'Zcash.Transaction.V7.Transparent.'
TRANSPARENT_BODY = {TRANSPARENT + 'decode_iff': (TRANSPARENT + 'decode', TRANSPARENT + 'BodySpec',
                                                TRANSPARENT + 'Metadata', TRANSPARENT + 'readRecord')}
ZIP219 = 'Zcash.Experimental.NU8.Zip219.'

# Independent of the assembler's module and example selection. Require local
# owners on both sides of each equivalence, not an import of the pristine API.
OUTER = {ENVELOPE + f'decode{mode}WithBudget_iff':
         (ENVELOPE + f'decode{mode}WithBudget', ENVELOPE + 'ViewWireSpec')
         for mode in ('Prefix', 'Exact', 'Checked')}
INNER = {
    SHIELDED + 'Sapling.decode_iff': (SHIELDED + 'Sapling.decode', SHIELDED + 'Sapling.BodySpec'),
    SHIELDED + 'Protocol.decode_iff': (SHIELDED + 'Protocol.decode', SHIELDED + 'Protocol.BodySpec'),
    SHIELDED + 'decodeWithBudget_iff': (SHIELDED + 'decodeWithBudget', SHIELDED + 'Source'),
}
POLICY = {ZIP219 + 'decidePolicy_iff':
          (ZIP219 + 'decidePolicy', ZIP219 + 'Permitted')}
FEES = 'Zcash.Experimental.NU8.Fees.'
FEE_SIGN = {FEES + 'checkFee7_iff': (FEES + 'checkFee7', FEES + 'Fee7')}
FEE_DIRECTION = {
    FEES + 'checkBundleDirection7_iff': (FEES + 'checkBundleDirection7', FEES + 'BundleDirection7'),
    FEES + 'bind7_iff': (FEES + 'bind7', FEES + 'Bound7', FEES + 'checkBundleDirection7_iff'),
}
REQUIRED = {'baseline': OUTER, 'coupled-zero': OUTER,
            'shielded-baseline': INNER, 'shielded-coupled-orchard-cross': INNER,
            'shielded-coupled-proof-u16': INNER,
            'transparent-baseline': TRANSPARENT_BODY, 'transparent-coupled-metadata': TRANSPARENT_BODY,
            'zip219-baseline': POLICY, 'zip219-coupled-zero-output': POLICY,
            'fees-baseline': FEE_SIGN | FEE_DIRECTION, 'fees-coupled-sign': FEE_SIGN,
            'fees-coupled-direction': FEE_DIRECTION}
OMISSIONS = {'coupled-zero', 'shielded-coupled-orchard-cross', 'zip219-coupled-zero-output',
             'transparent-coupled-metadata', 'fees-coupled-sign', 'fees-coupled-direction'}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def instrument(directory, label, body):
    if label not in REQUIRED:
        return body
    args = [str(directory / f'{label}.audit.json'), label, digest(body), *REQUIRED[label]]
    return (add_import(body, 'Zcash.Meta.V7IntegrityAudit', meta=True) +
            '\n#v7_mutation_audit ' + ' '.join(map(json.dumps, args)) + '\n')


@dataclass(frozen=True)
class Context:
    directory: Path
    lake: str
    audit: dict

    # In a relocated review, only directory is used for reads. The paths in
    # the command and even the audit directive in the source stay original.
    original_directory: Path | None = None
    original_root: Path = ROOT

    def experiment(self, unit, ids):
        return canonical_hash({'context': self.audit['binding'], 'unit': unit, 'caseIds': ids})

    def check(self, label, evidence, body, ids, requests, replies, *, omission=False):
        relative = Path('proof-omission') if omission else Path()
        directory = self.directory / relative
        original = (self.original_directory or self.directory) / relative

        def retained(path):
            return {**identity(path), 'path': str(original / path.name)}

        require(isinstance(evidence, dict), f'{label}: missing compilation evidence')
        require(evidence.get('caseIds') == ids, f'{label}: substituted cases')
        unit = directory / f'{label}.lean'
        require(compare(evidence.get('unit'), retained(unit)) and
                evidence['unit']['sha256'] == digest(instrument(original, label, body)),
                f'{label}: mutant source identity mismatch')
        invocation = evidence.get('invocation')
        job = 'mutation-' + label
        require(isinstance(invocation, dict), f'{label}: missing invocation')
        require(invocation.get('label') == job and invocation.get('cwd') == str(self.original_root / 'lean') and
                invocation.get('command') == [self.lake, 'env', 'lean', '--run', str(original / unit.name)] and
                compare(invocation.get('exitCode'), 0) and invocation.get('timedOut') is False and
                compare(invocation.get('timeoutSeconds'), 60), f'{label}: failed or foreign compilation')
        require(invocation.get('experimentSha256') == self.experiment(evidence['unit'], ids),
                f'{label}: stale invocation for source, cases or run context')
        for stream, path, expected in (
                ('stdin', directory / f'{label}.jsonl', requests),
                ('stdout', directory / f'{job}.stdout.log', replies),
                ('stderr', directory / f'{job}.stderr.log', None)):
            require(compare(invocation.get(stream), retained(path)), f'{label}: changed {stream} identity')
            if expected is not None:
                with path.open() as source:
                    require(compare(expected, [json.loads(line) for line in source]), f'{label}: changed {stream} rows')
        if label not in REQUIRED:
            require('audit' not in evidence, f'{label}: unexpected theorem audit')
            return False
        sidecar = directory / f'{label}.audit.json'
        require(compare(evidence.get('audit'), retained(sidecar)), f'{label}: substituted theorem audit')
        report = json.loads(sidecar.read_bytes())
        require(report.get('label') == label and report.get('bodySha256') == digest(body),
                f'{label}: theorem audit source mismatch')
        return check_declarations(label, report['theorems'], self.audit)


def check_declarations(label, reports, audit):
    required = REQUIRED[label]
    require([r['name'] for r in reports] == list(required), f'{label}: missing or substituted local equivalences')
    for row in reports:
        name = row['name']
        reference = audit['declarations'][name]['kernel']
        require(row.get('typeHash') == reference['typeHash'] and
                row.get('directTypeDependencies') == reference['directTypeDependencies'],
                f'{label}: altered theorem statement for {name}')
        require(set(row['axioms']) <= set(audit['allowedAxioms']), f'{label}: inadmissible theorem axioms')
        local = set(row['localKernelDependencies'])
        require({name, *required[name]} <= local, f'{label}: imported or missing local dependencies for {name}')
        if name in (SHIELDED + 'Protocol.decode_iff', SHIELDED + 'decodeWithBudget_iff'):
            require({SHIELDED + 'Protocol.PoolFlags', SHIELDED + 'Protocol.proofSize'} <= local,
                    f'{label}: missing local protocol shape definitions')
    return True

"""Bind a coupled mutation to its own local Lean theorems and probe invocation."""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

from observations import identity
from v7_reference import compare

ROOT = Path(__file__).resolve().parents[1]
ENVELOPE = 'Zcash.Transaction.V7.Envelope.'
SHIELDED = 'Zcash.Transaction.V7.Shielded.'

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
REQUIRED = {'baseline': OUTER, 'coupled-zero': OUTER,
            'shielded-baseline': INNER, 'shielded-coupled-orchard-cross': INNER,
            'shielded-coupled-proof-u16': INNER}
OMISSIONS = {'coupled-zero', 'shielded-coupled-orchard-cross'}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def instrument(directory, label, body):
    if label not in REQUIRED:
        return body
    args = [str(directory / f'{label}.audit.json'), label, digest(body), *REQUIRED[label]]
    return ('import Zcash.Meta.V7IntegrityAudit\n' + body + '\n#v7_mutation_audit ' +
            ' '.join(map(json.dumps, args)) + '\n')


@dataclass(frozen=True)
class Context:
    directory: Path
    lake: str
    audit: dict

    def check(self, label, evidence, body, requests, replies, *, omission=False):
        """Re-read every retained artifact. A successful --run alone proves no lemma."""
        directory = self.directory / 'proof-omission' if omission else self.directory
        require(isinstance(evidence, dict), f'{label}: missing compilation evidence')
        unit = directory / f'{label}.lean'
        sidecar = directory / f'{label}.audit.json'
        require(evidence.get('unit') == identity(unit) and
                evidence['unit']['sha256'] == digest(instrument(directory, label, body)),
                f'{label}: mutant source identity mismatch')
        require(evidence.get('audit') == identity(sidecar), f'{label}: substituted theorem audit')
        invocation = evidence['invocation']
        job = 'mutation-' + label
        require(invocation.get('label') == job and invocation.get('cwd') == str(ROOT / 'lean') and
                invocation.get('command') == [self.lake, 'env', 'lean', '--run', str(unit)] and
                invocation.get('exitCode') == 0 and invocation.get('timedOut') is False,
                f'{label}: failed or foreign compilation')
        for stream, path, expected in (
                ('stdin', directory / f'{label}.jsonl', requests),
                ('stdout', directory / f'{job}.stdout.log', replies),
                ('stderr', directory / f'{job}.stderr.log', None)):
            require(invocation.get(stream) == identity(path), f'{label}: changed {stream} identity')
            if expected is not None:
                with path.open() as source:
                    require(compare(expected, [json.loads(line) for line in source]), f'{label}: changed {stream} rows')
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

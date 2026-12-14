"""Resealed adversarial controls for the detached V7 audit consumer."""
import json


class AuditReviewControls:
    def test_v7_audit_semantics(self):
        if 'v7-shielded' not in self.selection:
            self.skipTest('V7 shielded component not selected')
        path = 'shielded/v7-integrity.json'
        original = (self.root / path).read_bytes()

        def check(label, reason, mutate):
            with self.subTest(case=label):
                report = json.loads(original)
                mutate(report)
                data = (json.dumps(report, sort_keys=True, separators=(',', ':')) + '\n').encode()
                self.check_resealed(path, data, reason)

        for key in ('pureImportGraph', 'probeImportGraph', 'shieldedProbeImportGraph', 'transparentProbeImportGraph'):
            check('missing ' + key, key + ': missing graph or root', lambda r, k=key: r.pop(k))
        for key, root in (('pureImportGraph', 'Zcash.Experimental.NU8'),
                          ('probeImportGraph', 'Zcash.Runtime.WireV7.Probe'),
                          ('shieldedProbeImportGraph', 'Zcash.Runtime.WireV7.ShieldedProbe'),
                          ('transparentProbeImportGraph', 'Zcash.Runtime.WireV7.TransparentProbe'),
                          ('stableImportGraph', 'Zcash')):
            check('missing root ' + root, key + ': missing graph or root',
                  lambda r, k=key, n=root: r[k].pop(n))

        spec = 'Zcash.Transaction.V7.Envelope.Spec'
        executable = 'Zcash.Transaction.V7.Envelope.Exec'
        check('direct forbidden import', 'pureImportGraph: import policy',
              lambda r: r['pureImportGraph'][spec].append(executable))

        def intermediate(report):
            graph = report['pureImportGraph']
            graph[spec].append('Zcash.AuditControlBridge')
            graph['Zcash.AuditControlBridge'] = [executable]
        check('intermediate forbidden import', 'pureImportGraph: import policy', intermediate)

        def stable(report):
            report['stableImportGraph']['Zcash'].append('Zcash.Experimental.NU8')
            report['stableImportGraph']['Zcash.Experimental.NU8'] = []
        check('stable experimental import', 'stableImportGraph: import policy', stable)

        def probe_import(report):
            graph = report['probeImportGraph']
            graph['Zcash.Runtime.WireV7.Probe'].append('Zcash.AuditControlBridge')
            graph['Zcash.AuditControlBridge'] = ['Zcash.Validation']
            graph['Zcash.Validation'] = []
        check('probe intermediate forbidden import', 'probeImportGraph: import policy', probe_import)

        for key in ('probeKernel', 'shieldedProbeKernel', 'transparentProbeKernel'):
            check('missing probe report ' + key, key + ': incomplete probe-root reports',
                  lambda r, k=key: r[k].pop(next(n for n in r[k] if n != 'main')))
            check('foreign probe report ' + key, key + ': incomplete probe-root reports',
                  lambda r, k=key: r[k].update({'foreign': r[k]['main']}))
            check('non-main axiom ' + key, key + ': inconsistent kernel report',
                  lambda r, k=key: r[k][next(n for n in r[k] if n != 'main')]['axioms'].append('sorryAx'))

        check('omitted declaration', 'incomplete owned declaration coverage',
              lambda r: r['declarations'].pop(next(iter(r['declarations']))))
        check('retyped declaration', 'inconsistent owned declaration',
              lambda r: r['declarations'][next(iter(r['declarations']))].update(kind='foreign'))

        def omit_private(report):
            rows = report['pureEvidence']['declarations']
            referenced = {dep for row in report['declarations'].values() for dep in row['dependencies']['owned']}
            name = next(n for n, row in rows.items() if row['visibility'] == 'private'
                        and row['homeModule'].startswith('Zcash.Transaction.V7.') and n not in referenced)
            del rows[name]
        check('omitted private owner', 'incomplete owned declaration coverage against contract', omit_private)

        def retype_principal(report):
            name = report['principalTheorems'][0]
            report['declarations'][name]['kind'] = 'defn'
            report['pureEvidence']['declarations'][name]['kind'] = 'defn'
        check('retyped principal in both representations', 'missing or retyped principal declaration',
              retype_principal)
        def omitted_principal(report):
            name = report['principalTheorems'][0]
            del report['declarations'][name]
            del report['pureEvidence']['declarations'][name]
        check('omitted principal in both representations', 'missing or retyped principal declaration',
              omitted_principal)
        def omitted_dependency(report):
            selected = report['declarations']
            name = next(dep for owner, row in selected.items()
                        for dep in row['dependencies']['owned']
                        if dep != owner and dep in selected and dep not in report['principalTheorems'])
            del selected[name]
            del report['pureEvidence']['declarations'][name]
        check('omitted referenced declaration in both representations',
              'incomplete owned declaration dependencies', omitted_dependency)
        def omit_both(report):
            key = next(k for k in report['probeKernel'] if k != 'main')
            del report['probeKernel'][key]
            del report['probeEvidence']['declarations'][key]
        check('omitted from both probe inventories', 'probeKernel: incomplete probe-root reports', omit_both)
        check('wrong probe identity', 'probeKernel: inconsistent kernel report',
              lambda r: r['probeKernel']['main'].update(name='foreign'))
        check('missing retained inventory', 'incomplete or malformed V7 retained evidence',
              lambda r: r.pop('pureEvidence'))

        def nonmain_axiom_both(report):
            name = next(n for n in report['probeKernel'] if n != 'main')
            report['probeKernel'][name]['axioms'].append('sorryAx')
            report['probeEvidence']['declarations'][name]['axioms'].append('sorryAx')
        check('disallowed axiom in both representations', 'probeKernel: forbidden axioms', nonmain_axiom_both)

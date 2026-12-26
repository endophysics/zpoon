"""Small selected contract and proof receipt without provisioned Lean artifacts."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import integrity
from lifecycle_review import AuditError, PACKAGE, _check_audit


FIRST = PACKAGE + '.first'
SECOND = PACKAGE + '.second'
MODEL = 'Zcash.Model'
SELECTED_OWNER = 'Zcash.Model.SelectedProofs'
FOCUSED_OWNER = 'Zcash.Model.FocusedProofs'
INDUCT = MODEL + '.Result'
TAG = INDUCT + '.ctorIdx'
IMPL = TAG + '._impl'
BRIDGE = MODEL + '.branch.eq_1'
LEAF = MODEL + '.helper'
ORPHAN = MODEL + '.unused'


def compiler(**changes):
    return dict(unsafe=False, partial=False, extern=False, safety='safe', implemented_by=None,
                compiler_lowering_of=None) | changes


class LifecycleAudit(unittest.TestCase):
    def setUp(self):
        self.contract = dict(integrity={'violations': []}, declarations=[], claims=[], import_graph=[
            dict(module=PACKAGE + '.Adapters', imports=[{'module': n} for n in (PACKAGE, MODEL, FOCUSED_OWNER)]),
            dict(module=PACKAGE, imports=[]), dict(module=MODEL, imports=[]),
            dict(module=SELECTED_OWNER, imports=[]), dict(module=FOCUSED_OWNER, imports=[]),
        ])
        self.audit = dict(selected={}, owned={}, compiler={TAG: compiler(implemented_by=IMPL)})

        self.add(INDUCT, 'induct', MODEL)
        self.add(TAG, 'defn', MODEL, dependencies=[INDUCT], runtime=compiler(implemented_by=IMPL))
        self.add(IMPL, 'defn', MODEL, omitted=True, type_digest=self.audit['owned'][TAG]['type'],
                 runtime=compiler(unsafe=True, safety='unsafe', compiler_lowering_of=TAG))
        self.add(BRIDGE, 'thm', SELECTED_OWNER, proof='10', focused=FOCUSED_OWNER,
                 proof_uses=[LEAF, 'List.mem'])
        self.add(LEAF, 'thm', MODEL, proof='20', proof_uses=['Nat.add_comm'])
        self.add(ORPHAN, 'thm', MODEL, proof='50', omitted=True)
        self.endpoint(FIRST, '30', [TAG], [BRIDGE], [FIRST, TAG, INDUCT, BRIDGE, LEAF])
        self.endpoint(SECOND, '40', [TAG], [], [SECOND, TAG, INDUCT])
        row = self.audit['selected'][FIRST]
        self.contract['claims'].append(dict(declaration=FIRST, premises=row['premises'],
                                            statement_dependencies=[TAG, 'Eq']))
        self.select()

    def select(self):
        self.contract.pop('digest', None)
        self.contract['digest'] = self.audit['contract'] = integrity.digest(self.contract)

    def add(self, name, kind, owner, *, proof=None, focused=None, dependencies=(), proof_uses=(),
            omitted=False, type_digest=None, runtime=None):
        digest = type_digest or integrity.digest({'declaration': name})
        self.contract['declarations'].append(dict(name_text=name, kind=kind, home_module=owner,
                                                  exported=True, type_digest=digest, axioms=[],
                                                  compiler=runtime or compiler(safety=None)))
        if not omitted:
            self.audit['owned'][name] = dict(home=owner, focusedHome=focused or owner, kind=kind,
                                             exported=True, type=digest, proof=proof,
                                             dependencies=list(dependencies), proofUses=list(proof_uses))

    def endpoint(self, name, proof, dependencies, proof_uses, closure):
        statement = {'const': [name + 'Statement', []]}
        digest = integrity.digest(statement)
        self.add(name, 'thm', PACKAGE, proof=proof, dependencies=dependencies,
                 proof_uses=proof_uses, type_digest=digest)
        self.audit['selected'][name] = dict(type=statement, typeDigest=digest, axioms=[], premises=[],
                                           proofTermHash=proof, closure=closure)

    def refused(self, stage):
        with self.assertRaises(AuditError) as error:
            _check_audit(self.contract, self.audit)
        self.assertEqual(error.exception.stage, stage)

    def test_unchanged_rooted_receipt(self):
        self.assertEqual(_check_audit(self.contract, self.audit), ({FIRST, SECOND}, {PACKAGE}))

    def test_empty_proof_graph(self):
        for row in self.audit['selected'].values():
            row['closure'] = []
        self.audit.update(owned={}, compiler={})
        self.refused('closure')

    def test_root_missing_from_its_recorded_closure(self):
        self.audit['selected'][FIRST]['closure'].remove(FIRST)
        self.refused('closure')

    def test_missing_owned_root(self):
        del self.audit['owned'][FIRST]
        self.refused('closure')

    def test_omitted_reachable_proof_dependency_cannot_be_treated_as_external(self):
        self.audit['selected'][FIRST]['closure'].remove(LEAF)
        del self.audit['owned'][LEAF]
        self.refused('closure')

    def test_omitted_reachable_ordinary_dependency(self):
        for row in self.audit['selected'].values():
            row['closure'].remove(INDUCT)
        del self.audit['owned'][INDUCT]
        self.refused('closure')

    def test_reported_union_is_not_a_substitute_for_each_rooted_closure(self):
        self.audit['selected'][FIRST]['closure'].remove(LEAF)
        self.audit['selected'][SECOND]['closure'].append(LEAF)
        self.refused('closure')

    def test_owned_inventory_cannot_contain_an_unreachable_node(self):
        self.audit['owned'][ORPHAN] = self.audit['owned'][LEAF] | dict(proof='50',
                                                                    type=integrity.digest({'declaration': ORPHAN}))
        self.refused('closure')

    def test_claim_premises_and_owned_statement_dependencies(self):
        row = self.audit['selected'][FIRST]
        row['premises'] = ['different premise']
        self.refused('metadata')
        row['premises'] = []
        self.audit['owned'][FIRST]['dependencies'] = []
        row['closure'] = [FIRST, BRIDGE, LEAF]
        self.refused('closure')

    def test_conflicting_endpoint_proof_identifiers(self):
        self.audit['selected'][FIRST]['proofTermHash'] = '40'
        self.refused('proof')

    def test_non_theorem_cannot_report_proof_uses(self):
        self.audit['owned'][TAG]['proofUses'] = [LEAF]
        self.refused('proof')

    def test_selected_metadata_and_focused_owner(self):
        row = self.audit['owned'][TAG]
        for field, value in (('kind', 'thm'), ('home', FOCUSED_OWNER), ('type', 'incorrect'),
                             ('exported', False), ('focusedHome', FOCUSED_OWNER)):
            with self.subTest(field=field):
                original = row[field]
                row[field] = value
                self.refused('metadata')
                row[field] = original
        self.audit['owned'][BRIDGE]['focusedHome'] = 'Zcash.Unrelated'
        self.refused('metadata')

    def test_missing_or_extra_compiler_substitution(self):
        original = self.audit['compiler'].pop(TAG)
        self.refused('compiler')
        self.audit['compiler'][TAG] = original
        self.audit['compiler'][IMPL] = compiler(unsafe=True, safety='unsafe', compiler_lowering_of=TAG)
        self.refused('compiler')

    def test_corrupted_compiler_substitution(self):
        original = self.audit['compiler'][TAG]
        for change in (dict(unsafe=True), dict(unsafe=0), dict(extern=True), dict(partial=True),
                       dict(implemented_by=MODEL + '.substitute')):
            with self.subTest(change=change):
                self.audit['compiler'][TAG] = original | change
                self.refused('compiler')

    def test_even_matching_compiler_receipt_requires_selected_forward_and_reverse_mapping(self):
        rows = {r['name_text']: r for r in self.contract['declarations']}
        rows[IMPL]['compiler']['compiler_lowering_of'] = MODEL + '.other.ctorIdx'
        self.select()
        self.refused('compiler')
        rows[IMPL]['compiler']['compiler_lowering_of'] = TAG
        rows[TAG]['compiler']['implemented_by'] = MODEL + '.substitute'
        self.audit['compiler'][TAG]['implemented_by'] = MODEL + '.substitute'
        self.select()
        self.refused('compiler')

    def test_omitted_native_implementation_still_needs_selected_metadata(self):
        self.contract['declarations'] = [r for r in self.contract['declarations'] if r['name_text'] != IMPL]
        self.select()
        self.refused('compiler')

    def test_selected_axiom_allowance_cannot_admit_a_native_certificate(self):
        axioms = ['example._native.native_decide.ax_1_1']
        next(r for r in self.contract['declarations'] if r['name_text'] == FIRST)['axioms'] = axioms
        self.audit['selected'][FIRST]['axioms'] = axioms
        self.select()
        self.refused('metadata')


if __name__ == '__main__':
    unittest.main()

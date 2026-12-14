"""Literal ZIP 248/273 examples and independent reference controls."""
import sys
import unittest
from copy import deepcopy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_reference as outer
import v7_shielded_reference as shielded
import fees_reference
import v7_transparent_cases as cases
import v7_transparent_reference as ref


class V7TransparentReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {x['id']: x for x in cases.cases()}

    def observe(self, name):
        return ref.observe(self.rows[name]['request'])

    def test_literal_absent_and_output(self):
        self.assertEqual(self.observe('absent'), {'start':'0', 'stop':'19',
            'transparent': {'type':'0','variant':None,'status':'absent'}, 'opaque':[],
            'reconstructed':'0700008020a387875b16a53700000000000000'})
        o = self.observe('legacy-out')
        self.assertEqual(o['reconstructed'], '0700008020a387875b16a53700000000000100000e000107000000000000000151000000')
        t = o['transparent']
        self.assertEqual(t['effect'], ['0',['18','35'],['20','21'],['21','35']])
        self.assertEqual(t['counts'], [['21','22','00'],['22','23','01'],['33','34','00'],['34','35','00']])
        self.assertEqual(t['outputs'], [{'kind':'legacy','index':'0','ordinal':'0','span':['23','33'],
            'value':['7',['23','31','0700000000000000']], 'scriptLength':['31','32','01'],
            'scriptPubKey':['32','33','51']}])
        self.assertIsNone(t['auth']); self.assertIsNone(t['lockTime']); self.assertEqual(t['balance'],'0')

    def test_literal_input_and_metadata(self):
        t = self.observe('legacy-in')['transparent']; x = t['inputs'][0]
        self.assertEqual([x['kind'], x['index'], x['prevoutIndex'][0], x['sequence'][0]],
                         ['legacy','0','1','4294967294'])
        self.assertEqual(t['lockTime'][0], '0')
        self.assertEqual(x['auth']['info'][2], '00')
        self.assertEqual(x['auth']['scriptSig'][2], '51')
        a = self.observe('unknown-info')['transparent']['inputs'][0]['auth']
        self.assertEqual((a['variant'],a['associatedData'][2],a['scriptSig'][2]), ('129','00fe','5152'))
        self.assertFalse(self.observe('unknown-info')['transparent']['checks']['legacyVariants'])

    def test_literal_failures(self):
        failures = {'missing-pq-counts':('effect','truncated'),'empty':('shape','empty'),
            'missing-lock':('effect','truncated'),'unexpected-lock':('effect','trailingBytes'),
            'trailing-effect':('effect','trailingBytes'),'trailing-auth':('auth','trailingBytes'),
            'zero-extra':('auth','nonCanonical'),'empty-info':('auth','nonCanonical'),
            'missing-auth':('pair','missingAuth'),'extra-auth':('pair','surplusAuth'),
            'delta-only':('pair','missingEffect'),'short-input':('effect','truncated'),
            'short-pq-output':('effect','truncated'),'huge-count':('effect','truncated'),
            'nonminimal-count':('effect','nonCanonical'),'huge-info':('auth','truncated'),
            'short-auth':('auth','truncated'),'nonminimal-info':('auth','nonCanonical'),
            'surplus-record':('auth','trailingBytes'),'short-adjacent':('effect','truncated'),
            'items-refused':('effect','resourceRefused'),'items-preflight':('effect','truncated'),
            'payload-refused':('envelope','resourceRefused'),'outer-trailing-exact':('envelope','trailingBytes')}
        for name, (stage,error) in failures.items():
            with self.subTest(name=name):
                self.assertEqual(self.observe(name), {'stage':stage,'error':error})
        self.assertNotIn('error',self.observe('failure-then-healthy'))

    def test_original_binding_and_composition(self):
        a,b = (self.rows[n]['request'] for n in ('mixed','mixed-other'))
        self.assertEqual(a['bytes'],b['bytes']); self.assertNotEqual(a['start'],b['start'])
        x,y = self.observe('mixed'),self.observe('mixed-other')
        for req, result in ((a,x),(b,y)):
            self.assertEqual(result['reconstructed'],req['bytes'][2*int(req['start']):2*int(req['limit'])])
            t = result['transparent']
            self.assertEqual([len(t[k]) for k in ('inputs','pqInputs','outputs')],[2,4,8])
            self.assertEqual([v['ordinal'] for v in t['outputs']],list(map(str,range(8))))
            self.assertEqual(t['outputs'][0]['scriptPubKey'][2], '6a')
            self.assertEqual(t['outputs'][1]['value'][0], '0')
            self.assertEqual(t['inputs'][0]['hash'][2], t['pqInputs'][0]['hash'][2])
            self.assertEqual(t['inputs'][1]['auth']['associatedData'][2], 'aa')
            self.assertEqual([r[:4] for r in result['opaque']], [
                ['delta', '0', '0', '0'], ['delta', '1', '7', '9'],
                ['effect', '1', '7', '9'], ['auth', '1', '7', '9']])
            self.assertEqual(result['opaque'][0][4][:2], t['delta'][1])
        self.assertNotEqual(x['transparent']['balance'],y['transparent']['balance'])
        self.assertNotEqual(x['transparent']['inputs'][0]['hash'][2],y['transparent']['inputs'][0]['hash'][2])
        outside = self.observe('changed-outside-window')
        self.assertEqual(x, outside)
        neighbor = self.observe('changed-neighbor')
        self.assertEqual(x['transparent'], neighbor['transparent'])
        self.assertNotEqual(x['opaque'], neighbor['opaque'])
        self.assertNotEqual(x['reconstructed'], neighbor['reconstructed'])
        allp = self.rows['all-pools']['request']
        self.assertNotIn('error',self.observe('all-pools'))
        pools = shielded.observe(allp)
        self.assertTrue(all(p['status'] == 'projected' for p in pools['pools']))
        env = outer.observe({**allp,'op':'exact','queries':[]})
        cb = next(e[2] for e in env['value']['effects'] if e[0] == '1')
        self.assertNotIn('error', fees_reference.coinbase(cb))
        self.assertTrue(self.observe('coinbase')['transparent']['coinbase'])
        self.assertFalse(self.observe('coinbase-input')['transparent']['checks']['coinbaseInputs'])

    def test_pq_raw_and_local_checks(self):
        for name in ('pq-out','pq-zero','pq-money-max','long-pq-script','items-exact','payload-exact'):
            self.assertNotIn('error',self.observe(name))
        for name in ('negative','pq-min','pq-max','pq-money-over','pq-format','pq-scheme'):
            self.assertFalse(self.observe(name)['transparent']['checks']['pqCreation'])
        self.assertEqual(self.observe('pq-min')['transparent']['outputs'][0]['value'][0],'-9223372036854775808')
        self.assertFalse(self.observe('null-pq')['transparent']['checks']['pqNonNull'])
        self.assertFalse(self.observe('pq-unknown-info')['transparent']['checks']['pqVariants'])
        self.assertEqual(len(bytes.fromhex(self.observe('long-pq-script')['transparent']['pqInputs'][0]['auth']['scriptSig'][2])),11000)
        o = self.observe('pq-out')['transparent']['outputs'][0]
        self.assertEqual(int(o['span'][1])-int(o['span'][0]),42)
        self.assertEqual((o['value'][0],o['format'][0],o['scheme'][0]),('9','0','1'))

    def test_serializer_and_strict_comparison(self):
        for name in ('legacy-in','legacy-out','pq-in','pq-out','mixed','mixed-other','unknown-info','negative','long-pq-script'):
            request = self.rows[name]['request']; result = self.observe(name); t = result['transparent']
            effect, auth = ref.encode_payloads(t); source = bytes.fromhex(request['bytes'])
            start,end = map(int,t['effect'][3]); self.assertEqual(effect,source[start:end])
            if t['auth']:
                start,end = map(int,t['auth'][3]); self.assertEqual(auth,source[start:end])
            else: self.assertIsNone(auth)
        result = self.observe('mixed'); poison = deepcopy(result)
        poison['transparent']['outputs'][3]['ordinal'] = '0'
        self.assertFalse(ref.compare(result,poison))
        poison = deepcopy(result); poison['transparent']['checks']['legacyValues'] = 1
        self.assertFalse(ref.compare(result,poison))
        poison = deepcopy(result['transparent']); poison['outputs'][3]['value'][0] = '99'
        with self.assertRaises(ValueError): ref.encode_payloads(poison)

    def test_prefix_is_outer_only_and_auth_order_is_visible(self):
        req = self.rows['outer-trailing-exact']['request']
        self.assertEqual(self.observe('outer-trailing-exact')['error'], 'trailingBytes')
        prefix = outer.observe({**req, 'op':'prefix', 'queries':[]})
        self.assertNotIn('error', prefix)
        self.assertEqual(int(prefix['stop']) + 1, int(req['limit']))
        a = self.observe('auth-distinct')['transparent']
        b = self.observe('auth-reordered')['transparent']
        self.assertEqual([a['inputs'][0]['auth']['variant'],a['pqInputs'][0]['auth']['variant']],['1','2'])
        self.assertEqual([b['inputs'][0]['auth']['variant'],b['pqInputs'][0]['auth']['variant']],['2','1'])
        self.assertEqual(self.observe('auth-wrong-boundary'), {'stage':'auth','error':'truncated'})
        self.assertEqual(self.observe('script-short-adjacent'), {'stage':'auth','error':'truncated'})
        for n in (252,253):
            t = self.observe(f'outputs-{n}')['transparent']
            self.assertEqual(len(t['outputs']),n)
            self.assertEqual(t['counts'][1][2], 'fc' if n == 252 else 'fdfd00')
            t = self.observe(f'info-{n}')['transparent']
            self.assertEqual(t['inputs'][0]['auth']['infoLength'][2], 'fc' if n == 252 else 'fdfd00')
        self.assertNotIn('error',self.observe('total-payload-exact'))
        self.assertEqual(self.observe('total-payload-refused'), {'stage':'envelope','error':'resourceRefused'})
        self.assertNotIn('error',self.observe('four-list-items-exact'))
        self.assertEqual(self.observe('four-list-items-short'), {'stage':'effect','error':'resourceRefused'})
        self.assertEqual(self.observe('missing-second-kind-auth'), {'stage':'auth','error':'truncated'})
        self.assertEqual(self.observe('physical-zero-delta'), {'stage':'envelope','error':'nonCanonical'})
        self.assertEqual(self.observe('truncated-pq-input'), {'stage':'effect','error':'truncated'})
        self.assertEqual(self.observe('huge-script-length'), {'stage':'auth','error':'truncated'})
        self.assertEqual(self.observe('nonminimal-script-length'), {'stage':'auth','error':'nonCanonical'})
        self.assertEqual(self.observe('auth-payload-refused'), {'stage':'envelope','error':'resourceRefused'})
        self.assertFalse(self.observe('coinbase-pq-input-only')['transparent']['checks']['coinbaseInputs'])
        t = self.observe('max-le32')['transparent']
        self.assertEqual([t['inputs'][0]['prevoutIndex'][0], t['inputs'][0]['sequence'][0], t['lockTime'][0]],
                         ['4294967295'] * 3)
        self.assertEqual(self.observe('malformed-output-script')['transparent']['outputs'][0]['scriptPubKey'][2], '4cff')
        self.assertEqual(self.observe('multi-signature-nonall')['transparent']['inputs'][0]['auth']['scriptSig'][2], '023001023002ae')
        self.assertEqual(self.observe('auth-count-prefix'), {'stage':'auth','error':'trailingBytes'})

    def test_inventory_is_ordered_and_frozen(self):
        rows = cases.cases(); self.assertEqual(len(cases.validate_inventory(rows)),len(rows))
        for changed in (rows[1:], rows+[rows[0]], list(reversed(rows))):
            with self.assertRaises(ValueError): cases.validate_inventory(changed)
        changed = deepcopy(rows); changed[0]['request']['bytes'] += '00'
        with self.assertRaises(ValueError): cases.validate_inventory(changed)


if __name__ == '__main__':
    unittest.main()

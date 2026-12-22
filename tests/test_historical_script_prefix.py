import pathlib
import sys
import unittest
from copy import deepcopy

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import historical_script_prefix as prefix


class PrefixControls(unittest.TestCase):
    def setUp(self):
        def inp(index):
            return dict(inputIndex=index, events=[dict(kind='hash', output='aa'),
                        dict(kind='attempt', key='11'), dict(kind='verify', key='11',
                        digest='00' * 32, result=index == 0)],
                        sha256d=[dict(kind='hash', algorithm='hash256', input='12', output='00' * 32)])
        self.source = [dict(job=dict(txIndex=0), inputs=[]),
                       dict(job=dict(txIndex=1), inputs=[inp(0)]),
                       dict(job=dict(txIndex=2), inputs=[inp(0), inp(1)])]

    def test_mutations_only_touch_selected_events(self):
        for stage in ('old-missing', 'old-surplus', 'old-reorder', 'old-foreign-key',
                      'old-wrong-digest', 'old-earlier-digest'):
            with self.subTest(stage=stage):
                original = deepcopy(self.source)
                changed = prefix._mutate(self.source, stage)
                selected = 0 if stage == 'old-earlier-digest' else 1
                events = original[-1]['inputs'][selected]['events']
                actual = changed[-1]['inputs'][selected]['events']
                if stage == 'old-missing':
                    self.assertEqual(actual, events[:-1])
                elif stage == 'old-surplus':
                    self.assertEqual(actual, events + events)
                elif stage == 'old-reorder':
                    self.assertEqual(actual, [events[1], events[0], *events[2:]])
                elif stage == 'old-foreign-key':
                    events[-1]['key'] = ''
                    self.assertEqual(actual, events)
                else:
                    events[-1]['digest'] = '01' + '00' * 31
                    self.assertEqual(actual, events)
                original[-1]['inputs'][selected]['events'] = actual
                self.assertEqual(changed, original)
                self.assertNotEqual(changed, self.source)

    def test_zip_batches_are_exact_and_ordered(self):
        component = dict(stage='prevouts', index=1, personalization='00' * 16, input='01', digest='11' * 32)
        final = dict(stage='final', index=1, personalization='00' * 16, input='02', digest='22' * 32)
        def reply(item):
            return dict(request={**{k: item[k] for k in ('stage', 'index', 'personalization', 'input')},
                                 'job': 7, 'occurrence': 2, 'request': 42, 'version': 3},
                        digest=item['digest'])
        batches = [[reply(component)], [reply(final)]]
        for altered in ([batches[1], batches[0]], [batches[0] + batches[1]], batches[:-1]):
            with self.subTest(altered=altered), self.assertRaisesRegex(ValueError, 'exact ZIP signing requests'):
                prefix._batches(dict(batches=altered), batches)
        corrupt = deepcopy(batches)
        corrupt[1][0]['digest'] = '33' * 32
        with self.assertRaisesRegex(ValueError, 'exact ZIP signing requests'):
            prefix._batches(dict(batches=corrupt), batches)

    def test_wrong_digest_requires_new_negative_transport_echo(self):
        job = dict(rawSha256='a', parentHash='b', profileSha256='c', height=103, txIndex=2)
        item = self.source[-1]['inputs'][1]
        item['events'][0]['input'] = '12'
        capture = [dict(job=job, branch=0, version=1, inputs=[item])]
        report = dict(captured=capture, checked=prefix._mutate(self.source, 'old-wrong-digest'),
                      batches=[], challenge='old-wrong-digest')
        row = dict(request=dict(job=7), scriptCheck=report, trace=[], saplingTrace=[], historyTrace=[])
        calls = [dict(channel='script', requests=[pending], replies=[dict(request=pending, result=result)])
                 for pending, result in prefix._events(capture, 7)]
        challenge = deepcopy(calls[-1])
        challenge['requests'][0]['event']['digest'] = '01' + '00'*31
        self.assertEqual(prefix.wire([row], iter([*calls, challenge]), 'native')['wrongMessageTrial'], 1)
        stale = dict(challenge, replies=calls[-1]['replies'])
        positive = dict(challenge, replies=[dict(challenge['replies'][0], result=True)])
        for stream in (calls, [*calls, stale], [*calls, positive]):
            with self.assertRaisesRegex(ValueError, 'wrong-message ECDSA transport echo'):
                prefix.wire([row], iter(stream), 'native')

    def test_wire_rejects_unexpected_extra_call(self):
        row = dict(request=dict(job=1), scriptCheck=None, trace=[], saplingTrace=[], historyTrace=[])
        self.assertEqual(prefix.wire([row], iter([]), 'local'), {})
        with self.assertRaisesRegex(ValueError, 'surplus provider monitor'):
            prefix.wire([row], iter([dict(channel='batch')]), 'local')

    def test_wire_challenge_uses_actual_capture(self):
        job = dict(rawSha256='a', parentHash='b', profileSha256='c', height=103, txIndex=2)
        event = dict(kind='hash', algorithm='sha256', input='00', output='11',
                     phase='lock', program='', pc=0, ordinal=0, opcode=168)
        capture = [dict(job=job, version=1, branch=0,
                        inputs=[dict(inputIndex=1, events=[event], sha256d=[])])]
        checked = deepcopy(capture)
        checked[0]['inputs'][0]['events'][0]['output'] = '22'
        row = dict(request=dict(job=7), scriptCheck=dict(captured=capture, checked=checked, batches=[]),
                   trace=[], saplingTrace=[], historyTrace=[])
        context = dict(source=dict(rawSha256='a', parent='b', profile='c', height=103),
                       job=7, transaction=2, version=1, branch=0, input=1, ordinal=0)
        pending = dict(kind='event', context=context, event=dict(event, output=''))
        call = dict(channel='script', requests=[pending], replies=[dict(request=pending, result='11')])
        self.assertEqual(prefix.wire([row], iter([call]), 'local'), {'event': 1})
        altered = deepcopy(call)
        altered['replies'][0]['result'] = '22'
        with self.assertRaises(ValueError):
            prefix.wire([row], iter([altered]), 'local')


if __name__ == '__main__':
    unittest.main()

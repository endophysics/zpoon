"""Duplex controls for converting one legacy switch to staged commands."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))

from bonsai_session import Session
from test_nu8_stream_reports import physical
from v7_digest_json import encoded, loads


OWNER = {'session': 7, 'generation': 2}
DETACH = dict(OWNER, op='switch', detach=[1], blocks=[])
OBSERVE = dict(OWNER, op='observe')


def fixture(quota):
    """Minimal LF/assembly peer; no block or consensus validation is simulated."""
    invocation = 0
    height, generation = 600, 2
    active = None

    def reply(status, *, reason='', committed=False):
        nonlocal invocation
        body = dict(session=7, generation=generation, height=height, status=status, reason=reason, progress=0)
        sys.stdout.buffer.writelines(physical(body, invocation=invocation, committed=committed))
        sys.stdout.buffer.flush()
        invocation += 1

    def refuse(reason):
        if active is not None:
            active.setdefault('error', reason)
        else:
            reply('operational', reason=reason)

    def switch(handles):
        nonlocal height, generation
        if handles:
            height, generation = 599, generation + 1
        reply('ok', committed=bool(handles))

    reply('initialized')
    for line in sys.stdin.buffer:
        if len(line) > quota:
            refuse('frame exceeds operational limit')
            continue
        request = loads(line)
        op = request['op']
        if op == 'switchBegin':
            active = {'detach': []}
        elif op == 'switchDetach' and active is not None:
            active['detach'].append(request['handle'])
        elif op == 'switchEnd' and active is not None:
            current, active = active, None
            if 'error' in current:
                refuse(current['error'])
            else:
                switch(current['detach'])
        elif op == 'switch':
            if not isinstance(request['blocks'], list) or not isinstance(request['detach'], list):
                refuse('expected JSON array')
            elif any(type(h) is not int or h < 0 for h in request['detach']):
                refuse('expected natural handle')
            elif request['blocks']:
                refuse('invalid block record')
            else:
                switch(request['detach'])
        elif op == 'observe':
            reply('ok')
        else:
            refuse('unexpected switch part')


class Staging(unittest.TestCase):
    def test_malformed_arrays_are_not_empty_arrays(self):
        malformed = [dict(DETACH, blocks={}), dict(DETACH, blocks=''), dict(DETACH, blocks=None),
                     dict(DETACH, detach={}), dict(DETACH, detach=''), dict(DETACH, detach=[True]),
                     dict(DETACH, blocks=[{'sourceHex': '00'}])]
        for wire_input in (False, True):
            with self.subTest(wire_input=wire_input), tempfile.TemporaryDirectory() as tmp:
                sent = Path(tmp) / 'sent'
                with Session([sys.executable, '-B', __file__, 'peer', '4096'], stdin_path=sent) as worker:
                    worker.receive()

                    def exchange(request):
                        return worker.exchange(encoded(request)) if wire_input else worker.exchange_json(request)

                    for expected_id, request in enumerate(malformed, 1):
                        result = exchange(request)
                        self.assertEqual((result['status'], result['height'], result['generation']),
                                         ('operational', 600, 2))
                        self.assertFalse(worker.outcome['committed'])
                        self.assertEqual(worker.outcome['invocation'], expected_id)
                    valid = exchange(DETACH)
                    self.assertEqual((valid['status'], valid['height'], valid['generation']), ('ok', 599, 3))
                    self.assertTrue(worker.outcome['committed'])
                    self.assertEqual(worker.outcome['invocation'], len(malformed) + 1)
                    observe = dict(OBSERVE, generation=3)
                    self.assertEqual(exchange(observe)['height'], 599)
                    self.assertEqual(worker.outcome['invocation'], len(malformed) + 2)
                    worker.finish()
                expected = malformed + [dict(OWNER, op='switchBegin'), dict(OWNER, op='switchDetach', handle=1),
                                        dict(OWNER, op='switchEnd'), observe]
                self.assertEqual(sent.read_bytes(), b''.join(map(encoded, expected)))

    def test_physical_quota_refuses_once_and_observe_continues(self):
        begin, end = (dict(OWNER, op=op) for op in ('switchBegin', 'switchEnd'))
        self.assertEqual(len(encoded(begin)), 48)
        self.assertEqual(len(encoded(end)), 46)
        self.assertEqual(len(encoded(OBSERVE)), 44)
        for cap, wrapper in ((46, False), (46, True), (47, False), (48, False)):
            with self.subTest(cap=cap, wrapper=wrapper), tempfile.TemporaryDirectory() as tmp:
                sent = Path(tmp) / 'sent'
                option = 'hidden-cap' if wrapper else Path('--frame-bytes')
                args = [sys.executable, '-B', __file__, 'peer', option, str(cap)]
                kwargs = {'input_frame_bytes': cap} if wrapper else {}
                with Session(args, stdin_path=sent, **kwargs) as worker:
                    worker.receive()
                    answer = worker.exchange_json(DETACH)
                    self.assertEqual((answer['status'], answer['reason']), ('operational', 'frame exceeds operational limit'))
                    self.assertFalse(worker.outcome['committed'])
                    self.assertEqual(worker.outcome['invocation'], 1)
                    healthy = worker.exchange(encoded(OBSERVE))
                    self.assertEqual((healthy['status'], healthy['height'], healthy['generation']), ('ok', 600, 2))
                    self.assertEqual(worker.outcome['invocation'], 2)
                    worker.finish()
                request = [DETACH] if cap < 48 else [begin, dict(OWNER, op='switchDetach', handle=1), end]
                self.assertEqual(sent.read_bytes(), b''.join(map(encoded, [*request, OBSERVE])))


if __name__ == '__main__':
    if sys.argv[1:2] == ['peer']:
        fixture(int(sys.argv[-1]))
    else:
        unittest.main()

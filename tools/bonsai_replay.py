#!/usr/bin/env python3
"""Issue new configured Bonsai observations using known programs and retained inputs only."""
import argparse
from pathlib import Path
import shutil

import bonsai_acceptance_qualification as acceptance
import bonsai_concrete_qualification as concrete
import bonsai_selection_qualification as selection
import bonsai_vm_qualification as vm
from bonsai_programs import LEAN, NATIVE, ROOT, add_arguments, programs
from v7_digest_json import encoded


def issue(args):
    paths = {key: getattr(args, key).resolve(strict=True) for key in NATIVE}
    paths.update({key: ROOT / 'lean/.lake/build/bin' / name for key, name in LEAN.items()})
    ids = programs(paths)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    inputs = args.inputs.resolve(strict=True)
    worker = out / 'worker'
    # No worker command, program, output or identity file comes from the previous run.
    for subdir in ('worker/Prefix-complete', 'worker/MixedFixtures', 'upstream'):
        shutil.copytree(inputs / subdir, out / subdir)
    campaign = worker / 'Campaign'
    campaign.mkdir()
    for case in acceptance.CASES:
        for suffix in ('.request.json', '.json'):
            name = case + suffix
            shutil.copyfile(inputs / 'worker/Campaign' / name, campaign / name)
    shutil.copyfile(ROOT / 'fixtures/v7-pq/signatures.json', out / 'signatures.json')
    native = [word for key in NATIVE for word in ('--' + key, str(paths[key]))]
    for driver, roles in (
        (concrete, ['--probe', str(paths['probe']), '--native', str(paths['pq']),
                    '--upstream-vectors', str(out / 'upstream/vectors')]),
        (vm, ['--probe', str(paths['vm']), '--native', str(paths['pq'])]),
        (acceptance, ['--worker', str(paths['worker']), '--campaign', str(campaign), *native]),
        (selection, ['--worker', str(paths['selection']), '--evidence', str(worker), *native]),
    ):
        driver.main([*roles, '--output', str(out)])
        if programs(paths) != ids:
            raise ValueError('Bonsai executable changed during ' + driver.__name__)
    (out / 'identities.json').write_bytes(encoded(ids))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, required=True, help='retained bonsai directory')
    parser.add_argument('--output', type=Path, required=True, help='absent output directory')
    add_arguments(parser)
    issue(parser.parse_args())

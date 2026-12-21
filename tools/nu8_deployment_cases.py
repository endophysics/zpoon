#!/usr/bin/env python3
"""Create prospective profile variants, never an accepted historical lineage.

Changing a parameter after a cut does not authenticate that cut. Every variant
must be replayed from genesis under its exact profile identity before use.
"""
import argparse
import copy
import json
from pathlib import Path


def profiles(base, activation, cut):
    if activation <= cut:
        raise ValueError('activation must follow the unchanged cut')
    old = base['consensus']
    streams = [s for s in old['subsidy']['fundingStreams'] if s['id'] in (2, 3) and s['endHeight'] > cut]
    if not streams or any(s['startHeight'] > cut for s in streams):
        raise ValueError('base needs active streams at the cut')
    # Earlier stream history, subsidy and reserve remain unchanged through cut.
    for label, end, reissue in [('funding-before', activation - 1, activation + 1),
                                 ('funding-at', activation, activation),
                                 ('funding-after', activation + 2, activation - 1)]:
        if end <= cut or min(reissue, old['nu7']['nsmReissuanceHeight']) <= cut:
            raise ValueError('funding and reissuance must change only after cut')
        p = copy.deepcopy(base)
        p['profileId'] = 'deployment-' + label + '-a' + str(activation)
        p['network']['name'] = p['profileId'].replace('-', '_')
        # Preserve the base's declared historical provider compatibility.
        p['consensus']['activations']['nu8'] = activation
        p['consensus']['nu7']['nsmReissuanceHeight'] = reissue
        for s in p['consensus']['subsidy']['fundingStreams']:
            if s['id'] in (2, 3) and s['endHeight'] > cut:
                s['endHeight'] = end
        yield label, p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', required=True, type=Path)
    parser.add_argument('--activation', required=True, type=int)
    parser.add_argument('--cut', required=True, type=int)
    parser.add_argument('--output', required=True, type=Path)
    a = parser.parse_args()
    variants = list(profiles(json.loads(a.base.read_bytes()), a.activation, a.cut))
    a.output.mkdir(parents=True, exist_ok=False)
    for name, profile in variants:
        (a.output / (name + '.json')).write_text(json.dumps(profile, sort_keys=True, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()

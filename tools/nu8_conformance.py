"""Bounded NU8 generation, fresh execution, reduction and detached review."""
import json
from pathlib import Path


def register(commands):
    parser = commands.add_parser('nu8-conformance', help=__doc__)
    actions = parser.add_subparsers(dest='operation', required=True)
    for name in ('generate', 'run', 'reduce', 'replay'):
        sub = actions.add_parser(name)
        sub.add_argument('--inputs', type=Path, required=True, help='retained transition worker directory')
        if name != 'replay':
            sub.add_argument('--output', type=Path, required=True, help='fresh output directory')
        if name == 'generate':
            sub.add_argument('--seed', type=int, required=True)
            sub.add_argument('--broader', action='store_true', help='generate signed branches and variable deployments')
            sub.add_argument('--shielded-factory', type=Path, help='historical test-note prover')
            sub.add_argument('--ironwood-factory', type=Path, help='shielded-native with fixture-factory')
            sub.add_argument('--miner', type=Path, required=True)
            sub.add_argument('--factory', type=Path, required=True)
            sub.add_argument('--workers', type=int, default=4, choices=range(1, 7))
            sub.add_argument('--parallel', type=int, default=1, choices=(1, 2))
        if name in ('run', 'reduce'):
            sub.add_argument('--providers', type=Path, required=True, help='selected acceptance provider workspace')
            sub.add_argument('--reference', type=Path, required=True, help='modern-transition build directory')
            sub.add_argument('--audits', type=Path, required=True, help='current Audits/Full and Selection records')
        if name == 'run':
            sub.add_argument('--generated', type=Path, required=True)
            sub.add_argument('--jobs', type=int, default=1, choices=range(1, 5), help='independent campaign lanes')
            sub.add_argument('--challenge', choices=('continuation', 'authorization', 'shielded', 'publication'),
                             help='leaf observer control or broader associated-provider control')
        if name == 'reduce':
            sub.add_argument('--failure', type=Path, required=True, help='failed run capsule, not a seed')
            sub.add_argument('--digest', required=True, help='authenticated failed run manifest SHA-256')
            sub.add_argument('--budget', type=int, choices=range(3), default=2,
                             help='proposal attempts after compulsory fresh reproduction')
        if name == 'replay':
            sub.add_argument('--evidence', type=Path, required=True)
            sub.add_argument('--digest', required=True, help='authenticated manifest SHA-256')
            sub.add_argument('--archive', type=Path, help='issue a new checked retained-only .tar.xz')
            sub.add_argument('--output', type=Path, help='reissue pinned reviewed observations with a corrected report')


def execute(args):
    if args.operation == 'generate':
        if args.broader:
            import nu8_generated_branches as branches
            branches.generate(args)
            return 0
        if args.shielded_factory or args.ironwood_factory:
            raise ValueError('shielded factories require --broader')
        import nu8_generated_blocks as blocks
        blocks.generate(args.inputs.resolve(strict=True), args.output.resolve(), args.seed,
                        args.miner.resolve(strict=True), args.factory.resolve(strict=True), args.workers, args.parallel)
        return 0
    import nu8_generated_campaign as campaign
    if args.operation in ('run', 'reduce'):
        report = campaign.issue(args)
    else:
        report = campaign.replay(args.inputs.resolve(strict=True), args.evidence.resolve(strict=True), args.digest,
                                 args.archive, args.output)
    print(json.dumps(report, sort_keys=True, indent=2))
    if args.operation == 'replay':
        return 0  # Successful readback is not a successful experiment.
    return int(report['status'] not in ('passed', 'reproduced', 'challenge-detected'))

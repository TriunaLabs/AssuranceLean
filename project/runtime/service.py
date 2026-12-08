"""Command-line entry point for the live authority service."""
import argparse
import json
from pathlib import Path
from authority import Runtime
from records import read


def main(runtime_class=Runtime):
    parser = argparse.ArgumentParser()
    parser.add_argument("database", type=Path)
    parser.add_argument("trust", type=Path, help="operator-provisioned role keys")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("init")
    for name in ("publish", "prepare", "execute"):
        sub = commands.add_parser(name)
        sub.add_argument("envelope", type=Path)
        if name == "execute":
            sub.add_argument("artifact", type=Path)
    args = parser.parse_args()
    runtime = runtime_class(args.database, read(args.trust))
    if args.command == "init":
        runtime.initialize()
        return
    env = read(args.envelope)
    if args.command == "publish":
        result = dict(reevaluated=runtime.publish(env))
    elif args.command == "prepare":
        result = runtime.prepare(env)
    else:
        result = runtime.execute(env,args.artifact)
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()


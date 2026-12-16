#!/usr/bin/env python3
"""Pin only path-dependent local crate identities during Soroswap builds."""
import os
import sys


def command(args, profile):
    if "--crate-name" not in args:
        return args
    crate = args[args.index("--crate-name") + 1]
    # These disambiguators reproduce the function orders of the three
    # recorded release builds. Cargo normally derives them from checkout paths.
    pair, factory = {"legacy": (11, 11), "first": (2, 47), "second": (7, 47)}[profile]
    identity = {
        "soroswap_factory_interface": "670048b754c1c095",
        "soroswap_pair": f"soroswap-{pair}",
        "soroswap_factory": f"soroswap-{factory}",
    }.get(crate)
    if identity is not None:
        index, = [i for i, arg in enumerate(args) if arg.startswith("metadata=")]
        if args[index - 1] != "-C":
            raise SystemExit(f"unexpected rustc metadata argument for {crate}")
        args[index] = f"metadata={identity}"
    return args


if __name__ == "__main__":
    argv = command(sys.argv[1:], os.environ["SORO_SWAP_INVENTORY"])
    os.execvp(argv[0], argv)

"""Independent WASM identities for the paired meter, including strict companions."""
from functools import cache
from hashlib import sha256
import json

from upstream import PINS, REPOS


VOTES = "packages/governance/votes"
V1 = "examples/upgradeable/v1"
PAGEBOOK_REVISION = PINS["pagebook"][1]
PROFILES = ("reference", "first", "second")
MARKERS = {"aquarius": "aquarius", "governor": "sdk20", "soroswap": "soroswap"}
# Release builds at the pinned Reflector revision, without a linker marker.
REFLECTOR = {
    "reflector_pulse": "35ba923a5fc9cf1bcd21fb151ce5361896f2198296a7f46c08985580051f3c4e",
    "reflector_beam": "47d890c867dbb8a399d92b2d6ee95e88af71bb0b863187c8c8cf64dab33c9170",
}


def unique(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError(f"duplicate {key}")
        result[key] = value
    return result


def rows(path):
    for line in path.read_text().splitlines():
        if not line.startswith("#"):
            yield line.split("\t")


def marker_hashes(directory, project):
    """Soroswap has a lock digest before its three profile-specific WASM digests."""
    path = directory / f"{MARKERS[project]}-markers.txt"
    pins = {}
    for case, revision, _, *values in rows(path):
        if project == "soroswap":
            _, *values = values
        if case in pins or revision != PINS[project][1] or len(values) != (3 if project == "soroswap" else 1):
            raise ValueError(f"bad {project} pin: {case}")
        pins[case] = values
    return pins


def soro_hashes(directory):
    return unique((case, (int(protocol), digest))
                  for case, protocol, digest in rows(directory / "paired-soro.txt"))


def revision(suite, case):
    if case == "pagebook":
        return PAGEBOOK_REVISION
    project = suite if suite in REPOS else case.partition("_")[0]
    if project not in PINS or project in {"pagebook", "nethermind"}:
        raise ValueError(f"unknown reference: {case}")
    return PINS[project][1]


def native_protocol(case):
    # Interface versions of the hash-pinned production artifacts. The
    # protocol-26 v1 SDK only runs as a companion, with its own Soro pin.
    if case == V1:
        return 26
    if case.startswith(("examples/", "groth16_verifier/", "privacy-pools/")) or case == VOTES:
        return 28
    return 30


def check_artifacts(inventory, root, native_artifacts, fixtures):
    directory = root / "conformance"
    profile = PROFILES.index(inventory.profile)

    # Only open manifests needed for this selection. The standalone PageBook
    # comparison works in a temporary tree with just its own inventory.
    @cache
    def native():
        if native_artifacts is not None:  # Rebuilt and replay-checked by status.py.
            return native_artifacts
        return json.loads((directory / "status.json").read_text(), object_pairs_hook=unique)["artifacts"]

    markers = cache(marker_hashes)
    soro = cache(soro_hashes)
    # CPU-only runs install the same Soro fixture on both hosts. These
    # dependencies have artifact pins but no module in the run inventory.
    for case, destination in fixtures:
        pair = native().get(case, {}).get("sha256")
        if not pair or pair[0] != [destination]:
            raise ValueError(f"wrong native upgrade fixture hash: {case}")
    roles = [(m, role) for m in inventory.modules for role in (m, m.companion) if role is not None]
    for module, role in roles:
        case = role.case
        project = case.partition("_")[0]
        if module.revision != revision(module.suite, module.case):
            raise ValueError(f"wrong reference revision: {case}")
        if module.suite in REPOS and role.protocol != native_protocol(case):
            raise ValueError(f"wrong native protocol: {case}")
        if profile and project != "soroswap":
            raise ValueError(f"unexpected profile: {case}")
        if module.suite in REPOS and case != VOTES:
            pair = native().get(case, {}).get("sha256")
            if case != V1 or role is module:
                if pair != [[role.soro], role.sdk]:
                    raise ValueError(f"wrong native module hashes: {case}")
                continue
            # Replay targets protocol 28; the strict v1 companion targets 26.
            if not pair or len(pair) != 2:
                raise ValueError(f"missing SDK hash: {case}")
            sdk = pair[1]
        elif case == "pagebook":
            wasm = root / "target/reference/matched/pagebook/reference.wasm"
            if role.protocol != 27:
                raise ValueError("wrong PageBook protocol")
            if role.sdk != sha256(wasm.read_bytes()).hexdigest():
                raise ValueError("wrong PageBook reference hash")
            continue
        elif case == VOTES:
            sdk = (directory / "votes.sha256").read_text().strip()
        elif case in REFLECTOR:
            sdk = REFLECTOR[case]
        elif project in MARKERS:
            pins = markers(directory, project)
            if case not in pins:
                raise ValueError(f"missing SDK hash: {case}")
            sdk = pins[case][profile]
        else:
            raise ValueError(f"unknown paired artifact: {case}")
        if sdk != role.sdk or soro(directory).get(case) != (role.protocol, role.soro):
            raise ValueError(f"wrong module hashes or protocol: {case}")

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
    return unique(rows(directory / "paired-soro.txt"))


def revision(suite, case):
    if case == "pagebook":
        return PAGEBOOK_REVISION
    project = suite if suite in REPOS else case.partition("_")[0]
    if project not in PINS or project in {"pagebook", "nethermind"}:
        raise ValueError(f"unknown reference: {case}")
    return PINS[project][1]


def sdk_hashes(directory, project):
    return unique((case, hashes) for case, *hashes in rows(directory / f"{project}-sdk30.txt"))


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
    rebuilt = cache(sdk_hashes)

    @cache
    def originals(suite):
        return unique(rows(directory / f"{suite}-upstream.txt"))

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
        if role.protocol != 30 or role.sdk_protocol != 30:
            raise ValueError(f"protocol mismatch: {case}")
        if profile and project != "soroswap":
            raise ValueError(f"unexpected profile: {case}")
        if module.suite in REPOS and case != VOTES:
            pair = native().get(case, {}).get("sha256")
            if pair != [[role.soro], role.sdk]:
                raise ValueError(f"wrong native module hashes: {case}")
            if case.startswith(("examples/", "groth16_verifier/", "privacy-pools/")):
                if (originals(module.suite).get(case) != role.upstream
                        or rebuilt(directory, module.suite).get(case) != [role.sdk]):
                    raise ValueError(f"wrong rebuilt module hashes: {case}")
            elif role.upstream != role.sdk:
                raise ValueError(f"wrong upstream hash: {case}")
            continue
        elif case == "pagebook":
            wasm = root / "target/reference/matched/pagebook/reference.wasm"
            if (role.sdk != sha256(wasm.read_bytes()).hexdigest()
                    or role.upstream != sha256(wasm.with_name("upstream.wasm").read_bytes()).hexdigest()):
                raise ValueError("wrong PageBook reference hash")
            continue
        elif case == VOTES:
            project = "oz"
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
        hashes = rebuilt(directory, project).get(case, [])
        if (len(hashes) != (3 if project == "soroswap" else 1) or hashes[profile] != role.sdk
                or sdk != role.upstream or soro(directory).get(case) != role.soro):
            raise ValueError(f"wrong module hashes or protocol: {case}")

"""Small synthetic paired observations for reader tests."""
from copy import deepcopy

from paired_observations import DEFAULT_TTLS, LINKER_ERROR, STOCK, TARGET, VOID, deployment_auth, encoded, instance, vec


def costs(deployment=False):
    if deployment:
        # Create an empty 104-byte instance and pay rent through ledger 4095.
        return dict(soro=[472974, 331670, 0, 2, 1, 0, 104, 0, 425880, 1, 0, 0, 11134, 6650, 0, 554],
                    sdk=[712472, 2431402, 0, 2, 1, 0, 104, 0, 425880, 1, 0, 0, 11301, 6650, 0, 554])
    # Read the instance and code. The only fee is 7 per 10,000 instructions.
    return dict(soro=[100_000, 150_000, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 70, 0, 0, 0],
                sdk=[200_000, 160_000, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0])


def observation(*, args=vec(), outcome=VOID, success=True, deployment=False):
    before = dict(storage=[] if deployment else [list(instance(4095))], code=[[None, 4095]])
    after = deepcopy(before)
    auth = []
    if deployment and success:
        after["storage"].append(list(instance(4095)))
        auth = deployment_auth(args)
    return dict(inputs=dict(target=TARGET, ledger=0, timestamp=0, protocol=30, ttl_limits=list(DEFAULT_TTLS),
                            limits=STOCK.copy(), args=encoded(args), mocks=[], auth_mode="recording", auth_entries=[]),
                success=success, expected=encoded(outcome), outcome=encoded(outcome), exceeded=[False] * 4,
                auth=auth, events=[], upgrade=None, before=before, after=after, rollback=not success)


def observations(deployment=False):
    obs = observation(deployment=deployment)
    return dict(soro=obs, sdk=deepcopy(obs), control=None)


def linker(costs):
    failed = observation(outcome=LINKER_ERROR, success=False)
    failed["inputs"]["auth_mode"] = "enforcing"
    return dict(method="_", outcome="WasmVm(UnexpectedSize)", costs=costs, soro=failed, sdk=deepcopy(failed))

"""Small synthetic paired observations for reader tests."""
from copy import deepcopy

from paired_observations import LINKER_ERROR, STOCK, TARGET, VOID, encoded, instance_key, u32, vec


def observation(*, args=vec(), outcome=VOID, success=True):
    state = dict(storage=[[instance_key(TARGET), encoded(u32(19) + bytes(40)), 4095]], code=[[None, 4095]])
    return dict(inputs=dict(target=TARGET, ledger=0, timestamp=0, protocol=30,
                            limits=STOCK.copy(), args=encoded(args), mocks=[], auth_mode="recording", auth_entries=[]),
                success=success, expected=encoded(outcome), outcome=encoded(outcome), exceeded=[False] * 4,
                auth=[], events=[], upgrade=None, before=state, after=deepcopy(state), rollback=not success)


def observations():
    return dict(soro=observation(), sdk=observation(), decision=None)


def linker(costs):
    failed = observation(outcome=LINKER_ERROR, success=False)
    failed["inputs"]["auth_mode"] = "enforcing"
    return dict(method="_", outcome="WasmVm(UnexpectedSize)", costs=costs, soro=failed, sdk=deepcopy(failed))

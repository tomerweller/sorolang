"""Disposable build trees that reruns replace, even after a run is killed."""
from contextlib import contextmanager
import fcntl
from itertools import count
import os
import shutil
import signal
import sys
import tarfile
import time


def build_dirs(path):
    """Keep all of Cargo's output under path.

    CARGO_TARGET_DIR alone leaves intermediate files to a global
    build.build-dir, which can keep a full copy per workspace path.
    """
    return dict(CARGO_TARGET_DIR=str(path), CARGO_BUILD_BUILD_DIR=str(path))


def fresh(member, path):
    """Extract with the current time instead of the archive's.

    Cargo compares modification times. A tree reused at the same path must
    look newer than artifacts compiled from its previous contents.
    """
    return tarfile.data_filter(member, path).replace(mtime=time.time(), deep=False)


def terminate(signum, frame):
    sys.exit(128 + signum)


@contextmanager
def scratch(name, parent):
    """Yield an empty parent/name-N that no concurrent run is using.

    Stable paths let Cargo overwrite its previous output in a shared target
    directory. Random ones add another copy of every workspace crate.
    """
    parent.mkdir(parents=True, exist_ok=True)
    for slot in count():
        lock = open(parent / f".{name}-{slot}.lock", "a+")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            break
        except BlockingIOError:
            lock.close()
    tree = parent / f"{name}-{slot}"
    # Children inherit stdin, so a build that outlives a killed runner keeps
    # the slot locked. The lock file is empty: reads see end of file.
    stdin = os.dup(0)
    os.dup2(lock.fileno(), 0)
    handler = signal.signal(signal.SIGTERM, terminate)
    try:
        if tree.exists():
            shutil.rmtree(tree)
        tree.mkdir()
        yield tree
    finally:
        # An interrupted compiler can still add files for a moment. The next
        # run removes anything that outlasts these attempts.
        for _ in range(50):
            shutil.rmtree(tree, ignore_errors=True)
            if not tree.exists():
                break
            time.sleep(0.1)
        signal.signal(signal.SIGTERM, handler)
        os.dup2(stdin, 0)
        os.close(stdin)
        lock.close()

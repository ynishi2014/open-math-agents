"""Serialize the workspace's Lean checks and reserve memory before each launch."""

import os
from pathlib import Path
import subprocess
import sys
import time


LOCK_PATH = Path(__file__).resolve().parent / ".a066023-work" / "lean.lock"
MIB = 1024 ** 2


class DeadlineReached(Exception):
    """The requested time for starting new work has passed."""


def seconds_left(deadline):
    if deadline is None:
        return float("inf")
    remaining = deadline - time.time()
    if remaining <= 0:
        raise DeadlineReached
    return remaining


def memory_bytes():
    """Return total and currently available RAM, excluding swap."""
    if sys.platform.startswith("linux"):
        values = {}
        for line in Path("/proc/meminfo").read_text().splitlines():
            key, _, value = line.partition(":")
            if key in ("MemAvailable", "MemTotal"):
                values[key] = int(value.split()[0]) * 1024
        return values["MemTotal"], values["MemAvailable"]
    try:
        page_size = os.sysconf("SC_PAGE_SIZE")
        total = os.sysconf("SC_PHYS_PAGES")
        available = os.sysconf("SC_AVPHYS_PAGES")
        if page_size > 0 and total > 0 and available >= 0:
            return total * page_size, available * page_size
    except (ValueError, OSError):
        pass
    raise RuntimeError("Cannot measure available RAM on this system. Run the verifier under Linux or WSL.")


def run_lean(argv, *, deadline=None, **kwargs):
    """Run one Lean compiler, forwarding subprocess.run options and return value."""
    if os.name != "posix":
        raise RuntimeError("The verifier requires POSIX file locking. Use WSL on Windows.")
    import fcntl

    lean, *args = argv
    # Accept the original verifier's explicit single-worker setting.
    if args[:2] == ["-j", "1"]:
        args = args[2:]
    if any(os.fspath(arg).startswith(("-j", "-M", "--threads", "--memory")) for arg in args):
        raise ValueError("Lean thread and memory options are supplied by run_lean")

    LOCK_PATH.parent.mkdir(exist_ok=True)
    with LOCK_PATH.open("a") as lock:
        if deadline is None:
            fcntl.flock(lock, fcntl.LOCK_EX)
        else:
            while True:
                seconds_left(deadline)
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    time.sleep(min(1, seconds_left(deadline)))
        waiting = False
        while True:
            seconds_left(deadline)
            total, available = memory_bytes()
            required = min(24 * 1024 * MIB, total // 2)
            if available >= required:
                break
            if not waiting:
                print(f"Waiting for memory before starting Lean "
                      f"({available // MIB} MiB available, {required // MIB} MiB required).",
                      file=sys.stderr, flush=True)
                waiting = True
            time.sleep(min(10, seconds_left(deadline)))
        limit_mib = max(1, required // (2 * MIB))
        print(f"{time.strftime('%Y-%m-%d %H:%M:%S %Z')} Starting Lean with "
              f"{available // MIB} MiB available (limit {limit_mib} MiB).",
              file=sys.stderr, flush=True)
        # A surviving compiler retains the lock even if its Python driver exits.
        pass_fds = (*kwargs.pop("pass_fds", ()), lock.fileno())
        seconds_left(deadline)
        return subprocess.run([lean, "-j", "1", "-M", str(limit_mib), *args],
                              pass_fds=pass_fds, **kwargs)

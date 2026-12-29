"""Reserve one of the eight legacy-compatible Atlas slot directories."""
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

MAX_SLOTS = 8  # Scan legacy slots 7 and 8 while their owners drain.
ADMISSION_CAP = 5
QUEUE_FILE = "wait-queue.json"


def shared_pools(requested):
    """Route both historical shared paths to one pool, preserving isolated pools."""
    current = Path("/tmp/atlas-slots").resolve()
    legacy = (Path.home() / ".cache/atlas-coelestis/lean-slots").resolve()
    requested = requested.resolve()
    if requested in (current, legacy):
        return current, (legacy,) if legacy != current else ()
    return requested, ()


def memory_level():
    """Return normal, warning, critical or unknown. A failed probe never enables bursting."""
    try:
        if sys.platform == "darwin":
            level = subprocess.check_output(
                ["/usr/sbin/sysctl", "-n", "kern.memorystatus_vm_pressure_level"],
                stderr=subprocess.DEVNULL, text=True, timeout=2,
            ).strip()
            return {"1": "normal", "2": "warning", "4": "critical"}.get(level, "unknown")
        if sys.platform.startswith("linux"):
            mem = {line.split(":")[0]: int(line.split()[1]) for line in
                   Path("/proc/meminfo").read_text().splitlines()
                   if line.startswith(("MemAvailable:", "MemTotal:"))}
            free = mem["MemAvailable"] / mem["MemTotal"]
            return "critical" if free < .05 else "warning" if free < .15 else "normal"
    except (OSError, subprocess.SubprocessError, KeyError, ValueError, ZeroDivisionError):
        pass
    return "unknown"


def current_limit(*, shared=False):
    # High CPU load is expected during compilation. Only memory gates new work.
    limit = 3 if memory_level() == "critical" else ADMISSION_CAP
    # Background jobs leave one shared place for priority work.
    if not shared and os.environ.get("ATLAS_SLOT_PRIORITY") == "background":
        return limit - 1
    return limit


def owner(slot, reclaim=True):
    """Only ESRCH proves a process has exited. Sandboxed probes may be denied."""
    try:
        pid = int((slot / "pid").read_text())
        if pid <= 0:
            return None
        os.kill(pid, 0)
    except ProcessLookupError:
        # Under the admission lock, never remove another runner's replacement.
        try:
            if reclaim and (slot / "pid").read_text().strip() == str(pid):
                (slot / "pid").unlink()
                slot.rmdir()
        except FileNotFoundError:
            pass
        return False
    except (ValueError, OverflowError, OSError):
        return None
    return pid


def occupied_slots(root, reclaim=True):
    slots = [root / f"slot{i}" for i in range(1, MAX_SLOTS + 1)]
    occupied = []
    for slot in slots:
        if slot.is_symlink() or (slot.exists() and not slot.is_dir()):
            raise OSError(f"Invalid Atlas slot: {slot}")
        if slot.is_dir() and owner(slot, reclaim) is not False:
            occupied.append(slot)
    return occupied


def background_owner(root, marker="background-lease.pid"):
    try:
        pid = int((root / marker).read_text())
        if pid <= 0:
            return None
        os.kill(pid, 0)
    except (ValueError, OverflowError, FileNotFoundError, ProcessLookupError):
        return None
    except PermissionError:
        return pid
    return pid


def read_queue(root):
    try:
        return json.loads((root / QUEUE_FILE).read_text())
    except FileNotFoundError:
        return {}


def write_queue(root, queue):
    path = root / QUEUE_FILE
    if not queue:
        path.unlink(missing_ok=True)
        return
    with tempfile.NamedTemporaryFile(dir=root, mode="w", delete=False) as output:
        temporary = Path(output.name)
        try:
            json.dump(queue, output)
            output.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def pid_alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        pass
    return True


def eligible_slots(limit, shared, request, holder, reserved):
    background, lease = request
    if not shared:
        return range(1, limit + 1)
    if background:
        return (ADMISSION_CAP,) if holder is None or str(holder) == lease else ()
    if reserved:
        limit = min(limit, ADMISSION_CAP - 1)
    return range(1, limit + 1)


def reserve(root, pid, limit, draining=(), *, shared=False, background=False, lease=None,
            wait=True):
    limit = min(limit, ADMISSION_CAP)
    # Lock only the admission decision, never the build. mkdir also arbitrates
    # with already-running six-slot scripts that do not participate in flock.
    fd = os.open(root, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        slots = occupied_slots(root)
        # Keep counting legacy reservations until their owners exit naturally.
        legacy_count = sum(len(occupied_slots(path, reclaim=False)) for path in draining)
        previous = read_queue(root)
        active = {str(owner(slot, reclaim=False)) for slot in slots}
        queue = {key: request for key, request in previous.items()
                 if key not in active and pid_alive(int(key))}
        key = str(pid)
        request = [background, lease]
        if wait and limit > 0:
            queue[key] = request
        contenders = queue if wait else {**queue, key: request}
        try:
            if len(slots) + legacy_count >= limit:
                return None
            holder = background_owner(root) if shared else None
            reserved = holder is not None or (
                shared and background_owner(root, "background-next.pid") is not None
            )
            # A request restricted to the background lane must not block free
            # foreground slots (and vice versa). Among eligible jobs, oldest wins.
            for contender, spec in contenders.items():
                for i in eligible_slots(limit, shared, spec, holder, reserved):
                    slot = root / f"slot{i}"
                    if slot.exists():
                        continue
                    if contender != key:
                        return None
                    try:
                        slot.mkdir()
                    except FileExistsError:
                        continue
                    try:
                        (slot / "pid").write_text(f"{pid}\n")
                    except OSError:
                        slot.rmdir()
                        raise
                    queue.pop(key, None)
                    return slot
            return None
        finally:
            if queue != previous:
                write_queue(root, queue)
    finally:
        os.close(fd)


if __name__ == "__main__":
    try:
        root, draining = shared_pools(Path(sys.argv[1]))
        root.mkdir(parents=True, exist_ok=True)
        shared = root == Path("/tmp/atlas-slots").resolve()
        slot = reserve(
            root, int(sys.argv[2]), current_limit(shared=shared), draining, shared=shared,
            background=os.environ.get("ATLAS_SLOT_PRIORITY") == "background",
            lease=os.environ.get("ATLAS_BACKGROUND_LEASE"),
            wait=os.environ.get("ATLAS_NO_WAIT") != "1",
        )
    except OSError as error:
        sys.exit(f"Cannot reserve Atlas slot: {error}")
    if slot is not None:
        print(slot)

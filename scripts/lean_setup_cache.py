"""Inspect or reversibly compress Lake's generated module setup files while idle."""
import argparse
from contextlib import contextmanager
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
IR = ROOT / ".lake/build/ir"
SLOTS = Path(os.environ.get("ATLAS_SLOT_DIR", Path.home() / ".cache/atlas-coelestis/lean-slots"))


@contextmanager
def idle_slots():
    """Reserve all cooperating Atlas slots, then check for standalone builds."""
    SLOTS.mkdir(parents=True, exist_ok=True)
    held = []
    try:
        for number in range(1, 9):
            slot = SLOTS / f"slot{number}"
            try:
                slot.mkdir()
            except FileExistsError:
                raise SystemExit(f"Busy Atlas slot: {slot}") from None
            held.append(slot)
            (slot / "pid").write_text(str(os.getpid()))
        processes = subprocess.check_output(["ps", "-axo", "comm="], text=True)
        if any(Path(line.strip()).name in {"lake", "lean", "leanchecker", "leanexport"}
               for line in processes.splitlines()):
            raise SystemExit("Stop active Lean and Lake processes first.")
        yield
    finally:
        for slot in held:
            (slot / "pid").unlink(missing_ok=True)
            slot.rmdir()


def candidates(restore):
    if IR.resolve() != IR:
        raise SystemExit(f"Refusing a symlinked build directory: {IR}")
    for path in IR.rglob("*.setup.json.gz" if restore else "*.setup.json"):
        if path.is_symlink() or not path.is_file():
            continue
        target = path.with_suffix("") if restore else path.with_suffix(".json.gz")
        if not os.path.lexists(target) or (not restore and target.is_file() and not target.is_symlink()):
            yield path, target


def convert(source, target, restore):
    """Publish a complete sibling without replacing a regenerated setup file."""
    before = source.stat()
    previous = target.lstat() if os.path.lexists(target) else None
    if previous and (restore or target.is_symlink() or not target.is_file()):
        raise FileExistsError(target)
    with tempfile.TemporaryDirectory(dir=source.parent) as directory:
        tmp = Path(directory) / "setup"
        if restore:
            with gzip.open(source, "rb") as stream, tmp.open("wb") as output:
                shutil.copyfileobj(stream, output)
        else:
            with source.open("rb") as stream, gzip.open(tmp, "wb", compresslevel=1) as packed:
                shutil.copyfileobj(stream, packed)
            if previous:
                with source.open("rb") as raw, gzip.open(tmp, "rb") as check:
                    if hashlib.file_digest(raw, "sha256").digest() != hashlib.file_digest(check, "sha256").digest():
                        raise SystemExit(f"Compressed data differs: {source}")
        after = source.lstat()
        if not os.path.samestat(before, after) or before.st_mtime_ns != after.st_mtime_ns:
            raise SystemExit(f"File changed during conversion: {source}")
        if previous:
            current = target.lstat()
            if not os.path.samestat(previous, current) or previous.st_mtime_ns != current.st_mtime_ns:
                raise SystemExit(f"Archive changed during conversion: {target}")
            tmp.replace(target)
        else:
            os.link(tmp, target)
        source.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compress", action="store_true", help="replace eligible files with gzip copies")
    mode.add_argument("--restore", action="store_true", help="restore missing setups from gzip copies")
    args = parser.parse_args()
    if not args.compress and not args.restore:
        for restore in (False, True):
            sizes = [src.stat().st_size for src, _ in candidates(restore)]
            action = "restore" if restore else "compress"
            print(f"Eligible to {action}: {len(sizes)} files, {sum(sizes) / 2**30:.2f} GiB on input")
        return
    with idle_slots():
        count = saved = 0
        for source, target in candidates(args.restore):
            size = source.stat().st_size + (target.stat().st_size if target.exists() else 0)
            convert(source, target, args.restore)
            saved += size - target.stat().st_size
            count += 1
        print(f"Converted {count} files, net space saved {saved / 2**30:.2f} GiB")


if __name__ == "__main__":
    main()

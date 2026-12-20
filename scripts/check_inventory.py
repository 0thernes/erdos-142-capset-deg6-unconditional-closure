#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Require one digest per tracked regular file except the inventory itself."""
import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "CHECKSUMS.sha256"


def inventory():
    data = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=ROOT)
    rows = {}
    seen = set()
    for entry in data.split(b"\0")[:-1]:
        meta, raw = entry.split(b"\t", 1)
        mode, oid, stage = meta.decode("ascii").split()
        name = raw.decode("utf8")
        if (stage != "0" or mode not in {"100644", "100755"} or name in seen
                or any(c in name for c in "\n\r\\")):
            raise ValueError(f"Unexpected Git entry: {name!r}")
        seen.add(name)
        f = ROOT / name
        if f.is_symlink() or not f.is_file() or f.resolve() != f:
            raise ValueError(f"Expected a regular tracked file: {name}")
        if name == MANIFEST.name:
            continue
        b = f.read_bytes()
        if hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest() != oid:
            raise ValueError(f"{name} differs from staged bytes")
        rows[name] = hashlib.sha256(b).hexdigest()
    if MANIFEST.name not in seen or not rows:
        raise ValueError("Expected a tracked inventory and nonempty project")
    return "".join(f"{rows[p]}  {p}\n" for p in sorted(rows, key=str.casefold)).encode("utf8")


def check(raw, expected):
    if raw != expected:
        raise ValueError("Tracked names, order or hashes differ from CHECKSUMS.sha256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh after staging reviewed inputs")
    args = parser.parse_args()
    expected = inventory()
    if args.write:
        MANIFEST.write_bytes(expected)
    check(MANIFEST.read_bytes(), expected)
    first = expected.splitlines(keepends=True)[0]
    for corrupted in (expected[len(first):], first + expected, b"z" + expected[1:]):
        try:
            check(corrupted, expected)
        except ValueError:
            continue
        raise RuntimeError("Invalid manifest accepted")
    print(f"PASS {len(expected.splitlines())} tracked file digests and three rejection tests")


if __name__ == "__main__":
    main()

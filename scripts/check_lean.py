#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check all project Lean sources, then compare a fresh dependency report to the reviewed one."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PIN = "leanprover/lean4:v4.35.0"
# Sorted basename, NUL, raw SHA-256 digest for each reviewed .lean file.
SOURCE_DIGEST = "ab2af6765cd4cd758041ae1eff8ae636e92ecafa71f054b47da7c12014513ac7"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
GROUPS = {"Lasserre3CapSetClosure": 11, "PalomarSolution": 6,
          "NonVacuity": 7, "AdversarialTests": 6, "EGPrecision": 4}


def require(value, why):
    if not value:
        raise ValueError(why)


def check_code(name, text):
    """Lexical guard for these pinned sources. They use nested comments and no string literals."""
    chunks = []
    pos = depth = 0
    while pos < len(text):
        marker = text[pos:pos + 2]
        if marker == "/-":
            depth += 1
            chunks.append(" ")
            pos += 2
        elif depth:
            if marker == "-/":
                depth -= 1
                pos += 2
            else:
                pos += 1
        elif marker == "--":
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            require(text[pos] != '"', f"{name}: review string syntax before extending this guard")
            chunks.append(text[pos])
            pos += 1
    require(depth == 0, f"{name}: unterminated block comment")
    code = "".join(chunks)
    forbidden = re.search(r"\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b", code)
    if forbidden:
        raise ValueError(f"{name}: forbidden token {forbidden[0]}")
    return code


def check_sources():
    require((LEAN / "lean-toolchain").read_text("utf8").strip() == PIN, "toolchain drift")
    lake = tomllib.loads((LEAN / "lakefile.toml").read_text("utf8"))
    names = [lib["name"] for lib in lake["lean_lib"]]
    require(len(set(names)) == len(names) == 13, "expected 13 Lake modules")
    expected = {LEAN / (name + ".lean") for name in names}
    found = set()
    for base, dirs, files in os.walk(ROOT):
        path = Path(base)
        dirs[:] = [d for d in dirs if path / d not in (ROOT / ".git", LEAN / ".lake")]
        for d in dirs:
            require(not (path / d).is_symlink() and not (path / d).is_junction(), d)
        found.update(path / f for f in files if f.endswith(".lean"))
    require(found == expected, f"Lean source set changed: {found ^ expected}")
    digest = hashlib.sha256()
    code = {}
    for file in sorted(found, key=lambda p: p.name):
        require(not file.is_symlink(), file.name)
        raw = file.read_bytes()
        code[file.stem] = check_code(file.name, raw.decode("utf8"))
        digest.update(file.name.encode() + b"\0" + hashlib.sha256(raw).digest())
    require(digest.hexdigest() == SOURCE_DIGEST, "review the changed Lean source before updating its pin")
    targets = re.findall(r"^#print axioms ([\w.]+)$", code["VerifyAxioms"], re.M)
    require(len(set(targets)) == len(targets) == sum(GROUPS.values()), "missing or duplicated target")
    for group, count in GROUPS.items():
        audited = [t for t in targets if t.startswith(group + ".")]
        require(len(audited) == count, f"{group}: expected {count} targets")
        if group != "Lasserre3CapSetClosure":
            defined = [group + "." + t for t in re.findall(r"^theorem (\w+)", code[group], re.M)]
            require(defined == audited, f"{group}: theorem coverage")
    spec = json.loads((LEAN / "comparator.json").read_bytes())
    require(spec["allowed_axioms"] == ALLOWED and spec["lean_toolchain"] == PIN
            and spec["forbid_sorry"] is True and spec["forbid_native_decide"] is True,
            "comparator policy drift")
    require([r["solution_thm"] for r in spec["targets"]] ==
            [t for t in targets if t.startswith("PalomarSolution.")], "comparator target drift")
    ledger = (ROOT / "CLAIMS.md").read_text("utf8").splitlines()
    claims = [line.split("|") for line in ledger if re.match(r"^\| C\d+", line)]
    require(len(claims) == 6, "expected the six claim rows")
    expected = [
        ["link1_muCap3_shearFourier_feasible_all_n_ge_4"],
        ["degree6_capset_single_predicate_sandwich_all_n_ge_4"],
        ["capset_indicator_feasible_L3PlusF3"],
        ["lasserre3_capset_unconditional_exp_gap_all_n"],
        ["lasserre3_capset_unconditional_separation_exact", "AdversarialTests.adv_eg_n18_boundary_sharp"],
        ["pellegrino_alpha3_f3_3_eq_nine", "capSetF33Witness_valid"],
    ]
    for i, (row, required) in enumerate(zip(claims, expected, strict=True), 1):
        require(len(row) == 5 and row[1].startswith(f" C{i} · "), f"claim C{i} table layout")
        names = re.findall(r"`([\w.]+)`", row[3])
        require(names == required, f"claim C{i}: unexpected mapping")
        for name in names:
            full = name if "." in name else "Lasserre3CapSetClosure." + name
            require(full in targets, f"claim C{i}: unreported declaration {full}")
    print("PASS 13 sources and 34 named declarations, including the six comparator targets")
    return targets


def check_report(lines, targets):
    require(len(lines) == len(targets), f"expected {len(targets)} reports, got {len(lines)}")
    for name, line in zip(targets, lines, strict=True):
        prefix = f"'{name}' "
        require(line.startswith(prefix), f"unexpected report for {name}: {line!r}")
        tail = line[len(prefix):]
        if tail == "does not depend on any axioms":
            continue
        match = re.fullmatch(r"depends on axioms: \[([\w., ]+)\]", tail)
        require(match, f"{name}: malformed axiom report")
        deps = match[1].split(", ")
        require(len(set(deps)) == len(deps) and set(deps) <= set(ALLOWED),
                f"{name}: unexpected or repeated dependency {deps}")


def controls(targets, lines):
    def reject(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise RuntimeError(f"{fn.__name__} accepted invalid input")

    check_code("control", "/- sorry /- admit -/ -/\n-- native_decide\ntheorem ok : True := by trivial")
    for token in ("sorry", "admit", "native_decide", "axiom", "sorryAx"):
        reject(check_code, "control", "/- ok -/\n" + token)
    reject(check_report, [], targets)
    reject(check_report, lines[:-1], targets)
    reject(check_report, [lines[1], *lines[1:]], targets)
    reject(check_report, [*lines, "warning: unexpected diagnostic"], targets)
    for dep in ("sorryAx", "Lean.ofReduceBool", "Custom.assumption", "propext, propext"):
        reject(check_report, [f"'{targets[0]}' depends on axioms: [{dep}]", *lines[1:]], targets)
    print("PASS 13 invalid sources and reports rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records", action="store_true", help="inspect saved evidence only")
    args = parser.parse_args()
    targets = check_sources()
    expected = (LEAN / "axioms.txt").read_text("utf8").splitlines()
    check_report(expected, targets)
    controls(targets, expected)
    if args.records:
        print("PASS saved dependency records only")
        return

    env = dict(os.environ, ELAN_TOOLCHAIN=PIN)
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, env=env, encoding="utf8")
    require(version.startswith("Lean (version 4.35.0,"), version)
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "VerifyAxioms.lean"],
        cwd=LEAN, env=env, encoding="utf8", stderr=subprocess.STDOUT, timeout=600,
    )
    # Lean wraps long lists at commas. Normalize just these continuations.
    output = re.sub(r",\n +", ", ", raw).splitlines()
    check_report(output, targets)
    require(output == expected, "dependency list differs from the reviewed report")
    print("PASS fresh Lean 4.35.0 execution matched all 34 saved dependency reports")


if __name__ == "__main__":
    main()

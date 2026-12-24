#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay E35 against the pinned Lean installation. See REPLICATION.md.

The default runs the extended tool suite. --core requires only Python and
the project's Lean installation. Neither mode changes the archived receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = """Lasserre3CapSetClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4
Lasserre3CapSetClosure.degree6_capset_single_predicate_sandwich_all_n_ge_4
Lasserre3CapSetClosure.capset_indicator_feasible_L3PlusF3
Lasserre3CapSetClosure.capset_nat_ellenberg_gijswijt_exact
Lasserre3CapSetClosure.capset_nat_ellenberg_gijswijt_exp
Lasserre3CapSetClosure.capBoundM_eq_trinomLe
Lasserre3CapSetClosure.lasserre3_capset_unconditional_exp_gap_all_n
Lasserre3CapSetClosure.lasserre3_capset_unconditional_separation_exact
Lasserre3CapSetClosure.capset_f3_3_le_nine
Lasserre3CapSetClosure.pellegrino_alpha3_f3_3_eq_nine
Lasserre3CapSetClosure.capSetF33Witness_valid
PalomarSolution.solve_Target_E35_B1_ShearFourier_AllN
PalomarSolution.solve_Target_E35_SinglePredicate_Sandwich
PalomarSolution.solve_Target_E35_B2_Relaxation_Soundness
PalomarSolution.solve_Target_E35_B3_Unconditional_Exp_Gap
PalomarSolution.solve_Target_E35_B3_Unconditional_Crossover_16_17_19
PalomarSolution.solve_Target_E35_B4_Pellegrino_F33_Eq_9
NonVacuity.nonvac_shearFourier_n4
NonVacuity.nonvac_shearFourier_n5
NonVacuity.nonvac_shearFourier_n10
NonVacuity.nonvac_shearFourier_n100
NonVacuity.nonvac_capSetF32
NonVacuity.nonvac_capSetF33_relaxation
NonVacuity.nonvac_trinom_values
AdversarialTests.adv_line_rejected
AdversarialTests.adv_dup_rejected
AdversarialTests.adv_oob_rejected
AdversarialTests.adv_no_10cap_in_f3_3
AdversarialTests.adv_eg_n18_boundary_sharp
AdversarialTests.adv_density_one_third_impossible
EGPrecision.eg_rational_upper
EGPrecision.eg_decimal_cert
EGPrecision.eg_decimal_reject_previous
EGPrecision.capset_upper_2755104613024""".splitlines()
TARGETS = [name for name in EXPECTED if name.startswith("PalomarSolution.solve_")]
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_reports(text):
    """Reject unknown axioms, missing targets, duplicates and unrelated diagnostics."""
    reports = {}
    # Lean wraps long dependency lists after the commas.
    for line in re.sub(r",\r?\n[ \t]+", ", ", text).splitlines():
        if not line.strip():
            continue
        m = REPORT.fullmatch(line.strip())
        require(m, f"Unrecognized Lean output: {line[:200]}")
        name, deps = m.groups()
        require(name not in reports, f"Duplicate axiom report for {name}")
        items = [] if deps is None else deps.split(", ")
        require(len(set(items)) == len(items), f"Repeated dependency for {name}")
        require(set(items) <= ALLOWED, f"Unexpected axiom for {name}: {items}")
        reports[name] = items
    require(list(reports) == EXPECTED, "The ordered list of 34 axiom reports has changed")
    observed = []
    for name, items in reports.items():
        detail = ("depends on axioms: [" + ", ".join(items) + "]"
                  if items else "does not depend on any axioms")
        observed.append(f"'{name}' {detail}")
    require(observed == reviewed_lines(), "Dependencies differ from the reviewed transcript")
    return reports


def reviewed_lines():
    path = ROOT / "axioms.txt"
    require(sha(path) == "88cf751c76f07c7204c2c74616366d6bca9ca3c82b883c1b96769605f4f597ed",
            "Reviewed transcript digest mismatch")
    return path.read_text(encoding="utf-8").splitlines()


def test_parser():
    valid = reviewed_lines()
    parse_reports("\n".join(valid).replace(", ", ",\n "))
    idx = next(i for i, line in enumerate(valid) if "propext, " in line)
    def change(detail):
        rows = valid.copy()
        rows[idx] = f"'{EXPECTED[idx]}' {detail}"
        return rows
    for rows in ([], valid[:-1], valid + valid[:1], valid[::-1],
                 change("depends on axioms: [sorryAx]"),
                 change("depends on axioms: [Foreign.assumption]"),
                 change("depends on axioms: [propext, propext]"),
                 change("depends on axioms: [Quot.sound]"),
                 change("does not depend on any axioms"),
                 [valid[0].replace(EXPECTED[0], "Wrong.target")] + valid[1:]):
        try:
            parse_reports("\n".join(rows))
        except ValueError:
            continue
        raise ValueError("Accepted an invalid axiom report")


def command(*args, env=None, output=None, negative=False):
    result = subprocess.run(args, env=env, cwd=ROOT, stdout=output or subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=3600)
    out = (result.stdout or b"").decode("utf-8", errors="replace")
    err = result.stderr.decode("utf-8", errors="replace")
    if negative:
        require(result.returncode == 1 and "error: declaration uses `sorry`" in (out + err),
                "Expected the precise Lean placeholder diagnostic, got " + (out + err)[-500:])
    elif result.returncode:
        raise RuntimeError(f"{Path(args[0]).name} failed ({result.returncode})\n{(out + err)[-1500:]}")
    return out, err


def identity_checks(tmp, env):
    # Test each public solution against the named challenge type in a fresh file.
    lines = ["import PalomarSolution"]
    for name in TARGETS:
        target = name.split(".solve_")[1]
        lines.append(f"example : PalomarChallenge.{target} := {name}")
    good = tmp / "Contracts.lean"
    good.write_text("\n".join(lines) + "\n", encoding="utf-8")
    command("lean", "-DwarningAsError=true", str(good), env=env)
    bad = tmp / "Reject.lean"
    bad.write_text("theorem e35_negative_control : False := by sorry\n", encoding="utf-8")
    command("lean", "-DwarningAsError=true", str(bad), env=env, negative=True)


def extended(tmp, env, record):
    tools = ["leanchecker-paranoid", "leanexport", "con-leche", "con-ron", "nanoda_bin"]
    for program in tools:
        require(shutil.which(program, path=env["PATH"]), f"Missing extended tool: {program}")
    command("leanchecker-paranoid", "--fresh", "PalomarSolution", env=env)
    record["leanchecker-paranoid"] = "passed"
    print("Paranoid replay passed", flush=True)
    if shutil.which("lean4lean", path=env["PATH"]):
        try:
            command("lean4lean", "--fresh", "PalomarSolution", env=env)
        except RuntimeError as exc:
            if "incompatible header" not in str(exc).lower():
                raise
            record["lean4lean"] = "skipped (incompatible module header)"
        else:
            record["lean4lean"] = "passed"
    else:
        record["lean4lean"] = "skipped (tool unavailable)"
    print("lean4lean", record["lean4lean"], flush=True)
    export = tmp / "PalomarSolution.export"
    with export.open("wb") as dest:
        command("leanexport", "PalomarSolution", "--", *TARGETS, env=env, output=dest)
    require(export.stat().st_size > 0, "Empty export")
    record["export"] = {"targets": TARGETS, "sha256": sha(export), "bytes": export.stat().st_size}
    for program in ("con-leche", "con-ron"):
        command(program, str(export), env=env)
        record[program] = "passed"
        print(program, "passed", flush=True)
    config = tmp / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(export), "use_stdin": False,
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True, "pp_decl_names": [],
        "pp_options": {"all": False}, "pp_to_stdout": False, "print_success_message": True,
    }), encoding="utf-8")
    out, err = command("nanoda_bin", str(config), env=env)
    require(re.search(r"Checked [1-9][0-9]* declarations with no typechecker errors", out + err),
            "No positive nanoda type-check result")
    record["nanoda"] = (out + err).strip()
    print(record["nanoda"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="skip the external export tools and paranoid replay")
    args = parser.parse_args()
    require(len(EXPECTED) == len(set(EXPECTED)) == 34 and len(TARGETS) == 6, "Audit roster mismatch")
    test_parser()
    version = command("lean", "--version")[0].strip()
    require(version.startswith("Lean (version 4.35.0,"), "Expected Lean 4.35.0")
    prefix = Path(command("lean", "--print-prefix")[0].strip())
    env = os.environ.copy()
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in
                                      (ROOT / ".lake/build/lib/lean", prefix / "lib/lean"))
    print(version, flush=True)
    command("lake", "build", "--wfail", env=env)
    out, err = command("lean", "-DwarningAsError=true", "VerifyAxioms.lean", env=env)
    require(not err.strip(), f"Unexpected compiler diagnostics: {err[:300]}")
    record = {"lean": version, "reports": parse_reports(out),
              "sources": {p.name: sha(p) for p in sorted(ROOT.glob("*.lean"))}}
    print("34 reports matched the reviewed dependencies. Ten damaged transcripts rejected.", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake" / "build") as directory:
        tmp = Path(directory)
        identity_checks(tmp, env)
        print("All six solution types matched. Lean rejected the placeholder as expected.", flush=True)
        command("leanchecker", "--fresh", "PalomarSolution", env=env)
        record["leanchecker"] = "passed"
        command("leanchecker", "--fresh", "EGPrecision", env=env)
        record["eg_precision_leanchecker"] = "passed"
        print("Fresh PalomarSolution replay passed", flush=True)
        if not args.core:
            extended(tmp, env, record)
    suffix = "core" if args.core else "extended"
    path = ROOT / ".lake" / "build" / f"e35-{suffix}.json"
    path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(f"Completed {suffix} audit. Wrote lean/.lake/build/{path.name}.")


if __name__ == "__main__":
    main()

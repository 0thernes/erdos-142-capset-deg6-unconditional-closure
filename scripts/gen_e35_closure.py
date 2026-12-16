#!/usr/bin/env python3
"""
Deterministic generator for lean/Lasserre3CapSetClosureData.lean.
Reads the exact 7 shifted Cholesky + Diagonal-Dominance integer certificates
for S3_int (9 + r) muCap3OrbitSF (degrees r^0..r^3) and
M6_int (9 + r) muCap3OrbitSF (degrees r^0..r^2), verifies every certificate
arithmetically in exact Python ints, and emits lean/Lasserre3CapSetClosureData.lean.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_JSON = ROOT / "data" / "e35_alln_certs.json"
OUT_LEAN = ROOT / "lean" / "Lasserre3CapSetClosureData.lean"


def emit_vec_fn(name: str, arr: list[int]) -> str:
    arms = " ".join(f"| {i} => {v}" for i, v in enumerate(arr))
    return f"def {name} : Nat → Int {arms} | _ => 1"


def emit_mat_fn(name: str, mat: list[list[int]]) -> str:
    lines = [f"def {name} (i j : Nat) : Int :=", "  match i with"]
    for i, row in enumerate(mat):
        arms = " ".join(f"| {j} => {v}" for j, v in enumerate(row) if v != 0)
        if arms:
            lines.append(f"  | {i} => match j with {arms} | _ => 0")
        else:
            lines.append(f"  | {i} => 0")
    lines.append("  | _ => 0")
    return "\n".join(lines)


def verify_cert_exact(tag: str, cert: dict) -> None:
    d = len(cert["sc"])
    g = cert["g"]
    s = cert["s_mult"]
    sc = cert["sc"]
    Ms = cert["Ms"]
    U = cert["U"]
    Del = cert["Del"]
    assert g > 0 and s > 0 and all(x > 0 for x in sc), f"{tag}: non-positive scale"
    for i in range(d):
        for j in range(d):
            utu = sum(U[k][i] * U[k][j] for k in range(d))
            assert Del[i][j] == s * s * Ms[i][j] - utu, f"{tag}: Del mismatch at ({i},{j})"
            assert Del[i][j] == Del[j][i], f"{tag}: Del not symmetric at ({i},{j})"
        off = sum(abs(Del[i][j]) for j in range(d) if j != i)
        assert off <= Del[i][i], f"{tag}: DD failed at row {i}: {off} > {Del[i][i]}"


def main() -> None:
    data = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    for tag in ["S3_r0", "S3_r1", "S3_r2", "S3_r3", "M6_r0", "M6_r1", "M6_r2"]:
        verify_cert_exact(tag, data[tag])

    out = []
    out.append("/-")
    out.append("SPDX-License-Identifier: Apache-2.0")
    out.append("Copyright (c) 2026 Alexander Stephen Donahue")
    out.append("Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)")
    out.append("ORCID: 0009-0006-8168-9648")
    out.append("")
    out.append("Lasserre3CapSetClosureData.lean — Exact Taylor-Shifted (r = q - 9) Integer Cholesky +")
    out.append("Diagonal-Dominance PSD Certificates for S3_int (9+r) muCap3OrbitSF (r^0..r^3) and")
    out.append("M6_int (9+r) muCap3OrbitSF (r^0..r^2).")
    out.append("Generated deterministically by scripts/gen_e35_closure.py.")
    out.append("-/")
    out.append("")
    out.append("import Lasserre3CapSetCert")
    out.append("import Lasserre3CapSetUpper")
    out.append("")
    out.append("set_option autoImplicit false")
    out.append("set_option relaxedAutoImplicit false")
    out.append("set_option maxRecDepth 400000")
    out.append("set_option maxHeartbeats 8000000")
    out.append("")
    out.append("namespace Lasserre3CapSetClosure")
    out.append("")
    out.append("open Lasserre3CapSetCert (verifyCholeskyDD checkAll1 checkAll2)")
    out.append("open Lasserre3CapSetUpper (Poly5 sumRangePoly S3_poly M6_poly muCap3OrbitSF)")
    out.append("")
    out.append("/-- Exact univariate polynomial entries of `S3_int q muCap3OrbitSF` and `M6_int q muCap3OrbitSF`. -/")
    out.append("def S3_mu_poly (i j : Nat) : Poly5 :=")
    out.append("  sumRangePoly 17 (fun t => Poly5.scale (muCap3OrbitSF t) (S3_poly t i j))")
    out.append("")
    out.append("def M6_mu_poly (i j : Nat) : Poly5 :=")
    out.append("  sumRangePoly 17 (fun t => Poly5.scale (muCap3OrbitSF t) (M6_poly t i j))")
    out.append("")
    out.append("/-- Exact Taylor shift coefficients around `q = 9` (`r = q - 9`) for degree `<= 3` polynomials. -/")
    out.append("def shift9_0 (p : Poly5) : Int := p.c0 + 9 * p.c1 + 81 * p.c2 + 729 * p.c3")
    out.append("def shift9_1 (p : Poly5) : Int := p.c1 + 18 * p.c2 + 243 * p.c3")
    out.append("def shift9_2 (p : Poly5) : Int := p.c2 + 27 * p.c3")
    out.append("def shift9_3 (p : Poly5) : Int := p.c3")
    out.append("")
    out.append("def S3_r0 (i j : Nat) : Int := shift9_0 (S3_mu_poly i j)")
    out.append("def S3_r1 (i j : Nat) : Int := shift9_1 (S3_mu_poly i j)")
    out.append("def S3_r2 (i j : Nat) : Int := shift9_2 (S3_mu_poly i j)")
    out.append("def S3_r3 (i j : Nat) : Int := shift9_3 (S3_mu_poly i j)")
    out.append("")
    out.append("def M6_r0 (i j : Nat) : Int := shift9_0 (M6_mu_poly i j)")
    out.append("def M6_r1 (i j : Nat) : Int := shift9_1 (M6_mu_poly i j)")
    out.append("def M6_r2 (i j : Nat) : Int := shift9_2 (M6_mu_poly i j)")
    out.append("")
    out.append("theorem S3_mu_poly_deg_le_3 :")
    out.append("    checkAll2 3 (fun i j => decide ((S3_mu_poly i j).c4 = 0 ∧ (S3_mu_poly i j).c5 = 0)) = true := by")
    out.append("  decide")
    out.append("")
    out.append("theorem M6_mu_poly_deg_le_2 :")
    out.append("    checkAll2 12 (fun i j => decide ((M6_mu_poly i j).c3 = 0 ∧ (M6_mu_poly i j).c4 = 0 ∧ (M6_mu_poly i j).c5 = 0)) = true := by")
    out.append("  decide")
    out.append("")

    for tag, d in [("S3_r0", 3), ("S3_r1", 3), ("S3_r2", 3), ("S3_r3", 3),
                   ("M6_r0", 12), ("M6_r1", 12), ("M6_r2", 12)]:
        c = data[tag]
        out.append(f"/-! ### Exact Cholesky + Diagonal-Dominance Certificate for `{tag}` (`{d}x{d}`) -/")
        out.append(emit_vec_fn(f"{tag}_sc", c["sc"]))
        out.append(emit_mat_fn(f"{tag}_Ms", c["Ms"]))
        out.append(emit_mat_fn(f"{tag}_U", c["U"]))
        out.append(emit_mat_fn(f"{tag}_Del", c["Del"]))
        out.append(f"theorem chk_{tag} :")
        out.append(f"    verifyCholeskyDD {d} {c['g']} {c['s_mult']} {tag}_sc {tag} {tag}_Ms {tag}_U {tag}_Del = true := by")
        out.append("  decide")
        out.append("")

    out.append("end Lasserre3CapSetClosure")
    out.append("")

    OUT_LEAN.write_text("\n".join(out), encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(out)} lines); all 7 certificates pre-verified.")


if __name__ == "__main__":
    main()

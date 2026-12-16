# Unconditional All-Dimension Closure of the Degree-6 Lasserre Cap-Set Sandwich, Exponential Integrality Gap, and Pellegrino's Theorem

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **GitHub:** [0thernes](https://github.com/0thernes)  
**License:** Apache-2.0 (`Copyright 2026 Alexander Stephen Donahue`) · **Toolchain:** Lean `4.35.0` (zero Mathlib)

> **Honest Status Notice:** Erdős Problem #142 (asymptotics of $r_k(N)$) remains **OPEN** worldwide. This repository closes **all four open verification items of Erratum E35 (Frontier Point 27)** for the Degree-6 Lasserre cap-set relaxation over $\mathbb{F}_3^n$ and Pellegrino's theorem $\alpha_3(\mathbb{F}_3^3) = 9$. This preprint has not undergone external journal peer review.

---

## Key Machine-Checked Results

1. **E35(B1) / Frontier Point 27 — Single-Predicate All-$n \ge 4$ Degree-6 Sandwich:**  
   Seven Taylor-shifted ($q = 9 + r$) exact integer Cholesky + diagonal-dominance PSD certificates (`S3_r0..S3_r3` and `M6_r0..M6_r2`) prove `ShearFourierFeasible n D_cap3 muCap3OrbitSF` for **every** $n \ge 4$, unifying the lower witness and upper dual under one predicate:
   $$\frac{1}{6} \;\le\; \mathrm{Val}^{\mathrm{Deg6}}(\mathbb{F}_3^n) \;\le\; \frac{47}{200} + \frac{99}{200 \cdot 3^{n-2}} \qquad (\forall\, n \ge 4).$$
2. **E35(B2) — Indicator Relaxation Soundness:**  
   Every actual cap set $A \subseteq \mathbb{F}_3^n$ induces a feasible point `indMu A` for `FeasibleL3PlusF3` with objective value $|A|/3^n$.
3. **E35(B3) — Unconditional All-$n$ Exponential Integrality Gap (Zero External Citations):**  
   Self-contained zero-Mathlib proof of Ellenberg–Gijswijt (`|A| ≤ 3 M(n)` and `|A| ≤ 3 * (2755105/1000000)^n`) paired with a linear-pass trinomial DP `trinomLe` establishes a strict unconditional integrality gap for **$n \in \{16, 17\}$ and every $n \ge 19$** (sharpening $22 \le n \le 499$, removing any upper dimension cutoff, and proving $n = 18$ is a sharp exclusion boundary where $3M(18)/3^{18} \approx 0.16758 > 1/6$).
4. **E35(B4) — Pellegrino's Theorem $\alpha_3(\mathbb{F}_3^3) = 9$:**  
   Unconditional zero-Mathlib proof via the 13-plane tangent-slice parallel-coset obstruction (`capset_f3_3_le_nine`) paired with the paraboloid 9-cap witness `[0, 10, 11, 12, 15, 22, 23, 25, 26]`.

## Independent Verification Summary

| Verification Layer | Engine / Script | Verdict |
|---|---|---|
| 1. Primary kernel + strict axioms | `lake build` & `lean -DwarningAsError=true VerifyAxioms.lean` | **PASS** (0 warnings, `[propext, Classical.choice, Quot.sound]`) |
| 2. Fresh re-checker | `leanchecker --fresh PalomarSolution` | **PASS** (92.61s) |
| 3. Paranoid checker | `leanchecker-paranoid --fresh PalomarSolution` | **PASS** (117.82s) |
| 4. Independent export checker | `con-leche` (57.69 MB `leanexport`) | **PASS** (26.94s) |
| 5. Independent export checker | `con-ron` (57.69 MB `leanexport`) | **PASS** (21.02s) |
| 6. Independent Rust kernel | `nanoda_bin` (strict allowlist) | **PASS** (54.55s, 5,939 decls, 0 errors) |
| 7. Live tamper test | Injected `sorry` under `-DwarningAsError=true` | **PASS** (rejected, exit code 1) |
| 8. Dual zero-float Python verifiers | `verify.py --controls` & `verify_independent.py --controls` | **PASS** (0 floats, 6 + 6 controls) |

*Note: Upstream `lean4lean` binary is transparently logged as skipped because it does not yet parse Lean 4.35 module headers.*

## Quick Replication

```bash
python3 verify.py --controls
python3 verify_independent.py --controls
cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean
```

See [REPLICATION.md](REPLICATION.md), [CLAIMS.md](CLAIMS.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), and [LIMITATIONS.md](LIMITATIONS.md).

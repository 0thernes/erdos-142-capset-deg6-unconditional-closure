# Claims Ledger

All formal claims below are machine-checked in zero-Mathlib Lean 4.35.0 (`lean/Lasserre3CapSetClosure.lean` and `lean/PalomarSolution.lean`) and audited across 6 independent checkers (`lean/MULTI_KERNEL_AUDIT.json`).

| Claim ID | Claim Statement | Lean Theorem | Verification Status |
|---|---|---|---|
| **C1 (E35-B1 / Pt. 27)** | `muCap3OrbitSF` satisfies `ShearFourierFeasible` for all $n \ge 4$. | `Lasserre3CapSetClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4` | **Kernel-verified (6 checkers)** |
| **C2 (E35-B1 Sandwich)** | Over the single predicate `ShearFourierFeasible`, optimal density lies in $[1/6,\, 47/200 + 99/(200 \cdot 3^{n-2})]$ for all $n \ge 4$. | `Lasserre3CapSetClosure.degree6_capset_single_predicate_sandwich_all_n_ge_4` | **Kernel-verified (6 checkers)** |
| **C3 (E35-B2 Soundness)** | Every actual cap set $A \subseteq \mathbb{F}_3^n$ satisfies `FeasibleL3PlusF3 n (indMu A)`. | `Lasserre3CapSetClosure.capset_indicator_feasible_L3PlusF3` | **Kernel-verified (6 checkers)** |
| **C4 (E35-B3 Exp. Gap)** | Every cap set $A \subseteq \mathbb{F}_3^n$ satisfies $|A| \le 3 M(n) \le 3 \cdot (2.755105)^n$, yielding an unconditional exponential integrality gap vs. Degree-6 Lasserre for all $n \ge 34$. | `Lasserre3CapSetClosure.lasserre3_capset_unconditional_exp_gap_all_n` | **Kernel-verified (6 checkers)** |
| **C5 (E35-B3 Crossover)** | Exact strict separation $3M(n)/3^n < 1/6$ holds at $n = 16, 17$ and every $n \ge 19$; $n = 18$ is a sharp failure boundary ($18 M(18) \ge 3^{18}$). | `Lasserre3CapSetClosure.lasserre3_capset_unconditional_separation_exact` & `AdversarialTests.adv_eg_fails_at_18` | **Kernel-verified (6 checkers)** |
| **C6 (E35-B4 Pellegrino)** | Every cap set $A \subseteq \mathbb{F}_3^3$ has $|A| \le 9$, and `[0, 10, 11, 12, 15, 22, 23, 25, 26]` is an explicit 9-cap witness ($\alpha_3(\mathbb{F}_3^3) = 9$). | `Lasserre3CapSetClosure.pellegrino_alpha3_f3_3_eq_nine` | **Kernel-verified (6 checkers)** |

**Explicitly NOT claimed:**
- Resolution of Erdős Problem #142 ($r_k(N)$ asymptotics) or the cap-set capacity constant $\lim_{n\to\infty} \alpha_3(\mathbb{F}_3^n)^{1/n}$.
- Higher-degree sum-of-squares barriers ($\deg \ge 8$ or $\Omega(n)$).
- External journal peer review.

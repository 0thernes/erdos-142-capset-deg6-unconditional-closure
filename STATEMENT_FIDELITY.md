# Statement Fidelity Audit

This document audits exact alignment between the informal mathematical statements in `paper/main.tex` and the formal Lean 4.35.0 definitions in `lean/PalomarChallenge.lean` and `lean/Lasserre3CapSetClosure.lean`.

1. **No division-by-zero or junk-value loopholes:** All PSD inequalities, trinomial sums `trinomLe`, and exponential tail bounds (`5832 * 2755105^(3*n) < 3000000^(3*n)`) are stated in exact denominator-cleared integer/natural arithmetic.
2. **Non-vacuity verified (`lean/NonVacuity.lean`):** Concrete witnesses confirm `M(16) = 1961103`, explicit feasibility at $n = 4, 5, 10, 100$, and explicit 9-cap witness `[0, 10, 11, 12, 15, 22, 23, 25, 26]` in $\mathbb{F}_3^3$.
3. **Adversarial boundary sharpness (`lean/AdversarialTests.lean`):** Six negative/sharpness theorems certify that `n = 18` fails the $1/6$ separation, affine lines fail the cap-set predicate, and adding a 10th point breaks the 9-cap property.
4. **Axiom boundary (`lean/VerifyAxioms.lean`):** Every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (or no axioms); zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

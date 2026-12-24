# Degree-Six Cap-Set Bounds, an Exponential Integrality Gap, and the Nine-Point Cap in Dimension Three

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [0thernes](https://github.com/0thernes)  
**License:** Apache-2.0 (`Copyright 2026 Alexander Stephen Donahue`) · **Toolchain:** Lean `4.35.0` (zero Mathlib)

[Revision 1.0.1](CHANGELOG.md) · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Precise claims](CLAIMS.md) · [Reproduction](REPLICATION.md) · [What remains open](LIMITATIONS.md)

This unrefereed study concerns cap sets in $\mathbb F_3^n$. It leaves the integer asymptotic in [Erdős problem 142](https://www.erdosproblems.com/142) open. The original paper and verification record are preserved at [the first revision](https://github.com/0thernes/erdos-142-capset-deg6-unconditional-closure/tree/623a212bb146ff8b5e0284c12e366c2fc412c834). Cite an exact revision for the updated audit.

## Four results and their scope

1. **Degree-six sandwich.** For $n\ge4$, an explicit witness attains density $1/6$ under `ShearFourierFeasible`. For the same predicate the upper bound is $47/200+99/(200\cdot3^{n-2})$. The proof combines seven integer matrix certificates with the dimension-independent four-by-four block. See [the theorem](lean/Lasserre3CapSetClosure.lean) and [the predicate](lean/Lasserre3CapSetUpper.lean).
2. **Indicator soundness.** An actual cap set yields a feasible indicator for `FeasibleL3PlusF3` with scale one. Its normalized singleton sum is the cap's density. The [statement audit](STATEMENT_FIDELITY.md) distinguishes these two predicates.
3. **Strict separation.** For $n=16,17$ and every $n\ge19$, each cap has density strictly below $1/6$. At dimension 18 the upper estimate $3M(18)/3^{18}$ exceeds $1/6$. This explains the gap in that argument. The estimate alone cannot decide the true cap density. See [all four margins](CLAIMS.md).
4. **Dimension three.** The largest cap has size nine. The [formal proof](lean/Lasserre3CapSetClosure.lean) supplies the upper bound and an explicit witness. The [finite checker](scripts/check_boundary.py) also examines every triple of that witness.

## Supplement: precise decimal form of the classical upper bound (Tao 4a)

The [supplement](paper/EGPrecision.pdf) ([TeX](paper/EGPrecision.tex)) and [Lean proof](lean/EGPrecision.lean) give the all-dimension bound $|A| \le 3\,(2.755104613024)^d$ for any cap set in $\mathbb F_3^d$. The entire proof uses only standard Lean axioms. A general rational-parameter comparison and two axiom-free integer endpoint tests verify the chosen parameter. The value is a finer outward rounding of the **known Ellenberg--Gijswijt bound**, not a novel asymptotic improvement. The earlier registered 2.755105 result and historical paper are unchanged. This new decimal enclosure has not been separately registered.

## Reproduce the checks

Run these commands from the repository root with Python 3.12 and the pinned Lean 4.35.0 toolchain.

```sh
python3 -I -B scripts/check_inventory.py
python3 -I -B scripts/check_lean.py --records
python3 -I -B scripts/check_boundary.py
python3 -I -B verify.py --controls
python3 -I -B verify_independent.py --controls
python3 -I -B lean/run_multi_kernel_audit.py --core
```

The core command builds the proofs, compares 34 named axiom reports with the [reviewed transcript](lean/axioms.txt), tests all six solution terms against their named challenge propositions, exercises a live placeholder rejection and runs `leanchecker --fresh PalomarSolution`. [Reproduction instructions](REPLICATION.md) describe the additional tools needed for the extended audit.

## How to read the historical results

The [16 December record](lean/MULTI_KERNEL_AUDIT.json) reports a Lean build, two replays and three checks of an export rooted at the six solution declarations. The tools share sources or exports. The Rust checker reported **5,939 declarations, zero type-checking errors and one pretty-printing error**. The original `lean4lean` invocation was skipped after an incompatible-header diagnostic. A skipped checker supplies no verification. The [Python programs](REPLICATION.md) check finite data and controls. The universal quantifiers are part of the Lean statements.

The author used AI assistance in the research, formalization and typesetting. See [limitations and attribution](LIMITATIONS.md).

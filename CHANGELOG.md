# Revision history

## Unreleased

- Add an independently replayable exact rational parameter enclosure of the classical Ellenberg--Gijswijt bound: all-dimensional $|A| \le 3(2.755104613024)^d$. New supplementary note, four named Lean reports and fresh kernel replay. No new asymptotic method or registration is claimed.

- Check all twelve project modules for placeholders and require one checksum per tracked file outside the inventory itself.
- Compare 30 named dependency reports with the reviewed transcript. The seven additional queries cover four non-vacuity witnesses, two adversarial tests and the nine-point witness in claim C6. A repeated dependency or a substitution of other allowed axioms now fails validation.
- Verify the installer archive by digest before installing the pinned Lean toolchain in CI. The mathematical statements, proof terms and published paper are unchanged.

## 1.0.1 · 20 December 2026

The [revised paper](paper/main.pdf) corrects the proof exposition and the historical attribution. The six challenge propositions and their proof terms retain their original names. The changes in Lean source files are confined to comments.

- The degree-six lower bound applies to the supremum for a specified orbit predicate. It comes from one witness. The upper bound applies to every feasible point. The argument includes the constant four-by-four block and the seven coefficients of the other two blocks.
- The scaled Cholesky certificate uses $g M_s(i,j)=s_i s_j M(i,j)$. The proof now uses the inverse coordinate scaling. An equality replaces the strict comparison between two identical expressions for the exponential base.
- The cap indicator at scale one is a product of indicators on a list. Its soundness proof concerns `FeasibleL3PlusF3`. We removed a claim about the necessity of a particular correction term for a different predicate.
- The dimension-18 calculation tests a trinomial estimate. See [the four exact margins](CLAIMS.md). The figures and finite checks now make this scope explicit.
- The historical note in [Follett et al., Section 2](https://sites.lafayette.edu/mcmahone/files/2015/01/PartitionsAG43.pdf#page=2) connects the three-dimensional problem with Bose's work. The cited result of Pellegrino concerns dimension four. Earlier declaration names containing `Pellegrino` are retained for compatibility.
- The [audit](REPLICATION.md) checks the exact 23 axiom reports, six solution types, rejection of invalid transcripts and a live placeholder test. It distinguishes skipped tools from completed checks. The finite programs reject optimized Python runs that disable assertions.

## 1.0.0 · 16 December 2026

The [original revision](https://github.com/0thernes/erdos-142-capset-deg6-unconditional-closure/tree/623a212bb146ff8b5e0284c12e366c2fc412c834) preserves the first paper and the initial verification record. Read the [limitations](LIMITATIONS.md) when interpreting those archived checks.

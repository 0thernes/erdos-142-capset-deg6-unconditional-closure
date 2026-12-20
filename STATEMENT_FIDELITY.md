# Reading the formal statements

The [challenge](lean/PalomarChallenge.lean) defines six propositions, the [solutions](lean/PalomarSolution.lean) inhabit them and [the closure file](lean/Lasserre3CapSetClosure.lean) contains the underlying results. See [the claim register](CLAIMS.md) for the individual names.

## Domains and normalization

- `IsCapSetNat n A` requires a list of distinct natural numbers less than $3^n$ with `HasAffineLine n A = false`. Cardinality is the list length. The vector model uses base-three digits.
- `ShearFourierFeasible` includes $n\ge4$ and $D>0$. The upper bound on $y(1)/D$ follows by dividing the integer inequality by $200\cdot 3^{n-2}D$. The first target supplies a witness. The second gives bounds on every point of that predicate.
- The third target is about `FeasibleL3PlusF3 n 1 (indMu A)` and the singleton sum. It does not assert that an arbitrary indicator is already a shear–Fourier orbit vector. The fourth target combines an integer exponential estimate with the level-three witness for all $n$.
- The fifth target concludes $6|A|<3^n$ on the stated dimensions. [The dimension-18 control](lean/AdversarialTests.lean) proves an inequality about a trinomial upper bound. It establishes neither equality nor failure of strict separation for actual caps at dimension 18.
- The sixth target pairs a universal upper bound with an existential witness. The [nine-point calculation](scripts/check_boundary.py) independently checks the example. It supplies only the lower bound.

## Verification boundary

[Non-vacuity examples](lean/NonVacuity.lean) include dimensions 4, 5, 10 and 100. [Adversarial tests](lean/AdversarialTests.lean) include a line, a repeated point, an out-of-range point and the dimension-18 margin. [VerifyAxioms.lean](lean/VerifyAxioms.lean) requests 23 named reports. The audit checks that exact list against the allowed dependencies. Matching a solution to its formal target checks its type. Deciding whether the formal target faithfully captures an informal mathematical question still requires reading its definitions.

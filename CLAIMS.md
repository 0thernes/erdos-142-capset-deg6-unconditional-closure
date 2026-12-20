# E35 claim register

The six [challenge propositions](lean/PalomarChallenge.lean) and their [solution terms](lean/PalomarSolution.lean) specify the public interface. The [full proof](lean/Lasserre3CapSetClosure.lean) proves some stronger conjunctions. The table separates implications about the exact predicates from their mathematical interpretation. These finite-field results do not settle the integer asymptotic in Erdős #142.

| Claim | Exact scope | Lean source in Lasserre3CapSetClosure |
| --- | --- | --- |
| C1 · Feasibility | For every $n\ge4$, the specified orbit witness satisfies `ShearFourierFeasible` with $6y(1)=D$. | `link1_muCap3_shearFourier_feasible_all_n_ge_4` |
| C2 · Sandwich | For the same predicate, $n\ge4$ and positive scale $D$, the witness and universal upper inequality bound the supremum of $y(1)/D$ between $1/6$ and $47/200+99/(200\cdot3^{n-2})$. Lean uses integer inequalities. | `degree6_capset_single_predicate_sandwich_all_n_ge_4` |
| C3 · Soundness | For every `IsCapSetNat n A`, the indicator satisfies `FeasibleL3PlusF3 n 1 (indMu A)`. The singleton sum equals the length of the list. | `capset_indicator_feasible_L3PlusF3` |
| C4 · Exponential gap | For all $n$, the relaxation defined by `FeasibleL3PlusF3` admits density $1/6$. For a cap of size $a$, $10^{18n}(6a)^3\le5832\cdot2755105^{3n}$. The proof uses the exponential comparison for strict separation from $n=34$ onward. | `lasserre3_capset_unconditional_exp_gap_all_n` |
| C5 · Strict separation | For $n=16,17$ or $n\ge19$, every cap has $6a<3^n$. At $n=18$ the trinomial upper estimate alone misses the threshold. | `lasserre3_capset_unconditional_separation_exact` and [`AdversarialTests.adv_eg_n18_boundary_sharp`](lean/AdversarialTests.lean) |
| C6 · Dimension three | Every cap has at most nine points. The encoded list `[0, 10, 11, 12, 15, 22, 23, 25, 26]` attains nine. | `pellegrino_alpha3_f3_3_eq_nine` and `capSetF33Witness_valid` |

The exact cap bound $a\le3M(n)$ is `capset_nat_ellenberg_gijswijt_exact`. Here $M(n)$ sums the coefficients through degree $\lfloor 2n/3\rfloor$ in $(1+x+x^2)^n$, as expressed by `capBoundM_eq_trinomLe`. The sign of $3^n-18M(n)$ determines whether this estimate gives strict separation.

| $n$ | $M(n)$ | $3^n-18M(n)$ |
| ---: | ---: | ---: |
| 16 | 1,961,103 | 7,746,867 |
| 17 | 6,552,549 | 11,194,281 |
| 18 | 21,641,343 | −2,123,685 |
| 19 | 38,685,141 | 465,928,929 |

At dimension 18 the negative margin concerns this estimate. It gives no example of a cap having density at least $1/6$. Run [the boundary check](scripts/check_boundary.py) to recompute these four rows and test all 84 triples of the nine-point witness.

The [replay guide](REPLICATION.md) separates the Lean build and 23 axiom queries from checks of the six exported targets and the finite numerical controls. See [limitations](LIMITATIONS.md) for the status of the earlier audit.

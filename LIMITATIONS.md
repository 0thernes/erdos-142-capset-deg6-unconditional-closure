# Scope and limitations

- This is an unrefereed, AI-assisted preprint on a fixed degree-six relaxation over $\mathbb F_3^n$. It leaves open the asymptotic cap-set capacity, the higher-degree questions and the asymptotic formula for the integer progression problem.
- The dimension-18 exception belongs to the trinomial estimate. Read [the calculation](CLAIMS.md) before drawing any conclusion about the optimum in that dimension.
- Lean checks the propositions as written. The challenge definitions, modeling conventions and identification of those propositions with the paper require scrutiny. The historical export was rooted at six solution declarations. No claim of six independent mathematical proofs follows from checking shared material with multiple tools.
- The archived [audit JSON](lean/MULTI_KERNEL_AUDIT.json) records an incompatible-header skip for `lean4lean`. Its `ok` field on that entry reflects the old script's handling of a skip. The Rust checker reported a pretty-printing error alongside zero type-checking errors. New runs write separate local reports.
- The exact Python verifiers check finite certificates, finite comparisons and negative controls. Claims quantified over unbounded dimension depend on the formal proof. None of the computational checks establishes priority or external review.

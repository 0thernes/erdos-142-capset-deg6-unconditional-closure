# Reproduce E35

Use Python 3.12 and Lean 4.35.0 via Elan. [The toolchain](lean/lean-toolchain) is pinned and [the Lake manifest](lean/lake-manifest.json) has no external packages. Start from a fresh checkout and run the commands from its root. On Windows use the equivalent Python launcher.

## Source integrity and finite checks

```sh
sha256sum --strict -c CHECKSUMS.sha256
python3 -I -B scripts/check_inventory.py
python3 -I -B scripts/check_lean.py --records
python3 -I -B scripts/check_boundary.py
python3 -I -B verify.py --controls
python3 -I -B verify_independent.py --controls
```

The first command expects the distributed file bytes. Stop on a mismatch. In a Git checkout the inventory check compares the staged blob identities and requires one digest per tracked file other than the manifest. It rejects a missing, repeated or altered row. For an extracted archive without a Git index, omit only that inventory check. The records check covers the thirteen Lean modules in the Lake configuration and the saved dependencies. It checks a source digest and scans this particular set of sources after removing comments. It does not compile a proof. The boundary check recomputes the four printed coefficient margins, checks the nine-point witness against the Lean source and rejects three malformed cases. The two original programs use exact arithmetic with separate controls. These checks cover finite inputs.

## Core proof audit

```sh
python3 -I -B lean/run_multi_kernel_audit.py --core
```

The script builds with Lake and runs Lean on [VerifyAxioms.lean](lean/VerifyAxioms.lean) with warnings treated as errors. Every one of the 34 named reports must occur once in order and list only dependencies from `propext`, `Classical.choice` and `Quot.sound`. Each list must also agree with the [reviewed dependencies](lean/axioms.txt), including declarations that use no axioms. Ten altered logs test the parser. The added queries cover four more non-vacuity witnesses, two more adversarial tests and the nine-point witness in claim C6. Run `python3 -I -B scripts/check_lean.py` after the build for a second comparison with the saved transcript. A deliberate source change requires a review of the source digest in that script and of any changes in the dependency transcript. In a temporary source file, Lean checks each of the six solution terms against its public target. A separate negative control must fail with the specific placeholder diagnostic. The final kernel replays target `PalomarSolution` and `EGPrecision`. The original six challenge targets are unchanged; the additional four reports audit the precise classical EG enclosure.

A successful run writes `lean/.lake/build/e35-core.json`. Read the process exit status and compare the recorded source hashes before relying on a local report. A stale file can survive a later failed attempt.

## Optional extended checks

Add compatible versions of `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron` and `nanoda_bin` to PATH or the selected toolchain's bin directory. Their versions are external dependencies. Run

```sh
python3 -I -B lean/run_multi_kernel_audit.py
```

This repeats the core checks and uses the six named targets as export roots. The report includes the export size and digest, the Rust checker's message and the `lean4lean` outcome. Absence or a known incompatible header for optional `lean4lean` is recorded as a skip. The other tools are required for this mode. The output goes to `lean/.lake/build/e35-extended.json`. Both modes leave [the archived report](lean/MULTI_KERNEL_AUDIT.json) intact.

## Rebuild the manuscript

The bundled figures are sufficient to compile the paper. To regenerate the plots separately, install NumPy and Matplotlib, then run `python3 -I -B scripts/generate_figures.py`. Font and renderer differences can affect the plotting output. The numerical checks use only the Python standard library.

```sh
(cd paper && tectonic main.tex)
```

The [source package](dist/arxiv_submission.tar.gz) contains the same LaTeX and two figures. Its filename describes a packaging format and supplies no evidence of submission. Rebuilding the PDF can change its binary digest. Compare the rebuilt copy separately from the distributed checksums.

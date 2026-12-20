# Reproduce E35

Use Python 3.9+ and Lean 4.35.0 via Elan. [The toolchain](lean/lean-toolchain) is pinned and [the Lake manifest](lean/lake-manifest.json) has no external packages. Start from a fresh checkout and run the commands from its root. On Windows use the equivalent Python launcher.

## Source integrity and finite checks

```sh
sha256sum --strict -c CHECKSUMS.sha256
python3 -I -B scripts/check_boundary.py
python3 -I -B verify.py --controls
python3 -I -B verify_independent.py --controls
```

The first command expects the distributed file bytes. Stop on a mismatch. The second recomputes the four printed coefficient margins, checks the nine-point witness against the Lean source and rejects three malformed cases. The two original programs use exact arithmetic with separate controls. These checks cover finite inputs.

## Core proof audit

```sh
python3 -I -B lean/run_multi_kernel_audit.py --core
```

The script builds with Lake and runs Lean on [VerifyAxioms.lean](lean/VerifyAxioms.lean) with warnings treated as errors. Every one of the 23 named reports must occur once in order and list only dependencies from `propext`, `Classical.choice` and `Quot.sound`. Seven altered logs exercise the parser. In a temporary source file, Lean checks each of the six solution terms against its public target. A separate negative control must fail with the specific placeholder diagnostic. The final kernel replay targets `PalomarSolution`.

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

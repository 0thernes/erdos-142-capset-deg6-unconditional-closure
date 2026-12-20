#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify the four finite crossover rows and the ternary nine-point witness."""
from itertools import combinations
from math import comb
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
ROWS = [(16, 1961103, 7746867), (17, 6552549, 11194281),
        (18, 21641343, -2123685), (19, 38685141, 465928929)]
POINTS = (0, 10, 11, 12, 15, 22, 23, 25, 26)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trinomial(n):
    """Choose positions of the twos and then positions of the ones."""
    degree = 2 * n // 3
    return sum(comb(n, i) * comb(n - i, j)
               for i in range(degree // 2 + 1)
               for j in range(degree - 2 * i + 1))


def cap(points):
    if len(points) != 9 or len(set(points)) != 9 or any(x not in range(27) for x in points):
        return False
    return all(any(sum(x // position for x in triple) % 3 for position in (1, 3, 9))
               for triple in combinations(points, 3))


def main():
    claims = (ROOT / "CLAIMS.md").read_text(encoding="utf8")
    for n, size, margin in ROWS:
        m = trinomial(n)
        require((m, 3**n - 18*m) == (size, margin), f"coefficient mismatch at {n}")
        row = f"| {n} | {m:,} | {margin:,} |".replace("-", "−")
        require(claims.splitlines().count(row) == 1, f"printed row mismatch at {n}")
        print(row.replace("−", "-"))
    source = (ROOT / "lean/Lasserre3CapSetClosure.lean").read_text(encoding="utf8")
    match = re.findall(r"(?m)^def capSetF33Witness : List Nat := \[([0-9, ]+)\]$", source)
    require(len(match) == 1, "expected one explicit Lean witness")
    witness = tuple(int(k) for k in match[0].split(","))
    require(witness == POINTS and str(list(witness)) in claims, "witness mismatch")
    require(cap(witness), "invalid cap")
    require(not cap((0, 1, 2, *witness[3:])), "accepted a line")
    require(not cap((10, *witness[1:])), "accepted a duplicate")
    require(not cap((27, *witness[1:])), "accepted an out-of-range point")
    print("Four margins, all 84 witness triples and three negative controls passed.")


if __name__ == "__main__":
    main()

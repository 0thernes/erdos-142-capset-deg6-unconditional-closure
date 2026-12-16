#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 300-DPI publication figures for erdos-142-capset-deg6-unconditional-closure."""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
CERT_PATH = ROOT / "data" / "e35_alln_certs.json"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def trinomial_M(n: int) -> int:
    coeffs = [1]
    for _ in range(n):
        nxt = [0] * (len(coeffs) + 2)
        for i, c in enumerate(coeffs):
            nxt[i] += c
            nxt[i + 1] += c
            nxt[i + 2] += c
        coeffs = nxt
    return sum(coeffs[: (2 * n) // 3 + 1])


def make_fig1() -> None:
    ns = np.arange(3, 41)
    eg_density = np.array([3 * trinomial_M(int(n)) / (3 ** int(n)) for n in ns], dtype=float)
    ns_sand = np.arange(4, 41)
    lo_sand = np.full_like(ns_sand, 1.0 / 6.0, dtype=float)
    hi_sand = np.array([47.0 / 200.0 + 99.0 / (200.0 * (3 ** (int(n) - 2))) for n in ns_sand], dtype=float)

    known_n = np.array([3, 4, 5, 6])
    known_alpha = np.array([9 / 27, 20 / 81, 45 / 243, 112 / 729])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.5), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # Panel A: Full range n = 3..40 (log y)
    ax1.fill_between(ns_sand, lo_sand, hi_sand, color="#4C78A8", alpha=0.22,
                     label=r"Deg-6 sandwich $[1/6,\; 47/200 + 99/(200\cdot 3^{n-2})]$")
    ax1.plot(ns_sand, hi_sand, color="#2B5C8F", lw=1.6, ls="--", label="Deg-6 upper envelope")
    ax1.axhline(1.0 / 6.0, color="#1B4F72", lw=1.8, ls="-", label=r"Deg-6 lower witness ($1/6 \approx 0.1667$)")
    ax1.plot(ns, eg_density, color="#C0392B", lw=1.8, marker="o", ms=3.2,
             label=r"Unconditional EG bound $3M(n)/3^n$")
    ax1.scatter(known_n, known_alpha, color="#1E8449", s=45, zorder=6, marker="D",
                label=r"Exact $\alpha_3(\mathbb{F}_3^n)/3^n$ ($n=3..6$)")

    ax1.axvline(19, color="#7F8C8D", lw=1.0, ls=":")
    ax1.axvline(34, color="#8E44AD", lw=1.0, ls="-.")
    ax1.annotate(r"Permanent separation ($n \geq 19$)", xy=(19, float(eg_density[16])), xytext=(26.8, 0.42),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9), fontsize=8.4, color="#222222", ha="center")
    ax1.annotate(r"Closed-form exp. tail ($n \geq 34$)", xy=(34, float(eg_density[31])), xytext=(32.8, 0.088),
                 arrowprops=dict(arrowstyle="->", color="#8E44AD", lw=0.9), fontsize=8.4, color="#6C3483", ha="center")
    ax1.annotate(r"Pellegrino $9/27$", xy=(3, 9 / 27), xytext=(6.2, 0.62),
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=0.9), fontsize=8.4, color="#1E8449")

    ax1.set_yscale("log")
    ax1.set_xlim(2.5, 40.5)
    ax1.set_ylim(0.012, 1.35)
    ax1.set_xlabel(r"Dimension $n$ of $\mathbb{F}_3^n$")
    ax1.set_ylabel(r"Normalized cap-set / SDP density (log scale)")
    ax1.set_title(r"(a) Single-Predicate Deg-6 Sandwich vs. Unconditional EG Bound")
    ax1.grid(True, which="major", alpha=0.25, ls="--")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel B: Zoom n = 14..24 linear scale
    nz = np.arange(14, 25)
    egz = np.array([3 * trinomial_M(int(n)) / (3 ** int(n)) for n in nz], dtype=float)
    ax2.axhline(1.0 / 6.0, color="#1B4F72", lw=2.0, label=r"Lasserre deg-6 lower bound $1/6$")
    ax2.axhspan(0.08, 1.0 / 6.0, color="#27AE60", alpha=0.10, label=r"Strict integrality gap region ($< 1/6$)")
    ax2.plot(nz, egz, color="#C0392B", lw=1.8, marker="o", ms=5.5, zorder=5, label=r"$3M(n)/3^n$")

    # Highlight n=16, 17, 18, 19 specifically using exact computed values
    for n_pt, col, tx, ty, hdr in [
        (16, "#1E8449", 15.2, 0.112, r"$n=16$"),
        (17, "#1E8449", 17.0, 0.125, r"$n=17$"),
        (18, "#C0392B", 18.2, 0.194, r"$n=18$ fails!"),
        (19, "#1E8449", 19.8, 0.083, r"$n=19$"),
    ]:
        val = 3 * trinomial_M(n_pt) / (3 ** n_pt)
        lbl = f"{hdr}\n(${val:.4f} > 1/6$)" if n_pt == 18 else f"{hdr}\n(${val:.4f}$)"
        ax2.scatter([n_pt], [val], color=col, s=75, zorder=7, edgecolors="white", linewidth=0.9)
        ax2.annotate(lbl, xy=(n_pt, val), xytext=(tx, ty),
                     fontsize=8.2, color=col, fontweight="bold" if n_pt == 18 else "normal",
                     arrowprops=dict(arrowstyle="->", color=col, lw=0.8), ha="center")

    ax2.set_xlim(13.6, 24.4)
    ax2.set_ylim(0.068, 0.242)
    ax2.set_xticks(nz)
    ax2.set_xlabel(r"Dimension $n$")
    ax2.set_ylabel(r"Exact density $3M(n)/3^n$")
    ax2.set_title(r"(b) Exact $\lfloor 2n/3 \rfloor$ Crossover Around $n=16$–$19$")
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    out = FIG_DIR / "fig1_degree6_sandwich_and_eg_crossover.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    tags = ["S3_r0", "S3_r1", "S3_r2", "S3_r3", "M6_r0", "M6_r1", "M6_r2"]
    labels = [r"$S_3^{(r^0)}$" "\n" r"$(3\times 3)$",
              r"$S_3^{(r^1)}$" "\n" r"$(3\times 3)$",
              r"$S_3^{(r^2)}$" "\n" r"$(3\times 3)$",
              r"$S_3^{(r^3)}$" "\n" r"$(3\times 3)$",
              r"$M_6^{(r^0)}$" "\n" r"$(12\times 12)$",
              r"$M_6^{(r^1)}$" "\n" r"$(12\times 12)$",
              r"$M_6^{(r^2)}$" "\n" r"$(12\times 12)$"]
    margins = []
    for t in tags:
        Del = data[t]["Del"]
        d = len(Del)
        m = min(Del[i][i] - sum(abs(Del[i][j]) for j in range(d) if j != i) for i in range(d))
        margins.append(m)

    fig = plt.figure(figsize=(11.5, 4.4))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.15, 1.05], wspace=0.28)
    ax1 = fig.add_subplot(gs[0, 0])

    colors = ["#2E86C1"] * 4 + ["#D35400"] * 3
    x = np.arange(len(tags))
    bars = ax1.bar(x, margins, color=colors, width=0.62, edgecolor="#222222", linewidth=0.7)
    ax1.set_yscale("log")
    ax1.set_ylim(5e3, 2.2e11)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel(r"Min. exact integer DD margin $\min_i(\Delta_{ii} - \sum_{j\neq i}|\Delta_{ij}|)$")
    ax1.set_title(r"(a) Shifted ($q=9+r$) Integer Cholesky+DD Margins")
    ax1.grid(True, axis="y", alpha=0.25, ls="--")
    for b, val in zip(bars, margins):
        exp = int(np.floor(np.log10(val)))
        mant = val / (10 ** exp)
        lbl = rf"${mant:.2f}\!\times\!10^{{{exp}}}$"
        ax1.text(b.get_x() + b.get_width() / 2.0, val * 1.28, lbl,
                 ha="center", va="bottom", fontsize=7.6)
    p1 = mpatches.Patch(color="#2E86C1", label=r"3-var shear block $S_3(9+r)$")
    p2 = mpatches.Patch(color="#D35400", label=r"12-var Fourier block $M_6(9+r)$")
    ax1.legend(handles=[p1, p2], loc="upper right", frameon=True)

    # Panel B: 3 slices z = 0, 1, 2 of F_3^3 showing the paraboloid 9-cap witness
    ax2 = fig.add_subplot(gs[0, 1])
    witness = {0, 10, 11, 12, 15, 22, 23, 25, 26}
    pts = {z: [] for z in range(3)}
    for idx in range(27):
        vx, vy, vz = idx % 3, (idx // 3) % 3, (idx // 9) % 3
        pts[vz].append((vx, vy, idx in witness, idx))

    offsets = [0.0, 4.1, 8.2]
    for z in range(3):
        ox = offsets[z]
        # Draw 3x3 grid box
        rect = mpatches.FancyBboxPatch((ox - 0.45, -0.45), 2.9, 2.9, boxstyle="round,pad=0.06",
                                       facecolor="#F8F9F9", edgecolor="#7F8C8D", lw=1.0)
        ax2.add_patch(rect)
        for gx in range(3):
            ax2.plot([ox + gx, ox + gx], [0, 2], color="#D5D8DC", lw=0.8, zorder=1)
        for gy in range(3):
            ax2.plot([ox, ox + 2], [gy, gy], color="#D5D8DC", lw=0.8, zorder=1)
        cnt = 0
        for vx, vy, in_cap, idx in pts[z]:
            if in_cap:
                cnt += 1
                ax2.scatter([ox + vx], [vy], s=190, color="#1E8449", edgecolors="black", lw=1.0, zorder=4)
                ax2.text(ox + vx, vy, str(idx), ha="center", va="center", color="white", fontsize=7.5, fontweight="bold", zorder=5)
            else:
                ax2.scatter([ox + vx], [vy], s=75, color="white", edgecolors="#95A5A6", lw=0.9, zorder=3)
        unit = "pt" if cnt == 1 else "pts"
        ax2.text(ox + 1.0, 2.75, rf"Slice $z={z}$ ({cnt} {unit})", ha="center", va="bottom", fontsize=8.8, fontweight="bold")

    ax2.text(5.1, -1.05,
             r"Paraboloid 9-cap $z \equiv x^2+y^2\;(\mathrm{mod}\;3)$: $|A|=10 \Rightarrow m_u=12<13 \Rightarrow \exists T_u \Rightarrow |A|\leq 1+4+4=9$",
             ha="center", va="top", fontsize=7.8, color="#2C3E50",
             bbox=dict(boxstyle="round,pad=0.32", facecolor="#EBF5FB", edgecolor="#2E86C1", lw=0.8))
    ax2.set_xlim(-0.8, 11.1)
    ax2.set_ylim(-1.55, 3.35)
    ax2.axis("off")
    ax2.set_title(r"(b) Pellegrino's Theorem $\alpha_3(\mathbb{F}_3^3)=9$ & Paraboloid Witness")

    out = FIG_DIR / "fig2_cholesky_dd_and_pellegrino.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()

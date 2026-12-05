"""Generate publication-grade 2-panel vector PDF figure for Cycle 29 (pi(H_k^r) & pi(H_4^5))."""

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main():
    repo = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = repo / "paper" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), dpi=300)

    # --- Panel (a): Gain over Sidorenko (1982) (k-2)/r across odd r = 5..21 ---
    rs = [7, 9, 11, 13, 15, 17, 19, 21]
    for d, col, mk, lbl in [
        (3, "#1f5aa6", "o", r"$d = 3$ ($H_{r-1}^r$, Thm 1.1)"),
        (5, "#2b8a3e", "s", r"$d = 5$ ($H_{r-3}^r$, Thm 1.1)"),
        (7, "#d9480f", "^", r"$d = 7$ ($H_{r-5}^r$, Thm 1.1)"),
    ]:
        xs, ys = [], []
        for r in rs:
            if 2 * d < r:
                a = r
                b = -(r + d + 1)
                c = d + (d + 1) / (r + 2)
                x_lb = (-b - math.sqrt(b * b - 4 * a * c)) / (2 * a)
                gain = (1.0 - d / r) - (1.0 - x_lb)  # = x_lb - d/r
                xs.append(r)
                ys.append(gain * 100.0)
        ax1.plot(xs, ys, marker=mk, color=col, linewidth=1.8, markersize=5.5, label=lbl)

    # Highlight the r=5, d=3 (H_4^5) Terwilliger breakthrough!
    gain_h45 = (0.4 - 146145983 / 375000000) * 100.0
    ax1.scatter([5], [gain_h45], color="#b2182b", marker="*", s=160, zorder=6,
                label=r"$H_4^5$ ($r=5, d=3$, Thm 1.2: $S_5$-Terwilliger)")
    ax1.annotate(r"$H_4^5$: $+1.028\%$ below $2/5$",
                 xy=(5, gain_h45), xytext=(5.3, 0.83),
                 fontsize=8.2, color="#b2182b", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b2182b", lw=1.0))

    ax1.set_xlabel(r"Uniformity $r$ (odd)")
    ax1.set_ylabel(r"Gain below Sidorenko's $(k-2)/r$  ($\times 10^{-2}$)")
    ax1.set_title(r"(a) Strict Improvements Over Sidorenko (1982)")
    ax1.set_xticks([5, 7, 9, 11, 13, 15, 17, 19, 21])
    ax1.set_xlim(4.2, 21.8)
    ax1.set_ylim(0.0, 1.16)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    # --- Panel (b): Explicit one-term finite-n envelope B_{4,5}(n) for H_4^5 ---
    ns = np.arange(12, 220)
    tau = 146145983 / 375000000
    c56 = 5934169 / 7812500
    B_vals = tau + c56 / (ns - 6.0)
    sid_n = (2.0 * ns - 5.0) / (5.0 * (ns - 4.0))

    ax2.plot(ns, B_vals, color="#b2182b", linewidth=2.0, label=r"Our envelope $B_{4,5}(n)$ (Thm 1.2)")
    ax2.plot(ns, sid_n, color="#1f5aa6", linewidth=1.6, linestyle="--",
             label=r"Finite-$n$ Sidorenko $(2n-5)/(5(n-4))$")
    ax2.axhline(0.40, color="#444444", linewidth=1.1, linestyle=":", label=r"Sidorenko 1982 asymp. $2/5 = 0.40$")
    ax2.axhline(0.39, color="#2b8a3e", linewidth=1.1, linestyle="-.", label=r"Threshold $39/100 = 0.39$ ($n \geq 2,745$)")
    ax2.axhline(tau, color="#b2182b", linewidth=0.9, alpha=0.45)

    # Mark crossovers n=27 and n=80
    b27 = tau + c56 / 21.0
    b80 = tau + c56 / 74.0
    ax2.scatter([27, 80], [b27, b80], color="#b2182b", s=36, zorder=5)
    ax2.annotate(r"$n = 27$", xy=(27, b27), xytext=(38, b27 + 0.022),
                 fontsize=8.2, arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9))
    ax2.annotate(r"$n = 80$", xy=(80, b80), xytext=(95, b80 + 0.022),
                 fontsize=8.2, arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9))

    ax2.set_xlabel(r"Number of vertices $n$")
    ax2.set_ylabel(r"Density upper bound on $\mathrm{ex}(n, H_4^5) / C(n, 5)$")
    ax2.set_title(r"(b) Finite-$n$ Envelope $B_{4,5}(n)$ for $\pi(H_4^5)$")
    ax2.set_xlim(12, 220)
    ax2.set_ylim(0.382, 0.505)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    plt.tight_layout(pad=1.2)
    out_pdf = fig_dir / "hkr_sidorenko_bounds.pdf"
    out_png = fig_dir / "hkr_sidorenko_bounds.png"
    fig.savefig(out_pdf, bbox_inches="tight")
    fig.savefig(out_png, bbox_inches="tight", dpi=200)
    print(f"Saved {out_pdf} ({out_pdf.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()

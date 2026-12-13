#!/usr/bin/env python3
"""Generate publication-grade 300-DPI vector PDF figures for the manuscript."""

from math import factorial
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# =========================================================================
# Figure 1: Kurtosis Phase Transitions (Log-Convex rho_c=2 & LazyRad p_c)
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), dpi=300)

# Panel (a): Log-convex phase transition at rho_c = 2
rhos = np.linspace(1.01, 3.2, 400)
colors = ["#1b4f72", "#117a65", "#b9770e", "#922b21"]
for q, col in zip([2, 3, 4, 5], colors):
    y = np.minimum(1.0, (rhos / 2.0) ** (q - 2))
    ax1.plot(rhos, y, lw=2.0, color=col, label=rf"$p = {2*q}$ ($q = {q}$)")
ax1.axvline(2.0, color="#444444", ls="--", lw=1.2)
ax1.text(2.04, 0.16, r"$\rho_c = 2$" + "\n" + r"($\kappa_4 = 3\sigma^4$, Laplace)", fontsize=8.5, color="#333333")
ax1.text(1.12, 0.87, "2-point local\nregime ($n=2$)", fontsize=8.3, color="#555555")
ax1.text(2.25, 0.87, "Gaussian-limit\nregime ($n\\to\\infty$)", fontsize=8.3, color="#555555")
ax1.set_xlabel(r"Kurtosis ratio $\rho = r_2 / r_1^2 = \mathbb{E}[X^4] / (3\sigma^4)$")
ax1.set_ylabel(r"Normalized sharp constant $C_{2q}^*(X) / H_{2q,\infty}(X)$")
ax1.set_title(r"(a) Log-convex phase transition at $\rho_c = 2$")
ax1.set_xlim(1.0, 3.2)
ax1.set_ylim(0.0, 1.12)
ax1.grid(True, alpha=0.25, lw=0.6)
ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

# Panel (b): Lazy-Rademacher X_p vertex-vs-diagonal phase transition (p=6 and p=8, normalized by H_{2q,inf}(1))
ps = np.linspace(1.0 / 3.0 + 1e-4, 1.0, 500)
def v2_lazy(q, p):
    return (p ** (1 - q)) * ((2 ** q - 2 ** (2 - q)) * p - (2 - 2 ** (2 - q)))
def hinf_lazy(q, p):
    return factorial(2 * q) / (2 ** (q + 1) * factorial(q - 2)) * (3 * p - 1) / (3 * p)

# Plot normalized by V_{2q,2}(1) = 2^q - 2 so both q=3 and q=4 fit cleanly on one axis
for q, col, ls, pc, lbl_pc in [
    (3, "#1f618d", "-", (15 + np.sqrt(105)) / 60.0, r"$p_c(6) \approx 0.4208$"),
    (4, "#a93226", "-", 1.0 / 2.6323149101887175, r"$p_c(8) \approx 0.3799$"),
]:
    scale = hinf_lazy(q, 1.0)
    v2 = v2_lazy(q, ps) / scale
    hi = hinf_lazy(q, ps) / scale
    c_exact = np.minimum(v2, hi)
    ax2.plot(ps, v2, color=col, lw=1.1, ls=":", alpha=0.65)
    ax2.plot(ps, hi, color=col, lw=1.1, ls="--", alpha=0.65)
    ax2.plot(ps, c_exact, color=col, lw=2.2, label=rf"$C_{{{2*q}}}^*(X_p) / H_{{{2*q},\infty}}(\varepsilon)$")
    val_pc = v2_lazy(q, pc) / scale
    ax2.scatter([pc], [val_pc], color=col, s=36, zorder=5)
    offset_y = 0.045 if q == 3 else -0.095
    ax2.annotate(lbl_pc, xy=(pc, val_pc), xytext=(pc + 0.06, val_pc + offset_y),
                 fontsize=8.2, color=col, arrowprops=dict(arrowstyle="->", color=col, lw=0.8))

ax2.axvline(1.0 / 3.0, color="#444444", ls="--", lw=1.1)
ax2.text(0.345, 0.50, r"$p = 1/3$" + "\n" + r"($X_{\mathrm{LC}}, C^*=0$)", fontsize=8.0, color="#333333")
ax2.set_xlabel(r"Sparsity parameter $p \in (1/3, 1]$ of lazy Rademacher $X_p$")
ax2.set_ylabel(r"Normalized sharp constant $C_{2q}^*(X_p) / H_{2q,\infty}(\varepsilon)$")
ax2.set_title(r"(b) Lazy-Rademacher vertex vs. diagonal transition")
ax2.set_xlim(0.31, 1.02)
ax2.set_ylim(-0.02, 0.62)
ax2.grid(True, alpha=0.25, lw=0.6)
ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig("/srv/work/lenovo-ym/gem4-frontier-r1/repo/paper/fig1_kurtosis_phase_transitions.pdf", bbox_inches="tight")
plt.close(fig)

# =========================================================================
# Figure 2: Rademacher C*_{2q}(eps) vs Jakimiuk (2025) & Zero-Kurtosis Collapse
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), dpi=300)

# Panel (a): Rademacher exact 2^q - 2 vs Jakimiuk (2025) bound
qs = np.arange(2, 11)
ps_even = 2 * qs
c_sharp = np.array([2 ** q - 2 for q in qs], dtype=float)
# Jakimiuk (2025, arXiv:2503.07001 Sec 5.2): C_4 = 2, C_p = 2^{(4-p)/2} * 3p(p-1)(p-2)(p-3)/128 for p >= 6
c_jak = []
for p_e in ps_even:
    if p_e == 4:
        c_jak.append(2.0)
    else:
        c_jak.append((2.0 ** ((4 - p_e) / 2.0)) * 3.0 * p_e * (p_e - 1) * (p_e - 2) * (p_e - 3) / 128.0)
c_jak = np.array(c_jak)

ax1.semilogy(ps_even, c_sharp, "o-", lw=2.2, ms=5.5, color="#1b4f72", label=r"Exact sharp $C_{2q}^*(\varepsilon) = 2^q - 2$ (Thm. 3)")
ax1.semilogy(ps_even, c_jak, "s--", lw=1.8, ms=5.0, color="#a93226", label=r"Jakimiuk (2025) bound $C_{2q}^{\mathrm{Jak}}$")
ax1.set_xlabel(r"Even moment order $p = 2q$")
ax1.set_ylabel(r"Uniform diagonal stability constant (log scale)")
ax1.set_title(r"(a) Exact Rademacher constant vs. Jakimiuk (2025)")
ax1.set_xticks(ps_even)
ax1.grid(True, which="both", alpha=0.25, lw=0.6)
ax1.legend(loc="best", frameon=True, framealpha=0.92)

# Panel (b): Zero-kurtosis O(1/n) collapse vs repaired s=3 stabilization
ns = np.arange(2, 31)
# Exact p=6 facet ratios for X_LC (kappa_6 = -6) and X_LV (kappa_6 = +43719/1250 = 34.9752)
d2_lc = 6.0 * (2 * ns - 1) / (ns * (ns - 1))
d2_lv = (43719.0 / 1250.0) * (2 * ns - 1) / (ns * (ns - 1))
d3_lc = np.full_like(ns, 6.0, dtype=float)
d3_lv = np.full_like(ns, 43719.0 / 1250.0, dtype=float)

ax2.semilogy(ns, d2_lv, "o-", lw=1.9, ms=3.5, color="#a93226", label=r"$X_{\mathrm{LV}}$ quadratic ratio $C_{6,n}^*(X_{\mathrm{LV}}) = \Theta(1/n)$")
ax2.semilogy(ns, d2_lc, "s-", lw=1.9, ms=3.5, color="#1f618d", label=r"$X_{\mathrm{LC}}$ quadratic ratio $C_{6,n}^*(X_{\mathrm{LC}}) = \Theta(1/n)$")
ax2.semilogy(ns, d3_lv, "--", lw=1.6, color="#a93226", alpha=0.75, label=r"$X_{\mathrm{LV}}$ repaired $s=3$ constant ($34.9752$)")
ax2.semilogy(ns, d3_lc, "--", lw=1.6, color="#1f618d", alpha=0.75, label=r"$X_{\mathrm{LC}}$ repaired $s=3$ constant ($6$)")
ax2.set_xlabel(r"Dimension $n$")
ax2.set_ylabel(r"Stability constant at $p = 6$ (log scale)")
ax2.set_title(r"(b) Zero-kurtosis $\Theta(1/n)$ collapse and $s=3$ repair")
ax2.grid(True, which="both", alpha=0.25, lw=0.6)
ax2.legend(loc="lower left", fontsize=7.8, frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig("/srv/work/lenovo-ym/gem4-frontier-r1/repo/paper/fig2_rademacher_vs_jakimiuk_and_collapse.pdf", bbox_inches="tight")
plt.close(fig)
print("FIGURES_GENERATED_OK")

# Complete Resolution of the Chávez--Sheng Diagonal Stability Conjecture, Exact Sharp Even-Order Khintchine Constants, and Kurtosis Phase Transitions

[![Verification CI](https://github.com/lluiseriksson/chavez-sheng-diagonal-stability/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/chavez-sheng-diagonal-stability/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete mathematical resolution and 5-layer machine verification of **Conjecture 5.1** (the Diagonal Stability Conjecture) and **Section 5.2** (standard exponentials) of Á. Chávez and S. Sheng, *Stability of Khintchine-type inequalities via log-monotonicity* (`arXiv:2606.19313`, June 2026), together with the exact sharp $n$-uniform even-order Rademacher diagonal stability constant $C_{2q}^*(\varepsilon) = 2^q - 2$ for all $q \ge 2$ (exponentially improving J. Jakimiuk, `arXiv:2503.07001`, 2025).

## Summary of Main Results

1. **Theorem 1 (Complete Resolution and Excess-Kurtosis Trichotomy for Chávez--Sheng Conjecture 5.1):**
   For every even integer $p = 2q \ge 4$ and every symmetric random variable $X$ with $\mathbb{E}[X^{2q}] < \infty$ whose normalized moment sequence $r_k = k!\,\mathbb{E}[X^{2k}]/(2k)!$ is log-concave (resp. log-convex), an $n$-uniform diagonal stability constant $C_{2q}^*(X) > 0$ exists **if and only if** $r_2 < r_1^2$ (resp. $r_2 > r_1^2$), equivalently nonzero excess kurtosis $\kappa_4(X) \neq 0$.
   - **Refutation of the unqualified conjecture in both regimes:** Explicit realizable zero-kurtosis laws $X_{\mathrm{LC}}$ (lazy Rademacher $p = 1/3$) and $X_{\mathrm{LV}}$ (exact-rational Rademacher--Laplace mixture $t = 1/5, A = 9/10, B = 7/10$) satisfy $r_2 = r_1^2$ and strict log-concavity/convexity for $k \ge 2$, yet $C_{2q,n}^*(X) = \Theta(1/n) \to 0$ for all $q \ge 3$.
   - **Unified $s$-th order repair:** Whenever $r_j = r_1^j$ for $j < s$ and $r_s \neq r_1^s$ ($2 \le s \le q$), $C_{2q,n}^*(X) = \Theta(n^{-(s-2)})$, and replacing $\sum_k (a_k^2 - 1/n)^2$ by $\sum_k (a_k^{2s} - n^{1-s})$ restores $n$-uniform stability via exact pairwise Robin-Hood transfer telescoping.

2. **Theorem 2 (Exact Universal Sharp Constant, Kurtosis Phase Transition at $\rho_c = 2$, Complete Homogeneous Symmetric Polynomials $h_q$, and Standard Exponentials):**
   For every log-convex symmetric $X$ with kurtosis ratio $\rho = r_2/r_1^2 > 1$ and every $q \ge 2, n \ge 2$:
   $$C_{2q}^*(X) \ge \min\!\left\{1,\ \left(\frac{\rho}{2}\right)^{q-2}\right\} H_{2q,\infty}(X), \qquad H_{2q,\infty}(X) = \frac{(2q)!}{2(q-2)!} r_1^{q-2}(r_2 - r_1^2).$$
   The bound is **exact** across the phase transition at $\rho_c = 2$ ($\kappa_4 = 3\sigma^4$): exact equality $C_{2q}^*(X) = H_{2q,\infty}(X)$ holds for all $\rho \ge 2$ (including symmetric Laplace), and exact equality $C_{2q}^*(X_p) = (\rho/2)^{q-2} H_{2q,\infty}(X_p) = H_{2q,2}(X_p)$ holds for Bernoulli--Gaussian scale mixtures with $p = 1/\rho \in (1/2, 1)$. For complete homogeneous symmetric polynomials and i.i.d. standard exponentials $E_k \sim \mathrm{Exp}(1)$ (Chávez--Sheng Section 5.2), $h_q(x) - h_q(u_n) \ge \frac{1}{2(q-2)!}\|x-u_n\|_2^2$ and $\mathbb{E}[(\sum x_k E_k)^q] - \mathbb{E}[(\frac{1}{n}\sum E_k)^q] \ge \frac{q(q-1)}{2}\|x-u_n\|_2^2$ with exact sharp constants for all $q \ge 2, n \ge 2$; for signed weights $a \in S^{n-1}$ at $p = 4$, $\mathbb{E}[(\sum a_k E_k)^4] \ge 3 + \frac{10}{3}\sum a_k^4$ (and $3 + 6\sum a_k^4$ when $\sum a_k = 0$), both constants sharp.

3. **Theorem 3 (Exact Sharp $n$-Uniform Rademacher Diagonal Stability Constant $C_{2q}^*(\varepsilon) = 2^q - 2$):**
   For every even integer $p = 2q \ge 4$ and every $n \ge 2$, $C_{2q}^*(\varepsilon) = 2^q - 2$ (attained at $n = 2, a = \pm e_1, \pm e_2$), improving Jakimiuk's (2025) bound $C_{2q}^{\mathrm{Jak}} \sim q^4 2^{-q}$ by an exponential factor $\sim 4^q/q^4$.

4. **Theorem 4 (Complete Exact Constants $C_{6,n}^*(X)$ and $C_6^*(X)$ for All Symmetric Laws at $p = 6$):**
   Establishes the sharp simplex range $\frac{2n-1}{n(n-1)} \le \frac{\sum x_k^3 - 1/n^2}{\sum x_k^2 - 1/n} \le 1 + \frac{1}{n}$ for all $n \ge 2$ and yields exact closed-form constants for every symmetric random variable $X$ at $p = 6$ with an exact extremizer transition at $\kappa_6(X) = 0$.

5. **Theorem 5 (Pairwise $u = h^2$ Convexity Reduction and Vertex-vs-Diagonal Phase Transitions for Lazy Rademacher Laws):**
   Reduces the simplex optimization for every lazy Rademacher law $X_p$ ($p \in (1/3, 1]$) and every $q \ge 2, n \ge 2$ to $k$-uniform vectors $u_k$, proves the existence of a vertex-vs-diagonal regime separation for all $q \ge 3$, and establishes the exact sharp formula $C_{2q}^*(X_p) = \min\{V_{2q,2}(X_p), H_{2q,\infty}(X_p)\}$ for $p_{\mathrm{ord}} \in \{6, 8\}$ with exact algebraic thresholds $p_c(6) = (15+\sqrt{105})/60 \approx 0.4207825128$ and $p_c(8) = 1/u_* \approx 0.3798937567$ ($u_*^3 - 9u_*^2 - 120u_* + 360 = 0$).

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** Exact-$\mathbb{Q}$ verifier with AST self-audit `(0, 0, 0)` (zero floating-point literals, zero float calls, zero float libraries) certifying `C01`--`C05`.
- **Layer 2 (`verify/hp_check.py`):** 50-digit `mpmath` verification (`HP_ALL_PASS`).
- **Layer 3 (`verify/test_chavez_sheng.py`):** 39-test `pytest -W error` suite with adversarial negative controls.
- **Layer 4 (`lean/`):** Constructive pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, zero Mathlib, zero `sorry`/`admit`/`native_decide`, zero `Classical.choice`, axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$).
- **Layer 5 (`paper/main.tex` / `paper/main.pdf`):** Complete publication-grade manuscript with vector figures.

## Quick Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v verify/test_chavez_sheng.py
cd lean && lake build && lake env lean ChavezSheng/AuditAxioms.lean
```

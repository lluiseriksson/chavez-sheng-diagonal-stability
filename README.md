# Sharp Diagonal Stability of Even-Order Khintchine Inequalities, Exact Rademacher Constants, and Kurtosis Phase Transitions

Companion MIT-licensed verification repository for the manuscript:

> Lluís Eriksson, *Sharp Diagonal Stability of Even-Order Khintchine Inequalities, Exact Rademacher Constants, and Kurtosis Phase Transitions* (December 2026).

## Main Results

1. **Exact Kurtosis Characterization, Zero-Kurtosis Collapse, and Robin-Hood Stability (Theorem 1.1):** For every symmetric law $X$ with log-concave or log-convex normalized even moments $r_k(X) = k!\,\mathbb{E}[X^{2k}]/(2k)!$, an $n$-uniform quadratic diagonal stability constant $C_{2q}^*(X) > 0$ ($2q \ge 4$) exists if and only if $r_2 \neq r_1^2$ ($\kappa_4(X) \neq 0$). Explicit non-Gaussian zero-kurtosis laws $X_{\mathrm{LC}}$ and $X_{\mathrm{LV}}$ (strictly log-monotone for $k \ge 2$) satisfy $C_{2q,n}^*(X) = \Theta(1/n) \to 0$ for all $q \ge 3$. In general, $r_j = r_1^j$ ($j < s$), $r_s \neq r_1^s$ gives $C_{2q,n}^*(X) = \Theta(n^{-(s-2)})$, and $n$-uniform stability is restored in $\sum_k (a_k^{2s} - n^{1-s})$.
2. **Universal Log-Convex Sharp Bound, Phase Transition at $\rho_c = 2$, and Standard Exponentials (Theorem 1.2):** $C_{2q}^*(X) \ge \min\{1, (\rho/2)^{q-2}\} H_{2q,\infty}(X)$ ($\rho = r_2/r_1^2 > 1$), exact for all $\rho \ge 2$ (including symmetric Laplace) and for Bernoulli/Gaussian scale mixtures across $\rho \in (1, 2)$. Yields exact sharp $n$-uniform constants $\frac{1}{2(q-2)!}$ for complete homogeneous symmetric polynomials $h_q$ and $\frac{q(q-1)}{2}$ for positive-weight standard exponentials, plus $\mathbb{E}[(\sum a_k E_k)^4] \ge 3 + \frac{10}{3}\sum a_k^4$ (exact asymptotic infimum $10/3$, exact identity $3 + 6\sum a_k^4$ when $\sum a_k = 0$) for signed $a \in S^{n-1}$.
3. **Exact Sharp $n$-Uniform Rademacher Constant (Theorem 1.3):** $C_{2q}^*(\varepsilon) = 2^q - 2$ for every even integer $p = 2q \ge 4$ (full equality characterization for $q = 2$, $q = 3$, and unique attainment at $n = 2, a = \pm e_1, \pm e_2$ for $q \ge 4$), improving Jakimiuk (2025) on all even integers by $\Theta(4^q/q^4)$.
4. **Closed-Form $p = 6$ Constants for All Symmetric Laws (Theorem 1.4):** Exact sharp simplex cubic/quadratic range and closed-form $C_{6,n}^*(X), C_6^*(X)$ with extremizer transition at $\kappa_6(X) = 0$.
5. **Lazy Rademacher Phase Transitions (Theorem 1.5):** Universal pairwise $u = h^2$ convexity reduction on $[1/3, 1]$, unique crossing $p_*(2q) \in (1/3, 1)$ for all $q \ge 3$, and exact sharp formula $C_{2q}^*(X_p) = \min\{V_{2q,2}(X_p), H_{2q,\infty}(X_p)\}$ for $p_{\mathrm{ord}} \in \{6, 8\}$ with $p_c(6) = (15+\sqrt{105})/60$ and $p_c(8) = 1/u_*$ ($u_*^3 - 9u_*^2 - 120u_* + 360 = 0$).

## Verification Architecture

All continuous analytic reductions are proved self-containedly in `paper/main.tex`. Every discrete algebraic factorization, sum-of-squares identity, polynomial sign bracket, moment computation, and integer induction inequality (Certificates `C01` through `C05`) is machine-checked across five layers:

1. `verify/verify_zero_float.py`: AST-audited `(0, 0, 0)` zero-float exact-$\mathbb{Q}$ verifier (`CERT_BUNDLE_SHA256=dea42aa786d9ed8d8cfd064f916aadaee750c9c8fca6a0ae33aa50d47592bcea`).
2. `verify/hp_check.py`: 50-digit `mpmath` high-precision audit (`HP_ALL_PASS`).
3. `verify/test_chavez_sheng.py`: 39 adversarial tests (`pytest -W error`).
4. `lean/ChavezSheng/Basic.lean`: 23 constructive pure-`Init` Lean 4.36.0 theorems (`-DwarningAsError=true`, axioms within `{propext, Quot.sound}`, zero `Classical.choice`/`sorryAx`/`native_decide`).
5. `.github/workflows/ci.yml`: Automated GitHub Actions CI running Python Layers 1-3, Lean 4.36.0 Layer 4, and 3x `pdflatex` zero-warning PDF audit.

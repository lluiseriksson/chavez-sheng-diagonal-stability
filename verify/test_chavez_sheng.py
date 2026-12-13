#!/usr/bin/env python3
"""Layer 3: Comprehensive pytest -W error suite with adversarial negative controls."""

from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import sys

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_zero_float as vzf


def Fq_float(r, x, q):
    poly = np.zeros(q + 1, dtype=np.float64)
    poly[0] = 1.0
    g = np.array([float(r[j]) / factorial(j) for j in range(q + 1)], dtype=np.float64)
    for xk in x:
        if xk == 0.0:
            continue
        fac = g * (xk ** np.arange(q + 1))
        nxt = np.zeros(q + 1, dtype=np.float64)
        for i in range(q + 1):
            if poly[i] == 0.0:
                continue
            for j in range(q + 1 - i):
                nxt[i + j] += poly[i] * fac[j]
        poly = nxt
    return factorial(2 * q) * poly[q]


# ---------------------------------------------------------------------------
# 1. Layer 1 AST and certificate integration
# ---------------------------------------------------------------------------
def test_zero_float_ast_and_certificates():
    ast_tuple = vzf.ast_zero_float_audit(Path(vzf.__file__).resolve())
    assert ast_tuple == (0, 0, 0)
    assert vzf.cert_C01_counterexamples_LC_and_LV()["status"] == "PASS"
    assert vzf.cert_C02_robin_hood_transfer_s_order()["status"] == "PASS"
    assert vzf.cert_C03_log_convex_phase_transition_and_exp()["status"] == "PASS"
    assert vzf.cert_C04_rademacher_sharp_2q_minus_2()["status"] == "PASS"
    assert vzf.cert_C05_p6_simplex_range_and_lazy_p8_phase_transition()["status"] == "PASS"


# ---------------------------------------------------------------------------
# 2. Theorem 1: Necessary-and-sufficient kurtosis criterion & counterexamples
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("q", [3, 4, 5])
def test_thm1_zero_kurtosis_lc_and_lv_collapse(q):
    """Adversarial negative control: unqualified Chavez-Sheng Conjecture 5.1 FAILS when r_2 = r_1^2."""
    rlc = vzf.r_lazy_rad(Fraction(1, 3), q)
    rlv = vzf.r_xlv(q)
    # Check both are valid log-concave / log-convex sequences with r_2 = r_1^2 and r_3 != r_1^3
    for k in range(1, q):
        assert rlc[k] ** 2 >= rlc[k - 1] * rlc[k + 1]
        assert rlv[k] ** 2 <= rlv[k - 1] * rlv[k + 1]
    assert rlc[2] == rlc[1] ** 2 and rlv[2] == rlv[1] ** 2

    # For ANY proposed positive constant eps > 0, sufficiently large n violates l2^2 stability!
    ratios_lc = []
    ratios_lv = []
    for n in [4, 10, 40]:
        un = np.full(n, 1.0 / n)
        un1 = np.full(n, 1.0 / (n - 1))
        un1[0] = 0.0
        d2 = 1.0 / (n * (n - 1))
        ratios_lc.append((Fq_float(rlc, un, q) - Fq_float(rlc, un1, q)) / d2)
        ratios_lv.append((Fq_float(rlv, un1, q) - Fq_float(rlv, un, q)) / d2)
    # Must decay as O(1/n): ratio at n=40 must be less than 1/3 of ratio at n=10
    assert ratios_lc[2] < ratios_lc[1] / 3.0
    assert ratios_lv[2] < ratios_lv[1] / 3.0


@pytest.mark.parametrize("q", [3, 4])
def test_thm1_repaired_s3_stability_holds(q):
    """Positive control: replacing sum(x_k - 1/n)^2 by sum(x_k^3 - 1/n^2) restores n-uniform stability."""
    rlc = vzf.r_lazy_rad(Fraction(1, 3), q)
    rlv = vzf.r_xlv(q)
    rng = np.random.default_rng(100 + q)
    for n in [3, 6, 12]:
        un = np.full(n, 1.0 / n)
        flc_u = Fq_float(rlc, un, q)
        flv_u = Fq_float(rlv, un, q)
        for _ in range(40):
            x = rng.dirichlet(np.ones(n) * rng.choice([0.2, 1.0, 4.0]))
            d3 = float(np.sum(x ** 3) - 1.0 / (n ** 2))
            if d3 < 1e-12:
                continue
            assert (flc_u - Fq_float(rlc, x, q)) / d3 > 1.0
            assert (Fq_float(rlv, x, q) - flv_u) / d3 > 1.0


# ---------------------------------------------------------------------------
# 3. Theorem 2: Log-convex phase transition at rho_c = 2, h_q, Exp(1), signed Exp
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("p_val", [Fraction(1, 3), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)])
@pytest.mark.parametrize("q", [2, 3, 4, 5])
def test_thm2_log_convex_universal_bound_and_sharpness(p_val, q):
    rho = Fraction(1) / p_val
    r = vzf.r_gauss_mix(p_val, q)
    h_inf = float(Fraction(factorial(2 * q), 2 * factorial(q - 2)) * (r[1] ** (q - 2)) * (r[2] - r[1] ** 2))
    c_star = min(1.0, (float(rho) / 2.0) ** (q - 2)) * h_inf

    rng = np.random.default_rng(200 + q)
    for n in [2, 4, 8]:
        u = np.full(n, 1.0 / n)
        fu = Fq_float(r, u, q)
        for _ in range(30):
            x = rng.dirichlet(np.ones(n) * rng.choice([0.2, 1.0, 4.0]))
            d2 = float(np.sum((x - u) ** 2))
            if d2 < 1e-12:
                continue
            assert (Fq_float(r, x, q) - fu) / d2 >= c_star * (1.0 - 1e-9)

    # Adversarial sharpness control: pushing constant up by +1% FAILS!
    c_too_big = c_star * 1.01
    if p_val > Fraction(1, 2) and q >= 3:
        # Attained locally at n = 2
        eps = 1e-4
        x_adv = np.array([0.5 + eps, 0.5 - eps])
        u2 = np.array([0.5, 0.5])
        ratio = (Fq_float(r, x_adv, q) - Fq_float(r, u2, q)) / (2.0 * eps * eps)
        assert ratio < c_too_big
    elif p_val <= Fraction(1, 2) and q >= 3:
        # Attained asymptotically on u_{n-1} as n -> inf (check large n via exact polynomial or direct)
        # For n = 200 and Bernoulli-Gaussian X_p at q=3:
        if q == 3:
            n_big = 200
            # Direct exact closed-form for q=3: H_{6,inf} + kappa_6 * (2n-1)/(n(n-1))
            k4 = 12.0 * float(r[2] - r[1] ** 2)
            k6 = 120.0 * float(r[3] - 3 * r[1] * r[2] + 2 * (r[1] ** 3))
            ratio_big = 15.0 * k4 + k6 * (2 * n_big - 1) / (n_big * (n_big - 1))
            # For sufficiently large n, ratio_big approaches H_{6,inf}
            n_huge = 20000
            ratio_huge = 15.0 * k4 + k6 * (2 * n_huge - 1) / (n_huge * (n_huge - 1))
            assert ratio_huge < c_too_big


def test_thm2_signed_exp_p4_sharpness_and_negative_control():
    """Verify 24 h_4(a) - 3 >= (10/3) sum a_k^4 and show 10/3 cannot be improved."""
    rng = np.random.default_rng(303)
    for n in [2, 5, 12]:
        for _ in range(200):
            a = rng.normal(0.0, 1.0, n)
            a /= np.linalg.norm(a)
            p1 = float(np.sum(a))
            p3 = float(np.sum(a ** 3))
            p4 = float(np.sum(a ** 4))
            val = p1 ** 4 + 6.0 * p1 ** 2 + 8.0 * p1 * p3 + 6.0 * p4
            assert val >= (10.0 / 3.0) * p4 - 1e-12

    # Adversarial construction approaching 10/3: k equal coords -sqrt((1-eps)/k) + m tiny positive coords +sqrt(eps/m)
    # achieving Cauchy-Schwarz equality |p_3| ~ sqrt(p_4) and p_1 ~ (2/3) sqrt(p_4)!
    k = 400
    m = 2_000_000
    # Choose eps so m*sqrt(eps/m) - sqrt(k*(1-eps)) = 2/(3*sqrt(k))
    # Approximate eps = (sqrt(k) + 2/(3*sqrt(k)))^2 / m, then solve exactly for eps:
    target_p1 = 2.0 / (3.0 * np.sqrt(k))
    # Exact 1D solve via 10 Newton steps for sqrt(m*eps) - sqrt(k*(1-eps)) = target_p1
    eps = ((np.sqrt(k) + target_p1) ** 2) / m
    for _ in range(10):
        f = np.sqrt(m * eps) - np.sqrt(k * (1.0 - eps)) - target_p1
        df = 0.5 * np.sqrt(m / eps) + 0.5 * np.sqrt(k / (1.0 - eps))
        eps -= f / df
    a = np.concatenate([np.full(k, -np.sqrt((1.0 - eps) / k)), np.full(m, np.sqrt(eps / m))])
    assert abs(np.sum(a ** 2) - 1.0) < 1e-12
    p1 = float(np.sum(a))
    p3 = float(np.sum(a ** 3))
    p4 = float(np.sum(a ** 4))
    ratio = (p1 ** 4 + 6.0 * p1 ** 2 + 8.0 * p1 * p3 + 6.0 * p4) / p4
    assert (10.0 / 3.0) <= ratio < (10.0 / 3.0) + 2e-3


# ---------------------------------------------------------------------------
# 4. Theorem 3: Exact sharp Rademacher constant C*_{2q}(eps) = 2^q - 2
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("q", [2, 3, 4, 5, 6])
def test_thm3_rademacher_sharp_constant_and_negative_control(q):
    r = vzf.r_rademacher(q)
    c_star = float(2 ** q - 2)
    rng = np.random.default_rng(400 + q)
    for n in [2, 3, 5, 10]:
        u = np.full(n, 1.0 / n)
        fu = Fq_float(r, u, q)
        for _ in range(40):
            x = rng.dirichlet(np.ones(n) * rng.choice([0.1, 0.5, 2.0]))
            d2 = float(np.sum((x - u) ** 2))
            if d2 < 1e-12:
                continue
            assert (fu - Fq_float(r, x, q)) / d2 >= c_star - 1e-9

    # Adversarial negative control: any constant > 2^q - 2 fails at n = 2, x = (1, 0)!
    u2 = np.array([0.5, 0.5])
    e1 = np.array([1.0, 0.0])
    exact_n2 = (Fq_float(r, u2, q) - Fq_float(r, e1, q)) / 0.5
    assert abs(exact_n2 - c_star) < 1e-10
    assert exact_n2 < c_star + 1e-6


# ---------------------------------------------------------------------------
# 5. Theorem 4 & Theorem 5: p = 6 exact range & LazyRad p = 6, 8 phase transition
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("n", [2, 3, 4, 7, 15])
def test_thm4_simplex_cubic_quadratic_range_and_extremality(n):
    lb = (2 * n - 1) / (n * (n - 1))
    ub = 1.0 + 1.0 / n
    rng = np.random.default_rng(500 + n)
    for _ in range(300):
        x = rng.dirichlet(np.ones(n) * rng.choice([0.05, 0.3, 1.0, 5.0]))
        d2 = float(np.sum(x ** 2) - 1.0 / n)
        if d2 < 1e-6:
            continue
        rat = float(np.sum(x ** 3) - 1.0 / (n * n)) / d2
        assert lb - 1e-9 <= rat <= ub + 1e-9

    # Negative control: violating nonnegativity x_k >= 0 breaks BOTH bounds!
    if n >= 3:
        x_neg = np.array([-2.0, 1.5, 1.5] + [0.0] * (n - 3))
        rat_neg = float(np.sum(x_neg ** 3) - 1.0 / (n * n)) / float(np.sum(x_neg ** 2) - 1.0 / n)
        assert rat_neg < lb


@pytest.mark.parametrize("p_val", [0.34, 0.37, 0.3798937567, 0.4207825128, 0.6, 1.0])
def test_thm5_lazy_rad_p6_and_p8_exact_phase_transition(p_val):
    for q in [3, 4]:
        r = [1.0] + [factorial(k) / (factorial(2 * k) * (p_val ** (k - 1))) for k in range(1, q + 1)]
        v2 = (p_val ** (1 - q)) * ((2 ** q - 2 ** (2 - q)) * p_val - (2 - 2 ** (2 - q)))
        hinf = factorial(2 * q) / (2 ** (q + 1) * factorial(q - 2)) * (3.0 * p_val - 1.0) / (3.0 * p_val)
        c_star = min(v2, hinf)
        rng = np.random.default_rng(600 + q)
        for n in [2, 3, 5, 10]:
            u = np.full(n, 1.0 / n)
            fu = Fq_float(r, u, q)
            for _ in range(40):
                x = rng.dirichlet(np.ones(n) * rng.choice([0.1, 0.5, 2.0]))
                d2 = float(np.sum((x - u) ** 2))
                if d2 < 1e-12:
                    continue
                assert (fu - Fq_float(r, x, q)) / d2 >= c_star * (1.0 - 1e-9)

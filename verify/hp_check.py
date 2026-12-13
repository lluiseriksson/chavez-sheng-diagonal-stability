#!/usr/bin/env python3
"""Layer 2: 50-digit mpmath high-precision verification for all five theorems."""

import sys
import mpmath as mp

mp.mp.dps = 55


def Fq_mp(r, x, q):
    poly = [mp.mpf(0)] * (q + 1)
    poly[0] = mp.mpf(1)
    g = [r[j] / mp.factorial(j) for j in range(q + 1)]
    for xk in x:
        if xk == 0:
            continue
        fac = [g[j] * (xk ** j) for j in range(q + 1)]
        nxt = [mp.mpf(0)] * (q + 1)
        for i in range(q + 1):
            if poly[i] == 0:
                continue
            for j in range(q + 1 - i):
                nxt[i + j] += poly[i] * fac[j]
        poly = nxt
    return poly[q] * mp.factorial(2 * q)


def main() -> int:
    # 1. Exact 50-digit critical thresholds p_c(6), p_c(8), p_*(10)
    p_c6 = (mp.mpf(15) + mp.sqrt(105)) / mp.mpf(60)
    assert abs(30 * p_c6 ** 2 - 15 * p_c6 + 1) < mp.mpf("1e-50")
    u_c8 = mp.findroot(lambda u: u ** 3 - 9 * u ** 2 - 120 * u + 360, mp.mpf("2.6323"))
    p_c8 = mp.mpf(1) / u_c8
    assert abs(u_c8 ** 3 - 9 * u_c8 ** 2 - 120 * u_c8 + 360) < mp.mpf("1e-50")

    # Crossing p_*(10): V_{10,2}(X_p) = H_{10,inf}(X_p)
    def V2_lazy(q, p):
        return (p ** (1 - q)) * ((mp.mpf(2) ** q - mp.mpf(2) ** (2 - q)) * p - (2 - mp.mpf(2) ** (2 - q)))

    def Hinf_lazy(q, p):
        return mp.factorial(2 * q) / (mp.mpf(2) ** (q + 1) * mp.factorial(q - 2)) * (3 * p - 1) / (3 * p)

    p_s10 = mp.findroot(lambda p: V2_lazy(5, p) - Hinf_lazy(5, p), mp.mpf("0.3556"))
    assert abs(V2_lazy(5, p_s10) - Hinf_lazy(5, p_s10)) < mp.mpf("1e-48")
    assert abs(V2_lazy(3, p_c6) - Hinf_lazy(3, p_c6)) < mp.mpf("1e-50")
    assert abs(V2_lazy(4, p_c8) - Hinf_lazy(4, p_c8)) < mp.mpf("1e-48")

    # 2. High-precision check of Theorem 1: X_LC and X_LV zero-kurtosis collapse and s=3 stability
    r_lc = [mp.mpf(1)] + [mp.factorial(k) * (mp.mpf(3) ** (k - 1)) / mp.factorial(2 * k) for k in range(1, 7)]
    r_lv = [mp.mpf(1)] + [
        mp.mpf(4) / 5 * mp.factorial(k) / mp.factorial(2 * k) * (mp.mpf("0.9") ** k)
        + mp.mpf(1) / 5 * mp.factorial(k) * (mp.mpf("0.7") ** k)
        for k in range(1, 7)
    ]
    for k in range(1, 6):
        assert r_lc[k] ** 2 >= r_lc[k - 1] * r_lc[k + 1] - mp.mpf("1e-50")
        assert r_lv[k] ** 2 <= r_lv[k - 1] * r_lv[k + 1] + mp.mpf("1e-50")
    # Check asymptotic O(1/n) collapse at n = 50 for q = 3
    n = 50
    un = [mp.mpf(1) / n] * n
    un1 = [mp.mpf(0)] + [mp.mpf(1) / (n - 1)] * (n - 1)
    d2 = mp.mpf(1) / (n * (n - 1))
    d3 = mp.mpf(1) / ((n - 1) ** 2) - mp.mpf(1) / (n ** 2)
    rat_lc_d3 = (Fq_mp(r_lc, un, 3) - Fq_mp(r_lc, un1, 3)) / d3
    rat_lv_d3 = (Fq_mp(r_lv, un1, 3) - Fq_mp(r_lv, un, 3)) / d3
    assert abs(rat_lc_d3 - mp.mpf(6)) < mp.mpf("1e-45")
    assert abs(rat_lv_d3 - mp.mpf(43719) / mp.mpf(1250)) < mp.mpf("1e-45")

    # 3. High-precision check of Theorem 2: Bernoulli-Gaussian scale mixtures across rho_c = 2
    for p_str in ["0.25", "0.5", "0.75", "0.95"]:
        p = mp.mpf(p_str)
        rho = mp.mpf(1) / p
        r = [mp.mpf(1)] + [mp.mpf(1) / ((mp.mpf(2) ** k) * (p ** (k - 1))) for k in range(1, 6)]
        for q in [2, 3, 4, 5]:
            h_inf = mp.factorial(2 * q) / (2 * mp.factorial(q - 2)) * (r[1] ** (q - 2)) * (r[2] - r[1] ** 2)
            expected_c = min(mp.mpf(1), (rho / 2) ** (q - 2)) * h_inf
            # Check local n=2 Hessian numerically at h = 1e-18
            h = mp.mpf("1e-18")
            loc2 = (Fq_mp(r, [mp.mpf("0.5") + h, mp.mpf("0.5") - h], q) - Fq_mp(r, [mp.mpf("0.5"), mp.mpf("0.5")], q)) / (2 * h * h)
            exact_h2 = ((rho / 2) ** (q - 2)) * h_inf
            assert abs(loc2 - exact_h2) / exact_h2 < mp.mpf("1e-15")
            if p >= mp.mpf("0.5"):
                assert abs(exact_h2 - expected_c) < mp.mpf("1e-45")

    # 4. High-precision check of Theorem 3: Rademacher C*_{2q}(eps) = 2^q - 2 vs Jakimiuk 2025
    r_rad = [mp.factorial(k) / mp.factorial(2 * k) for k in range(11)]
    for q in range(2, 11):
        v2 = 2 * (Fq_mp(r_rad, [mp.mpf("0.5"), mp.mpf("0.5")], q) - mp.mpf(1))
        assert abs(v2 - (mp.mpf(2) ** q - 2)) < mp.mpf("1e-45")
        # Check n = 10 ratio at vertex e1 and facet u_9 strictly exceeds 2^q - 2 for q >= 3
        u10 = [mp.mpf("0.1")] * 10
        f10 = Fq_mp(r_rad, u10, q)
        e1_rat = (f10 - mp.mpf(1)) / mp.mpf("0.9")
        if q == 2:
            assert abs(e1_rat - 2) < mp.mpf("1e-45")
        else:
            assert e1_rat > mp.mpf(2) ** q - 2

    # 5. High-precision check of Theorem 5: LazyRad p = 8 exact phase transition at u_c8
    for u_val in [mp.mpf("1.5"), mp.mpf("2.2"), u_c8, mp.mpf("2.8"), mp.mpf("2.99")]:
        p_val = mp.mpf(1) / u_val
        r = [mp.mpf(1)] + [mp.factorial(k) / (mp.factorial(2 * k) * (p_val ** (k - 1))) for k in range(1, 5)]
        target = min(V2_lazy(4, p_val), Hinf_lazy(4, p_val))
        # Check all pairs 1 <= k < n <= 12
        ms = [Fq_mp(r, [mp.mpf(1) / k] * k, 4) for k in range(1, 13)]
        for n_i in range(2, 13):
            for k_i in range(1, n_i):
                slope = (ms[n_i - 1] - ms[k_i - 1]) / (mp.mpf(1) / k_i - mp.mpf(1) / n_i)
                assert slope >= target - mp.mpf("1e-45")

    print(f"p_c(6)  = {mp.nstr(p_c6, 35)}")
    print(f"u_c(8)  = {mp.nstr(u_c8, 35)}")
    print(f"p_c(8)  = {mp.nstr(p_c8, 35)}")
    print(f"p_*(10) = {mp.nstr(p_s10, 35)}")
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

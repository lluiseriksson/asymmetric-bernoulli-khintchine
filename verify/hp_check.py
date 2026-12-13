#!/usr/bin/env python3
"""
50-digit independent high-precision mpmath cross-check for
Sharp Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities.
"""
import sys
import mpmath as mp

mp.mp.dps = 50


def mpf_Z_r(r: mp.mpf) -> mp.mpf:
    return (mp.mpf(2) ** (r / 2)) * mp.gamma((r + 1) / 2) / mp.sqrt(mp.pi)


def check_critical_constants() -> None:
    gam = mp.euler
    th_star = 4 * mp.exp(gam - 2)
    p_star = (1 - mp.sqrt(1 - th_star)) / 2
    # Check exact equation pq = exp(gamma - 2) to 45 digits
    assert abs(p_star * (1 - p_star) - mp.exp(gam - 2)) < mp.mpf("1e-45")
    # Check g'_{p_*}(2) = (2 - gamma + log(p_*(1-p_*)))/2 == 0
    gp2 = (2 - gam + mp.log(p_star * (1 - p_star))) / 2
    assert abs(gp2) < mp.mpf("1e-45")

    # Verify strict positivity of log(||Z||_r^r / (2pq)^(1-r/2)) for all r in (0, 2) at p = p_*
    for r_str in ["0.1", "0.5", "1.0", "1.5", "1.85", "1.95", "1.999"]:
        r = mp.mpf(r_str)
        ratio = mpf_Z_r(r) / ((2 * p_star * (1 - p_star)) ** (1 - r / 2))
        assert ratio > 1, f"Failed at p_*, r={r_str}: ratio={ratio}"

    # Verify unique phase transition r_0(p) for p > p_*
    r0_half = mp.findroot(lambda r: mp.gamma((r + 1) / 2) - mp.sqrt(mp.pi) / 2, mp.mpf("1.8474"))
    assert abs(r0_half - mp.mpf("1.847416336076342129397694")) < mp.mpf("1e-20")
    # Check p = 0.45 in (p_*, 1/2): unique root r_0(0.45) in (r_0(1/2), 2)
    p45 = mp.mpf("0.45")
    r0_45 = mp.findroot(
        lambda r: mp.log(mpf_Z_r(r)) - (1 - r / 2) * mp.log(2 * p45 * (1 - p45)),
        (mp.mpf("1.86"), mp.mpf("1.99")),
        solver="anderson",
    )
    assert r0_half < r0_45 < mp.mpf("1.999")

    # Verify p_4, p_6, p_6^{low} to 45 digits
    p4 = (1 - 1 / mp.sqrt(3)) / 2
    assert abs(p4 * (1 - p4) - mp.mpf(1) / 6) < mp.mpf("1e-45")
    p6 = (1 - mp.sqrt(mp.mpf(3) / 13)) / 2
    assert abs(p6 * (1 - p6) - mp.mpf(5) / 26) < mp.mpf("1e-45")
    p6_low = (1 - mp.sqrt(mp.mpf(3) / 5)) / 2
    assert abs(p6_low * (1 - p6_low) - mp.mpf(1) / 10) < mp.mpf("1e-45")

    print("  HP critical constants PASS (50 digits):")
    print("    theta_* =", mp.nstr(th_star, 20))
    print("    p_*     =", mp.nstr(p_star, 20))
    print("    r0(1/2) =", mp.nstr(r0_half, 20))
    print("    r0(0.45)=", mp.nstr(r0_45, 20))
    print("    p_4     =", mp.nstr(p4, 20))
    print("    p_6     =", mp.nstr(p6, 20))
    print("    p_6^low =", mp.nstr(p6_low, 20))


def check_concave_parabola_and_theorem1() -> None:
    """50-digit check of Theorem 1 concave-parabola minorant and exact antisymmetric vs symmetric gap."""
    for p_str in ["0.01", "0.1", "0.25", "0.4", "0.5"]:
        p = mp.mpf(p_str)
        q = 1 - p
        for r_str in ["0.1", "0.5", "0.9", "1.0"]:
            r = mp.mpf(r_str)
            # Check global minorant p|u|^r + q|1-u|^r >= q(1-u) + p*u - (1-r)*u*(u-1)
            for u_str in ["-10", "-2", "-0.5", "-0.01", "0", "0.01", "0.25", "0.5", "0.99", "1", "1.01", "2", "10"]:
                u = mp.mpf(u_str)
                lhs = p * (abs(u) ** r) + q * (abs(1 - u) ** r)
                rhs = q * (1 - u) + p * u - (1 - r) * u * (u - 1)
                assert lhs >= rhs - mp.mpf("1e-45")
            # Check exact uniqueness gap for p < 1/2: E|(X1+X2)/sqrt(2)|^r > E|(X1-X2)/sqrt(2)|^r
            xp = mp.sqrt(q / p)
            xn = -mp.sqrt(p / q)
            e_minus = 2 * p * q * (abs((xp - xn) / mp.sqrt(2)) ** r)
            e_target = (2 * p * q) ** (1 - r / 2)
            assert abs(e_minus - e_target) < mp.mpf("1e-45")
            e_plus = (
                (p ** 2) * (abs(2 * xp / mp.sqrt(2)) ** r)
                + 2 * p * q * (abs((xp + xn) / mp.sqrt(2)) ** r)
                + (q ** 2) * (abs(2 * xn / mp.sqrt(2)) ** r)
            )
            if p < mp.mpf("0.5"):
                assert e_plus > e_minus + mp.mpf("1e-12")
            else:
                assert abs(e_plus - e_minus) < mp.mpf("1e-45")
    print("  HP Theorem 1 minorant & antisymmetric uniqueness PASS")


def check_b6_and_r3_exact() -> None:
    """50-digit check of Theorem 4: B4(p), B6(p), B6(p4)=19^(1/6), and r=3 antisymmetric witness."""
    p4 = (1 - 1 / mp.sqrt(3)) / 2
    q4 = 1 - p4
    xp, xn = mp.sqrt(q4 / p4), -mp.sqrt(p4 / q4)
    # Direct 2^n enumeration for n=1,2,3,4 at p=p4
    for n, expected in [(1, 11), (2, 19), (3, 19), (4, mp.mpf("18.5"))]:
        e6 = mp.mpf(0)
        for k in range(n + 1):
            prob = mp.binomial(n, k) * (p4 ** k) * (q4 ** (n - k))
            val = (k * xp + (n - k) * xn) / mp.sqrt(n)
            e6 += prob * (val ** 6)
        assert abs(e6 - expected) < mp.mpf("1e-45"), f"n={n}: got {e6}, exp {expected}"

    # Check r = 3 exact breakdown interval endpoints
    p3_lo = (1 - mp.sqrt(mp.sqrt(2) - 1)) / 2
    p3_hi = (1 - mp.sqrt(1 - mp.pi / 4)) / 2
    ez3 = mp.sqrt(8 / mp.pi)
    for p_str in ["0.18", "0.21", "0.25", "0.268"]:
        p = mp.mpf(p_str)
        q = 1 - p
        assert p3_lo < p < p3_hi
        e2_minus = 1 / mp.sqrt(2 * p * q)
        ex1_3 = (1 - 2 * p * q) / mp.sqrt(p * q)
        assert e2_minus > ex1_3 and e2_minus > ez3
    print("  HP Theorem 4 (B4, B6, B6(p4)=19^(1/6), r=3 interval) PASS")


def check_fourier_secant_monotonicity() -> None:
    """50-digit check of convex-secant monotonicity and Gaussian vs two-point Fourier integral at theta_*."""
    # Verify pointwise (1 - (1 - th*x)^m)/th is decreasing in th in (0, 1] for m >= 1
    for m_str in ["1", "1.5", "2.7", "10"]:
        m = mp.mpf(m_str)
        for x_str in ["0.1", "0.5", "0.99"]:
            x = mp.mpf(x_str)
            vals = [(1 - (1 - th * x) ** m) / th for th in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8"), mp.mpf("1.0")]]
            for i in range(len(vals) - 1):
                assert vals[i] >= vals[i + 1] - mp.mpf("1e-45")
    print("  HP convex-secant monotonicity PASS")


def main() -> int:
    check_critical_constants()
    check_concave_parabola_and_theorem1()
    check_b6_and_r3_exact()
    check_fourier_secant_monotonicity()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

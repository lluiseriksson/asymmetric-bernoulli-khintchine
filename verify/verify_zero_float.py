#!/usr/bin/env python3
"""
Zero-float exact-Q and FLINT-Arb outward-rounded interval certificate verifier
for Sharp Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities.

AST zero-float audit target: (float_literals, float_calls, float_imports) == (0, 0, 0).
"""
from fractions import Fraction
import sys
from flint import arb, ctx

ctx.dps = 50


def q_to_arb(q: Fraction) -> arb:
    """Convert an exact rational Fraction to a certified FLINT arb enclosure."""
    return arb(q.numerator) / arb(q.denominator)


def iv_from_q(lo: Fraction, hi: Fraction) -> arb:
    """Return a certified arb ball strictly containing [lo, hi]."""
    assert lo <= hi
    return q_to_arb(lo).union(q_to_arb(hi))


def iv_from_arb(a: arb, b: arb) -> arb:
    """Return a certified arb ball containing both a and b."""
    return a.union(b)


def arb_lower_positive(x: arb) -> bool:
    """Certified check that every real number in the arb ball x is > 0."""
    return bool(x > arb(0))


def arb_upper_less_than(x: arb, bound: arb) -> bool:
    """Certified check that every real number in the arb ball x is < bound."""
    return bool(x < bound)


def compute_cauchy_coeffs(M: int) -> list[Fraction]:
    """
    Exact rational coefficients c_n = (1/n!) * int_0^1 t*(t+1)*...*(t+n-1) dt
    for n = 0..M (with c_0 = 1), satisfying w(u) = u / ((1-u)*(-log(1-u))) = sum_{n>=0} c_n u^n
    and 0 < c_n <= 1 for all n >= 0.
    """
    cs = [Fraction(1, 1)]
    poly = [Fraction(1, 1)]
    fact = 1
    for n in range(1, M + 1):
        new_poly = [Fraction(0, 1)] * (len(poly) + 1)
        for i, c in enumerate(poly):
            new_poly[i] += c * (n - 1)
            new_poly[i + 1] += c
        poly = new_poly
        fact *= n
        val = sum(c / Fraction(i + 1, 1) for i, c in enumerate(poly)) / Fraction(fact, 1)
        assert Fraction(0, 1) < val <= Fraction(1, 1)
        cs.append(val)
    return cs


def cert_1_exact_algebraic_identities() -> dict:
    """
    Certificate C1 (Exact-Q):
    - Theorem 4: exact L4-L2 cumulant transition at pq = 1/6, exact L6-L2 Gaussian boundary at pq = 5/26,
      exact S2(u) - EX6(u) = -(u - 10)*(3*u - 10)/4, exact B6(p4) = 19^(1/6) SOS polynomials P_k2 and P_k1.
    """
    for num, den in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 10), (2, 7), (3, 11)]:
        p = Fraction(num, den)
        q = Fraction(1, 1) - p
        pq = p * q
        u = Fraction(1, 1) / pq
        ex4 = p * (q / p) ** 2 + q * (p / q) ** 2
        assert ex4 == u - Fraction(3, 1)
        k3sq = (q - p) ** 2 / pq
        assert k3sq == u - Fraction(4, 1)
        ex6 = p * (q / p) ** 3 + q * (p / q) ** 3
        assert ex6 == u ** 2 - Fraction(5, 1) * u + Fraction(5, 1)
        c4 = Fraction(15, 1) * (u - Fraction(6, 1))
        c32 = Fraction(10, 1) * (u - Fraction(4, 1))
        c6 = u ** 2 - Fraction(30, 1) * u + Fraction(120, 1)
        assert Fraction(15, 1) + c4 + c32 + c6 == ex6
        s2_direct = (
            Fraction(8, 1) * (q ** 3) / p
            + Fraction(2, 1) * pq * ((q - p) ** 6) / (Fraction(8, 1) * (pq ** 3))
            + Fraction(8, 1) * (p ** 3) / q
        )
        s2_formula = Fraction(15, 1) + c4 / Fraction(2, 1) + c32 / Fraction(2, 1) + c6 / Fraction(4, 1)
        assert s2_direct == s2_formula
        assert s2_formula == (u ** 2) / Fraction(4, 1) + Fraction(5, 1) * u - Fraction(20, 1)
        assert s2_formula - ex6 == -(u - Fraction(10, 1)) * (Fraction(3, 1) * u - Fraction(10, 1)) / Fraction(4, 1)

    u6 = Fraction(26, 5)
    assert Fraction(15, 1) * (u6 - Fraction(6, 1)) + Fraction(10, 1) * (u6 - Fraction(4, 1)) == Fraction(0, 1)
    assert u6 ** 2 - Fraction(5, 1) * u6 + Fraction(5, 1) == Fraction(151, 25) < Fraction(15, 1)

    u4 = Fraction(6, 1)
    assert Fraction(15, 1) * (u4 - Fraction(6, 1)) == Fraction(0, 1)
    assert Fraction(10, 1) * (u4 - Fraction(4, 1)) == Fraction(20, 1)
    assert u4 ** 2 - Fraction(30, 1) * u4 + Fraction(120, 1) == Fraction(-24, 1)
    assert u4 ** 2 - Fraction(5, 1) * u4 + Fraction(5, 1) == Fraction(11, 1)
    assert (u4 ** 2) / Fraction(4, 1) + Fraction(5, 1) * u4 - Fraction(20, 1) == Fraction(19, 1)

    for m in [1, 2, 3, 4, 7, 15]:
        for num in range(1, 20):
            r_u = Fraction(num, 20)
            pk2 = (
                (Fraction(2, 1) + m * r_u ** 2) ** 3
                - Fraction(5, 1) * (Fraction(2, 1) + m * r_u ** 3) ** 2
                + Fraction(6, 1) * (Fraction(2, 1) + m * r_u ** 6)
            )
            pk2_fact = m * (r_u ** 2) * (
                Fraction((m - 2) * (m - 3), 1) * (r_u ** 4)
                + Fraction(6 * m, 1) * (r_u ** 2)
                - Fraction(20, 1) * r_u
                + Fraction(12, 1)
            )
            assert pk2 == pk2_fact
            assert pk2 > Fraction(0, 1)

            pk1 = (
                (Fraction(1, 1) + m * r_u ** 2) ** 3
                - Fraction(5, 1) * (Fraction(1, 1) + m * r_u ** 3) ** 2
                + Fraction(6, 1) * (Fraction(1, 1) + m * r_u ** 6)
            )
            pk1_sos = (
                Fraction(m * (m - 2) * (m - 3), 1) * (r_u ** 6)
                + Fraction(1, 3) * (Fraction(3 * m, 1) * (r_u ** 2) - Fraction(5, 1) * r_u) ** 2
                + Fraction(9 * m - 25, 3) * (r_u ** 2)
                + Fraction(2, 1)
            )
            assert pk1 == pk1_sos
            assert pk1 > Fraction(0, 1)

    return {"C1_status": "PASS", "u_p4": "6", "u_p6": "26/5", "u_p6_low": "10", "B6_p4_pow6": "19"}


def cert_2_critical_constants() -> dict:
    """
    Certificate C2 (FLINT-Arb):
    Exact certified enclosures for theta_* = 4*exp(gamma - 2), p_*, p_4, p_6, p_6^{low}, and r_0(1/2).
    """
    gam = arb.const_euler()
    th_star = arb(4) * (gam - arb(2)).exp()
    assert arb_lower_positive(th_star - q_to_arb(Fraction(96, 100)))
    assert arb_upper_less_than(th_star, q_to_arb(Fraction(97, 100)))

    p_star = (arb(1) - (arb(1) - th_star).sqrt()) / arb(2)
    assert arb_lower_positive(p_star - q_to_arb(Fraction(405352, 1000000)))
    assert arb_upper_less_than(p_star, q_to_arb(Fraction(405353, 1000000)))

    p_4 = (arb(1) - arb(1) / arb(3).sqrt()) / arb(2)
    assert arb_lower_positive(p_4 - q_to_arb(Fraction(211324, 1000000)))
    assert arb_upper_less_than(p_4, q_to_arb(Fraction(211325, 1000000)))

    p_6 = (arb(1) - (arb(3) / arb(13)).sqrt()) / arb(2)
    assert arb_lower_positive(p_6 - q_to_arb(Fraction(259807, 1000000)))
    assert arb_upper_less_than(p_6, q_to_arb(Fraction(259808, 1000000)))

    p_6_low = (arb(1) - (arb(3) / arb(5)).sqrt()) / arb(2)
    assert arb_lower_positive(p_6_low - q_to_arb(Fraction(112701, 1000000)))
    assert arb_upper_less_than(p_6_low, q_to_arb(Fraction(112702, 1000000)))

    pi = arb.pi()
    half_sqrt_pi = pi.sqrt() / arb(2)
    r_lo = q_to_arb(Fraction(1847416, 1000000))
    r_hi = q_to_arb(Fraction(1847417, 1000000))
    val_lo = ((r_lo + arb(1)) / arb(2)).gamma() - half_sqrt_pi
    val_hi = ((r_hi + arb(1)) / arb(2)).gamma() - half_sqrt_pi
    assert arb_lower_positive(val_lo)
    assert arb_lower_positive(-val_hi)
    assert Fraction(1847416, 1000000) > Fraction(184, 100)

    return {
        "C2_status": "PASS",
        "theta_star": th_star.str(15),
        "p_star": p_star.str(15),
        "p_4": p_4.str(15),
        "p_6": p_6.str(15),
        "p_6_low": p_6_low.str(15),
        "r0_half_bracket": "[1.847416, 1.847417]",
    }


def eval_Sr_and_derivs(r_iv: arb, a_iv: arb, K: int) -> tuple[arb, arb, arb]:
    """Certified FLINT-Arb enclosures for S_r(a), (1/r) S_r'(a), (1/(r(r+1))) S_r''(a) with rigorous tails."""
    pi = arb.pi()
    s0 = arb(0)
    s1 = arb(0)
    s2 = arb(0)
    rp1 = r_iv + arb(1)
    rp2 = r_iv + arb(2)
    for k in range(1, K + 1):
        kp = arb(k) * pi
        xm = kp - a_iv
        xp = kp + a_iv
        assert arb_lower_positive(xm)
        s0 += xm ** (-r_iv) - xp ** (-r_iv)
        s1 += xm ** (-rp1) + xp ** (-rp1)
        s2 += xm ** (-rp2) - xp ** (-rp2)

    km = arb(K) - arb(1) / arb(2)
    t0_ub = arb(2) * a_iv / (pi ** rp1) * (km ** (-r_iv))
    t1_ub = arb(2) / (r_iv * (pi ** rp1)) * (km ** (-r_iv))
    t2_ub = arb(2) * a_iv / (pi ** (r_iv + arb(3))) * (km ** (-rp2))

    s0 += iv_from_arb(arb(0), t0_ub)
    s1 += iv_from_arb(arb(0), t1_ub)
    s2 += iv_from_arb(arb(0), t2_ub)
    return s0, s1, s2


def eval_fA_prime(r_iv: arb, a_iv: arb, K: int) -> arb:
    """Certified FLINT-Arb enclosure for f_A'(r, a)."""
    s0, s1_div_r, s2_div_rrp1 = eval_Sr_and_derivs(r_iv, a_iv, K)
    s1 = r_iv * s1_div_r
    s2 = r_iv * (r_iv + arb(1)) * s2_div_rrp1

    N = s1_div_r + s0 / a_iv
    # Since S_r(a)/a has strictly positive even Taylor coefficients, d/da(S_r(a)/a) > 0;
    # thus Np > s2 / r_iv with zero 1/a^2 cancellation!
    Np = s2 / r_iv

    ar = a_iv ** r_iv
    arm1 = a_iv ** (r_iv - arb(1))
    arm2 = a_iv ** (r_iv - arb(2))

    D = arb(1) - ar * s0
    assert arb_lower_positive(D)
    Dp = -r_iv * arm1 * s0 - ar * s1

    num_prime = (r_iv - arb(1)) * arm2 * N + arm1 * Np
    return (num_prime * D - arm1 * N * Dp) / (D ** 2)


def eval_g1_prime_ub(th_iv: arb, a_iv: arb, cs_arb: list[arb]) -> arb:
    """
    Cancellation-free certified FLINT-Arb enclosure for g_1'(th, a), where
      f_B(th, a) = g_0(a) + g_1(th, a),  g_0'(a) < 0 on (0, pi/2),
      g_1(th, a) = h(a) * th * w_tilde(u),  h(a) = sin(2a)/(2a),  u = th * sin^2(a),
      w_tilde(u) = sum_{n>=1} c_n u^(n-1),  w_tilde'(u) = sum_{n>=2} (n-1) c_n u^(n-2).
    Explicitly asserts 0 < u < 1 and bounds power-series tails rigorously using 0 < c_n <= 1.
    """
    M = len(cs_arb) - 1
    sa = a_iv.sin()
    u = th_iv * (sa ** 2)
    # Explicit domain check |u| < 1 for convergent geometric tail bounds
    assert arb_lower_positive(u)
    assert arb_upper_less_than(u, arb(1))
    one_m_u = arb(1) - u
    assert arb_lower_positive(one_m_u)

    # Evaluate w_tilde(u) and w_tilde'(u) via exact series + certified nonnegative tail intervals
    wt = arb(0)
    wtp = arb(0)
    u_pow = arb(1)
    for n in range(1, M + 1):
        wt += cs_arb[n] * u_pow
        if n >= 2:
            wtp += arb(n - 1) * cs_arb[n] * u_pow_prev
        u_pow_prev = u_pow
        u_pow = u_pow * u

    # Rigorous tail bounds since 0 < c_n <= 1:
    # 0 < sum_{n=M+1}^inf c_n u^(n-1) <= u^M / (1 - u)
    # 0 < sum_{n=M+1}^inf (n-1) c_n u^(n-2) <= (M * u^(M-1) - (M-1) * u^M) / (1 - u)^2 <= M * u^(M-1) / (1 - u)^2
    wt_tail = iv_from_arb(arb(0), u_pow / one_m_u)
    wtp_tail = iv_from_arb(arb(0), arb(M) * u_pow_prev / (one_m_u ** 2))
    wt += wt_tail
    wtp += wtp_tail

    two_a = arb(2) * a_iv
    s2a = two_a.sin()
    # Exact alternating series for h'(a) = (2a*cos(2a) - sin(2a)) / (2a^2)
    # = sum_{m>=1} (-1)^m * (4*m / (2m+1)!) * (2a)^(2m-1).
    # For 2a <= 225/100 (a <= 11/10 gives 2a <= 22/10), consecutive magnitudes strictly decrease for all m >= 1
    # (ratio <= 2 * (225/100)^2 / 20 = 0.50625 < 1);
    # stopping at even m=6 gives a certified upper bound >= h'(a) with zero cancellation!
    assert arb_upper_less_than(two_a, q_to_arb(Fraction(225, 100)))
    hp_ub = arb(0)
    fact = 1
    for m in range(1, 7):
        fact *= (2 * m) * (2 * m + 1)
        term = arb(4 * m) / arb(fact) * (two_a ** (2 * m - 1))
        if m % 2 == 1:
            hp_ub -= term
        else:
            hp_ub += term
    hp = hp_ub
    return hp * th_iv * wt + ((th_iv ** 2) * (s2a ** 2) / two_a) * wtp


def cert_3_nazarov_podkorytov_single_crossing() -> dict:
    """
    Certificate C3 (FLINT-Arb):
    Rigorous verification of the single-crossing property of the Nazarov-Podkorytov
    distribution-function difference D(th, r, sin^2 a) across the entire Gaussian regime
    (th, r) in [96/100, 1] x [184/100, 2].
    """
    pi = arb.pi()
    cs_q = compute_cauchy_coeffs(56)
    cs_arb = [q_to_arb(c) for c in cs_q]

    # Part (a): Analytic small-a check on a in (0, 1/8]
    min_small_a_fAp = arb(100)
    a_small_max = q_to_arb(Fraction(1, 8))
    for i in range(32):
        r_iv = iv_from_q(
            Fraction(184, 100) + Fraction(16 * i, 3200),
            Fraction(184, 100) + Fraction(16 * (i + 1), 3200),
        )
        lb = (
            (r_iv - arb(1))
            * (a_small_max ** (r_iv - arb(2)))
            * arb(2)
            * (r_iv + arb(1))
            * (r_iv + arb(1)).zeta()
            / (pi ** (r_iv + arb(1)))
        )
        assert arb_lower_positive(lb - q_to_arb(Fraction(22, 100)))
        lb_lo = lb.lower()
        if lb_lo < min_small_a_fAp:
            min_small_a_fAp = lb_lo

    a0 = Fraction(1, 8)
    fb_small_ub = (
        Fraction(5, 4) * a0
        + Fraction(15, 8) * (a0 ** 3)
        + Fraction(7, 1) * (a0 ** 5) / ((Fraction(1, 1) - a0 ** 2) ** 2)
    )
    assert fb_small_ub < Fraction(17, 100)
    # Paper (Lemma 4.2 Step 2): f_B' < 371897/2322432 < 0.160133 and f_A' >= 0.231049, margin > 0.0709.
    assert fb_small_ub == Fraction(371897, 2322432)
    assert fb_small_ub < Fraction(160133, 1000000)
    # Tail of the termwise bound: sum_{n>=4} (2n-1) a^(2n-3) = a^5 (7 - 5 a^2) / (1 - a^2)^2 <= 7 a^5 / (1 - a^2)^2.
    assert a0 ** 5 * (Fraction(7, 1) - Fraction(5, 1) * a0 ** 2) / (Fraction(1, 1) - a0 ** 2) ** 2 <= Fraction(7, 1) * (a0 ** 5) / ((Fraction(1, 1) - a0 ** 2) ** 2)
    assert min_small_a_fAp > q_to_arb(Fraction(231049, 1000000))
    assert arb_lower_positive(min_small_a_fAp - q_to_arb(fb_small_ub) - q_to_arb(Fraction(709, 10000)))

    # Part (b): Certified 3D FLINT-Arb box cover of f_A'(r, a) - g_1'(th, a) > 0
    # on (a, r, th) in [1/8, 110/100] x [184/100, 2] x [96/100, 1]
    n_a, n_r, n_th = 128, 4, 4
    K_terms = 20
    min_gap_3d = arb(100)
    a_start, a_end = Fraction(1, 8), Fraction(110, 100)
    r_start, r_end = Fraction(184, 100), Fraction(2, 1)
    th_start, th_end = Fraction(96, 100), Fraction(1, 1)

    for ia in range(n_a):
        a_lo = a_start + (a_end - a_start) * Fraction(ia, n_a)
        a_hi = a_start + (a_end - a_start) * Fraction(ia + 1, n_a)
        a_iv = iv_from_q(a_lo, a_hi)
        g1p_union = None
        for ith in range(n_th):
            t_lo = th_start + (th_end - th_start) * Fraction(ith, n_th)
            t_hi = th_start + (th_end - th_start) * Fraction(ith + 1, n_th)
            th_iv = iv_from_q(t_lo, t_hi)
            g1p = eval_g1_prime_ub(th_iv, a_iv, cs_arb)
            g1p_union = g1p if g1p_union is None else iv_from_arb(g1p_union, g1p)
        for ir in range(n_r):
            r_lo = r_start + (r_end - r_start) * Fraction(ir, n_r)
            r_hi = r_start + (r_end - r_start) * Fraction(ir + 1, n_r)
            r_iv = iv_from_q(r_lo, r_hi)
            fap = eval_fA_prime(r_iv, a_iv, K_terms)
            gap = fap - g1p_union
            assert arb_lower_positive(gap), f"Gap failed at ia={ia}, ir={ir}: gap={gap}"
            gap_lo = gap.lower()
            if gap_lo < min_gap_3d:
                min_gap_3d = gap_lo

    assert arb_lower_positive(min_gap_3d - q_to_arb(Fraction(5, 100)))
    # Paper (Lemma 4.2 Step 2 and Appendix A.3): certified gap >= 0.091822.
    assert arb_lower_positive(min_gap_3d - q_to_arb(Fraction(91822, 1000000)))

    # Part (c): Certified 2D box cover of 5-term alternating upper bound R_{1, r}^{ub}(a) < 1
    # on [110/100, 156/100] x [184/100, 2]
    max_R1_ub = arb(0)
    a2_start, a2_end = Fraction(110, 100), Fraction(156, 100)
    n_a2, n_r2 = 192, 8
    for ia in range(n_a2):
        a_lo = a2_start + (a2_end - a2_start) * Fraction(ia, n_a2)
        a_hi = a2_start + (a2_end - a2_start) * Fraction(ia + 1, n_a2)
        a_iv = iv_from_q(a_lo, a_hi)
        ca = a_iv.cos()
        assert arb_lower_positive(ca)
        assert arb_upper_less_than(ca, arb(1))
        neg_2log_cos = -arb(2) * ca.log()
        assert arb_lower_positive(neg_2log_cos)
        for ir in range(n_r2):
            r_lo = r_start + (r_end - r_start) * Fraction(ir, n_r2)
            r_hi = r_start + (r_end - r_start) * Fraction(ir + 1, n_r2)
            r_iv = iv_from_q(r_lo, r_hi)
            u5 = (
                a_iv ** (-r_iv)
                - (pi - a_iv) ** (-r_iv)
                + (pi + a_iv) ** (-r_iv)
                - (arb(2) * pi - a_iv) ** (-r_iv)
                + (arb(2) * pi + a_iv) ** (-r_iv)
            )
            r1_ub = u5 * (neg_2log_cos ** (r_iv / arb(2)))
            assert arb_upper_less_than(r1_ub, arb(1)), f"R1_ub failed at ia={ia}, ir={ir}: {r1_ub}"
            r1_hi = r1_ub.upper()
            if r1_hi > max_R1_ub:
                max_R1_ub = r1_hi

    assert arb_upper_less_than(max_R1_ub, q_to_arb(Fraction(999, 1000)))
    # Paper (Lemma 4.2 Step 3 and Appendix A.3): certified box enclosure <= 0.997598.
    assert arb_upper_less_than(max_R1_ub, q_to_arb(Fraction(997598, 1000000)))

    # Part (d): Analytic boundary check on a in [156/100, pi/2)
    eps_max = pi / arb(2) - q_to_arb(Fraction(156, 100))
    assert arb_lower_positive(eps_max)
    assert arb_upper_less_than(eps_max, q_to_arb(Fraction(12, 1000)))
    # Paper (Lemma 4.2 Step 3): eps_max < 0.011.
    assert arb_upper_less_than(eps_max, q_to_arb(Fraction(11, 1000)))
    assert arb_upper_less_than(eps_max, pi / (arb(2) * arb(1).exp()))
    r_full = iv_from_q(Fraction(184, 100), Fraction(2, 1))
    a_min_tail = q_to_arb(Fraction(156, 100))
    C_tail = arb(2) * r_full * (
        a_min_tail ** (-(r_full + arb(1))) + (r_full + arb(1)).zeta() / (pi ** (r_full + arb(1)))
    )
    tail_factor = arb(2) * (pi / (arb(2) * eps_max)).log()
    assert arb_lower_positive(tail_factor - arb(1))
    R1_tail_ub = C_tail * eps_max * tail_factor
    assert arb_upper_less_than(R1_tail_ub, q_to_arb(Fraction(2, 10)))
    # Paper (Lemma 4.2 Step 3 and Appendix A.3): tail bound <= 0.142268.
    assert arb_upper_less_than(R1_tail_ub, q_to_arb(Fraction(142268, 1000000)))

    return {
        "C3_status": "PASS",
        "small_a_fAp_min": min_small_a_fAp.str(10),
        "small_a_fBp_ub": str(fb_small_ub),
        "box_3d_min_gap": min_gap_3d.str(10),
        "box_2d_max_R1_ub": max_R1_ub.str(10),
        "tail_R1_ub": R1_tail_ub.upper().str(10),
    }


def cert_4_counterexamples_and_boundaries() -> dict:
    """
    Certificate C4 (FLINT-Arb):
    - Exact r = 3 finite-n breakdown of {1, inf}-dichotomy at p = 1/4.
    - Exact r = 3/2, p = 1/50 witness where ||X1||_r^r < (2pq)^(1 - r/2) < ||Z||_r^r.
    """
    pi = arb.pi()
    p = q_to_arb(Fraction(1, 4))
    q = q_to_arb(Fraction(3, 4))
    xp = (q / p).sqrt()
    xn = -(p / q).sqrt()
    ex1_3 = p * (abs(xp) ** arb(3)) + q * (abs(xn) ** arb(3))
    # Antisymmetric pair S2_minus = (X1 - X2)/sqrt(2): E|S2_minus|^3 = (2pq)^(-1/2) = sqrt(8/3)
    es2_3 = arb(2) * p * q * (abs((xp - xn) / arb(2).sqrt()) ** arb(3))
    assert arb_lower_positive((arb(8) / arb(3)).sqrt() - es2_3 + q_to_arb(Fraction(1, 10**30)))
    assert arb_lower_positive(es2_3 - (arb(8) / arb(3)).sqrt() + q_to_arb(Fraction(1, 10**30)))
    ez_3 = (arb(8) / pi).sqrt()
    assert arb_lower_positive(es2_3 - ex1_3)
    assert arb_lower_positive(es2_3 - ez_3)

    p2 = q_to_arb(Fraction(1, 50))
    q2 = q_to_arb(Fraction(49, 50))
    r2 = q_to_arb(Fraction(3, 2))
    ex1_r2 = p2 * ((q2 / p2) ** (r2 / arb(2))) + q2 * ((p2 / q2) ** (r2 / arb(2)))
    e2_r2 = (arb(2) * p2 * q2) ** (arb(1) - r2 / arb(2))
    ez_r2 = (arb(2) ** (r2 / arb(2))) * ((r2 + arb(1)) / arb(2)).gamma() / pi.sqrt()
    assert arb_lower_positive(e2_r2 - ex1_r2)
    assert arb_lower_positive(ez_r2 - e2_r2)

    return {
        "C4_status": "PASS",
        "r3_p14_EX1_3": ex1_3.str(12),
        "r3_p14_ES2_3": es2_3.str(12),
        "r3_p14_EZ_3": ez_3.str(12),
        "r32_p150_EX1": ex1_r2.str(12),
        "r32_p150_E2": e2_r2.str(12),
        "r32_p150_EZ": ez_r2.str(12),
    }


def main() -> int:
    r1 = cert_1_exact_algebraic_identities()
    r2 = cert_2_critical_constants()
    r3 = cert_3_nazarov_podkorytov_single_crossing()
    r4 = cert_4_counterexamples_and_boundaries()
    for res in (r1, r2, r3, r4):
        print(res)
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

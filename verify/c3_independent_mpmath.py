#!/usr/bin/env python3
"""
Independent second implementation of Certificate C3 (Lemma 4.2, single crossing
of the Nazarov-Podkorytov difference on the Gaussian band), written from the
formulas in Appendix A of paper/main.tex without sharing any code with
verify/verify_zero_float.py.

Differences from the primary FLINT-Arb implementation:
  * library: mpmath.iv (outward-rounded interval arithmetic, 40 digits)
    instead of python-flint arb balls;
  * g_1'(theta, a): evaluated through the termwise representation
        g_1' = sum_n gamma_n theta^n t_n'(a),  t_n(a) = a^{-1} cos a sin^{2n-1} a,
    (the formula justified in Lemma 4.2, Step 2) with an explicit geometric tail,
    instead of the h'(a) alternating series composed with the power series of w~ and w~';
  * Cauchy coefficients gamma_n recomputed from Stirling numbers of the first kind;
  * zeta(r + 1): enclosed by an explicit partial sum plus integral tail
    instead of a library zeta;
  * subdivision: adaptive bisection in a (and r) until every box is certified,
    instead of a fixed uniform grid.
The script prints the certified per-region margins.

All numeric inputs are exact integers/rationals; no binary floats are used.
"""
import sys
from fractions import Fraction

from mpmath import iv

iv.dps = 40

PI = iv.pi
ONE = iv.mpf(1)
TWO = iv.mpf(2)


def q(fr: Fraction):
    """Outward-rounded interval enclosing the exact rational fr."""
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def hull(lo: Fraction, hi: Fraction):
    """Interval enclosing [lo, hi]."""
    x, y = q(lo), q(hi)
    return iv.mpf([x.a, y.b])


def lo(x):
    return x.a


def hi(x):
    return x.b


def zeta_enclosure(s, n_terms: int = 60):
    """zeta(s) for an interval s with s > 1: partial sum + [0, N^(1-s)/(s-1)]."""
    acc = iv.mpf(0)
    for k in range(1, n_terms + 1):
        acc += iv.mpf(k) ** (-s)
    tail_ub = iv.mpf(n_terms) ** (ONE - s) / (s - ONE)
    return acc + iv.mpf([0, hi(tail_ub)])


# ---------------------------------------------------------------------------
# f_A'(r, a) lower bound, eq. (fAp-lb), with S_r, S_r', S_r'' series + tails.
# ---------------------------------------------------------------------------
def s_series(r, a, K: int = 30):
    s0 = iv.mpf(0)   # S_r
    s1 = iv.mpf(0)   # (1/r) S_r'
    s2 = iv.mpf(0)   # (1/(r(r+1))) S_r''
    for k in range(1, K + 1):
        xm = iv.mpf(k) * PI - a
        xp = iv.mpf(k) * PI + a
        assert lo(xm) > 0
        s0 += xm ** (-r) - xp ** (-r)
        s1 += xm ** (-(r + 1)) + xp ** (-(r + 1))
        s2 += xm ** (-(r + 2)) - xp ** (-(r + 2))
    km = iv.mpf(K) - ONE / TWO
    t0 = TWO * a / PI ** (r + 1) * km ** (-r)
    t1 = TWO / (r * PI ** (r + 1)) * km ** (-r)
    t2 = TWO * a / PI ** (r + 3) * km ** (-(r + 2))
    s0 += iv.mpf([0, hi(t0)])
    s1 += iv.mpf([0, hi(t1)])
    s2 += iv.mpf([0, hi(t2)])
    return s0, s1, s2


def fA_prime_lb(r, a):
    s0, s1r, s2rr = s_series(r, a)
    S1 = r * s1r
    S2 = r * (r + 1) * s2rr
    N = s1r + s0 / a
    D = ONE - a ** r * s0
    assert lo(D) > 0
    Dp = -r * a ** (r - 1) * s0 - a ** r * S1
    assert hi(Dp) < 0
    num = ((r - 1) * a ** (r - 2) * N + a ** (r - 1) * S2 / r) * D - a ** (r - 1) * N * Dp
    return lo(num / D ** 2)


# ---------------------------------------------------------------------------
# g_1'(theta, a) upper bound via the TERMWISE representation of Lemma 4.2:
#   g_1 = sum_n gamma_n theta^n t_n(a),  t_n(a) = a^{-1} cos a sin^{2n-1} a,
#   t_n'(a) = (2n-1) a^{-1} cos^2 a sin^{2n-2} a - a^{-2} cos a sin^{2n-1} a - a^{-1} sin^{2n} a,
# with |t_n'(a)| <= (2n+1) sin^{2n-2}(a) / a (using sin a <= a), so the tail n > M is
# bounded by T(M, x)/a, x = sin^2 a, T(M, x) = x^M ((2M+3)/(1-x) + 2x/(1-x)^2).
# The gamma_n are recomputed here from unsigned Stirling numbers of the first kind:
#   t(t+1)...(t+n-1) = sum_k c(n, k) t^k,  gamma_n = (1/n!) sum_k c(n, k)/(k+1).
# ---------------------------------------------------------------------------
M_TERMS = 120


def cauchy_gammas(M: int) -> list:
    gam = [Fraction(1)]
    c = [Fraction(1)]  # c(0, 0) = 1
    fact = 1
    for n in range(1, M + 1):
        nxt = [Fraction(0)] * (n + 1)
        for k in range(n + 1):
            v = Fraction(0)
            if k < len(c):
                v += (n - 1) * c[k]
            if k >= 1:
                v += c[k - 1]
            nxt[k] = v
        c = nxt
        fact *= n
        g = sum(c[k] / (k + 1) for k in range(n + 1)) / fact
        assert 0 < g <= 1
        gam.append(g)
    return gam


GAMMAS = cauchy_gammas(M_TERMS)
assert GAMMAS[1] == Fraction(1, 2) and GAMMAS[2] == Fraction(5, 12) and GAMMAS[3] == Fraction(3, 8)
GAMMAS_IV = [q(g) for g in GAMMAS]


def g1_prime_ub(th, a):
    sa = iv.sin(a)
    ca = iv.cos(a)
    x = sa * sa
    assert lo(x) > 0 and hi(x) < 1
    pos = iv.mpf(0)
    neg = iv.mpf(0)
    thn = ONE
    xpow = ONE  # sin^{2n-2} a
    for n in range(1, M_TERMS + 1):
        thn = thn * th
        coef = GAMMAS_IV[n] * thn
        pos += coef * iv.mpf(2 * n - 1) * ca * ca * xpow / a
        neg += coef * (ca * sa * xpow / (a * a) + x * xpow / a)
        xpow = xpow * x
    M = iv.mpf(M_TERMS)
    tail = x ** M_TERMS * ((TWO * M + 3) / (ONE - x) + TWO * x / (ONE - x) ** 2) / a
    return hi(pos - neg + iv.mpf([0, hi(tail)]))


def min_fA_over_r(a, r_lo: Fraction, r_hi: Fraction, depth: int = 0):
    """Minimum certified lower bound of f_A' over r in [r_lo, r_hi] (fixed split)."""
    best = None
    n = 8
    for i in range(n):
        rl = r_lo + (r_hi - r_lo) * Fraction(i, n)
        rh = r_lo + (r_hi - r_lo) * Fraction(i + 1, n)
        v = fA_prime_lb(hull(rl, rh), a)
        best = v if best is None else min(best, v)
    return best


def max_g1_over_theta(a, t_lo: Fraction, t_hi: Fraction):
    best = None
    n = 4
    for i in range(n):
        tl = t_lo + (t_hi - t_lo) * Fraction(i, n)
        th = t_lo + (t_hi - t_lo) * Fraction(i + 1, n)
        v = g1_prime_ub(hull(tl, th), a)
        best = v if best is None else max(best, v)
    return best


R_LO, R_HI = Fraction(184, 100), Fraction(2)
# Every accepted main-box cell must carry a certified gap of at least 9/100.
MAIN_ACCEPT = Fraction(9, 100)
T_LO, T_HI = Fraction(96, 100), Fraction(1)


def region_small_a():
    """a in (0, 1/8]: f_A' >= (r-1) 8^(2-r) 2(r+1) zeta(r+1) / pi^(r+1) > f_B' bound."""
    n = 64
    worst = None
    eighth = q(Fraction(1, 8))
    for i in range(n):
        rl = R_LO + (R_HI - R_LO) * Fraction(i, n)
        rh = R_LO + (R_HI - R_LO) * Fraction(i + 1, n)
        r = hull(rl, rh)
        val = (r - 1) * eighth ** (r - 2) * TWO * (r + 1) * zeta_enclosure(r + 1) / PI ** (r + 1)
        worst = lo(val) if worst is None else min(worst, lo(val))
    a0 = Fraction(1, 8)
    fb = Fraction(5, 4) * a0 + Fraction(15, 8) * a0 ** 3 + 7 * a0 ** 5 / (1 - a0 ** 2) ** 2
    assert fb == Fraction(371897, 2322432)
    # sum_{n>=4} (2n-1) a^(2n-3) = a^5 (7 - 5a^2)/(1 - a^2)^2 <= 7 a^5/(1-a^2)^2 (exact check at 1/8)
    assert a0 ** 5 * (7 - 5 * a0 ** 2) / (1 - a0 ** 2) ** 2 <= 7 * a0 ** 5 / (1 - a0 ** 2) ** 2
    assert worst > q(Fraction(231049, 1000000)).b
    assert worst - q(fb).b > q(Fraction(709, 10000)).b
    return worst, fb


def region_main_box():
    """[1/8, 11/10] x [1.84, 2] x [0.96, 1]: f_A' - g_1' > 0, adaptive bisection in a."""
    stack = [(Fraction(1, 8), Fraction(11, 10))]
    worst = None
    boxes = 0
    while stack:
        al, ah = stack.pop()
        a = hull(al, ah)
        gap = min_fA_over_r(a, R_LO, R_HI) - max_g1_over_theta(a, T_LO, T_HI)
        if gap > q(MAIN_ACCEPT).b:
            boxes += 1
            worst = gap if worst is None else min(worst, gap)
        else:
            assert ah - al > Fraction(1, 10 ** 6), f"bisection stalled near a={al}"
            mid = (al + ah) / 2
            stack.append((al, mid))
            stack.append((mid, ah))
    assert worst > q(MAIN_ACCEPT).b
    return worst, boxes


def r1_upper(a, r):
    u5 = (a ** (-r) - (PI - a) ** (-r) + (PI + a) ** (-r)
          - (TWO * PI - a) ** (-r) + (TWO * PI + a) ** (-r))
    c = iv.cos(a)
    assert lo(c) > 0 and hi(c) < 1
    return hi(u5 * (-TWO * iv.log(c)) ** (r / TWO))


def region_upper_box():
    """[11/10, 156/100] x [1.84, 2]: U_5 (-2 ln cos a)^(r/2) < 1, adaptive bisection."""
    stack = [(Fraction(11, 10), Fraction(156, 100), R_LO, R_HI)]
    worst = None
    boxes = 0
    while stack:
        al, ah, rl, rh = stack.pop()
        v = r1_upper(hull(al, ah), hull(rl, rh))
        if v < 1 and (ah - al) <= Fraction(1, 400):
            boxes += 1
            worst = v if worst is None else max(worst, v)
        else:
            assert ah - al > Fraction(1, 10 ** 7), f"bisection stalled near a={al}, r={rl}"
            am = (al + ah) / 2
            if v < 1:
                stack += [(al, am, rl, rh), (am, ah, rl, rh)]
            else:
                rm = (rl + rh) / 2
                stack += [(al, am, rl, rm), (am, ah, rl, rm), (al, am, rm, rh), (am, ah, rm, rh)]
    assert worst < 1
    return worst, boxes


def region_tail():
    """[156/100, pi/2): R_{1,r} <= 2 C_tail eps_max ln(pi/(2 eps_max))."""
    eps = PI / TWO - q(Fraction(156, 100))
    assert lo(eps) > 0 and hi(eps) < q(Fraction(11, 1000)).a
    assert hi(eps) < lo(PI / (TWO * iv.exp(ONE)))
    r = hull(R_LO, R_HI)
    amin = q(Fraction(156, 100))
    c_tail = TWO * r * (amin ** (-(r + 1)) + zeta_enclosure(r + 1) / PI ** (r + 1))
    fac = TWO * iv.log(PI / (TWO * eps))
    assert lo(fac) > 1
    val = hi(c_tail * eps * fac)
    assert val < 1
    return val


def main() -> int:
    s_lb, fb = region_small_a()
    print(f"C3' small-a   : min f_A' lower bound = {iv.nstr(iv.mpf(s_lb), 10)}"
          f"  vs f_B' < {fb} ; margin > {iv.nstr(iv.mpf(s_lb) - q(fb), 6)}")
    m_gap, m_boxes = region_main_box()
    print(f"C3' main 3D   : min certified f_A' - g_1' = {iv.nstr(iv.mpf(m_gap), 10)}  ({m_boxes} adaptive a-boxes x 8 r x 4 theta)")
    u_max, u_boxes = region_upper_box()
    print(f"C3' upper 2D  : max certified U_5(-2 ln cos a)^(r/2) = {iv.nstr(iv.mpf(u_max), 10)}  ({u_boxes} adaptive boxes)")
    t_val = region_tail()
    print(f"C3' tail      : R_1r upper bound = {iv.nstr(iv.mpf(t_val), 10)}")
    print("C3_INDEPENDENT_MPMATH_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

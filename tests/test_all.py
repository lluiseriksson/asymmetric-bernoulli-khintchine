"""
Adversarial pytest suite (run with pytest -W error) for
Sharp Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities.
Includes positive theorem checks and adversarial negative controls.
"""
from fractions import Fraction
import subprocess
import sys
import numpy as np
import pytest
from scipy.special import gamma as sp_gamma

from verify.check_ast_zero_float import audit_file
from verify import verify_zero_float as vzf


def exact_Lp_sum(p: float, r: float, a: np.ndarray) -> float:
    """Exact 2^n enumeration of E|sum a_i X_i|^r for standardized biased Bernoulli X_i."""
    a = np.asarray(a, dtype=float)
    a = a / np.linalg.norm(a)
    n = len(a)
    q = 1.0 - p
    xp, xn = np.sqrt(q / p), -np.sqrt(p / q)
    bits = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)
    X = np.where(bits == 1, xp, xn)
    probs = np.prod(np.where(bits == 1, p, q), axis=1)
    S = X @ a
    abs_S = np.where(np.abs(S) < 1e-14, 0.0, np.abs(S))
    return float(np.dot(probs, abs_S ** r))


def test_ast_zero_float_strict():
    assert audit_file("verify/verify_zero_float.py") == (0, 0, 0)


def test_zero_float_certificates_pass():
    assert vzf.cert_1_exact_algebraic_identities()["C1_status"] == "PASS"
    assert vzf.cert_2_critical_constants()["C2_status"] == "PASS"
    assert vzf.cert_3_nazarov_podkorytov_single_crossing()["C3_status"] == "PASS"
    assert vzf.cert_4_counterexamples_and_boundaries()["C4_status"] == "PASS"


def test_hp_check_script_passes():
    proc = subprocess.run(
        [sys.executable, "verify/hp_check.py"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_theorem1_global_exact_and_antisymmetric_uniqueness():
    """Positive check + negative control: same-sign (e1+e2)/sqrt(2) strictly fails for p < 1/2."""
    rng = np.random.default_rng(2026)
    for p in [0.05, 0.2, 0.35, 0.5]:
        q = 1.0 - p
        for r in [0.25, 0.6, 1.0]:
            target = (2.0 * p * q) ** (1.0 - r / 2.0)
            # Exact antisymmetric attainment
            val_anti = exact_Lp_sum(p, r, np.array([1.0, -1.0]))
            assert abs(val_anti - target) < 1e-12
            # Negative control: symmetric (1, 1) strictly exceeds target for p < 1/2
            val_sym = exact_Lp_sum(p, r, np.array([1.0, 1.0]))
            if p < 0.5:
                assert val_sym > target + 1e-6
            else:
                assert abs(val_sym - target) < 1e-12
            # Random 2^n vectors in S^{n-1} never violate target
            for n in [2, 3, 5, 7]:
                for _ in range(15):
                    a = rng.normal(size=n)
                    val = exact_Lp_sum(p, r, a)
                    assert val >= target - 1e-12


def test_theorem2_hilbert_and_L1_spaces_and_affine_negative_control():
    """Positive check for Hilbert / L1 spaces + adversarial negative control for affine offset v0 + X1 v1."""
    rng = np.random.default_rng(77)
    for p in [0.1, 0.3, 0.45]:
        q = 1.0 - p
        xp, xn = np.sqrt(q / p), -np.sqrt(p / q)
        tgt = np.sqrt(2.0 * p * q)
        # Hilbert space R^4, n=5
        n, d = 5, 4
        bits = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)
        X = np.where(bits == 1, xp, xn)
        probs = np.prod(np.where(bits == 1, p, q), axis=1)
        for _ in range(25):
            V = rng.normal(size=(n, d))
            S = X @ V
            n2 = np.linalg.norm(S, axis=1)
            assert np.dot(probs, n2) / np.sqrt(np.dot(probs, n2 ** 2)) >= tgt - 1e-12
            n1 = np.sum(np.abs(S), axis=1)
            assert np.dot(probs, n1) / np.sqrt(np.dot(probs, n1 ** 2)) >= tgt - 1e-12
        # Adversarial negative control: affine offset v0 + X1*v1 breaks sqrt(2pq) and hits sqrt(p)
        v0 = np.sqrt(p / q)
        vals = np.abs(v0 + np.array([xp, xn]))
        pr = np.array([p, q])
        ratio_affine = np.dot(pr, vals) / np.sqrt(np.dot(pr, vals ** 2))
        assert abs(ratio_affine - np.sqrt(p)) < 1e-12
        assert ratio_affine < tgt - 1e-6


def test_theorem3_subcritical_and_gaussian_extinction():
    """Verify Gaussian extinction below p_* and phase transition above p_*."""
    p_star = 0.40535297233204877
    rng = np.random.default_rng(314)
    # Below p_*: (2pq)^{1-r/2} < E|Z|^r for all r in (0, 2)
    for p in [0.1, 0.25, 0.40]:
        q = 1.0 - p
        assert p < p_star
        for r in [0.5, 1.2, 1.85, 1.98]:
            ez = (2.0 ** (r / 2.0)) * sp_gamma((r + 1.0) / 2.0) / np.sqrt(np.pi)
            e2 = (2.0 * p * q) ** (1.0 - r / 2.0)
            assert e2 < ez
            # Sub-critical random vectors max|a_j| <= 1/sqrt(2) obey lower bound
            for _ in range(15):
                a = rng.normal(size=6)
                a = a / np.linalg.norm(a)
                if np.max(np.abs(a)) <= 1.0 / np.sqrt(2.0):
                    assert exact_Lp_sum(p, r, a) >= e2 - 1e-12
    # Negative control: super-critical a = e_1 violates (2pq)^{1-r/2} at p = 1/50, r = 3/2!
    p_small, r_mid = 0.02, 1.5
    e1 = exact_Lp_sum(p_small, r_mid, np.array([1.0]))
    e2 = (2.0 * p_small * (1.0 - p_small)) ** (1.0 - r_mid / 2.0)
    assert e1 < e2 - 1e-3


def test_theorem4_B4_B6_and_dichotomy_breakdown():
    """Verify B4(p), B6(p) Gaussian threshold p_6, exact B6(p_4)=19^(1/6), and r in {3, 6} breakdowns."""
    p4 = 0.5 * (1.0 - 1.0 / np.sqrt(3.0))
    p6 = 0.5 * (1.0 - np.sqrt(3.0 / 13.0))
    rng = np.random.default_rng(999)

    # At p = p4, E[S^4] == 3 universally for all a in S^{n-1}
    for _ in range(20):
        a = rng.normal(size=5)
        assert abs(exact_Lp_sum(p4, 4.0, a) - 3.0) < 1e-11

    # At p = p4, E[S^6] <= 19 with equality at n=2 and n=3 equal weights, strictly > max(11, 15)
    assert abs(exact_Lp_sum(p4, 6.0, np.array([1.0])) - 11.0) < 1e-11
    assert abs(exact_Lp_sum(p4, 6.0, np.array([1.0, 1.0])) - 19.0) < 1e-11
    assert abs(exact_Lp_sum(p4, 6.0, np.array([1.0, 1.0, 1.0])) - 19.0) < 1e-11
    # Negative control: perturbed n=3 weights strictly < 19
    assert exact_Lp_sum(p4, 6.0, np.array([1.0, 1.0, 0.5])) < 19.0 - 1e-3
    for _ in range(30):
        a = rng.normal(size=6)
        assert exact_Lp_sum(p4, 6.0, a) <= 19.0 + 1e-10

    # Above p6: Gaussian E[Z^6] = 15 is optimal
    for p in [p6 + 1e-4, 0.35, 0.5]:
        for _ in range(20):
            a = rng.normal(size=5)
            assert exact_Lp_sum(p, 6.0, a) <= 15.0 + 1e-10

    # Negative control below p6 (at p = 0.25): n=6 equal weights strictly exceeds both EX1^6 and 15!
    assert exact_Lp_sum(0.25, 6.0, np.ones(6)) > 15.0 + 0.1
    assert exact_Lp_sum(0.25, 6.0, np.ones(6)) > exact_Lp_sum(0.25, 6.0, np.array([1.0])) + 5.0

    # Negative control at r = 3, p = 1/4: antisymmetric (1, -1) beats both X1 and Gaussian!
    ez3 = np.sqrt(8.0 / np.pi)
    e1_3 = exact_Lp_sum(0.25, 3.0, np.array([1.0]))
    e2_anti_3 = exact_Lp_sum(0.25, 3.0, np.array([1.0, -1.0]))
    assert e2_anti_3 > max(e1_3, ez3) + 0.03


def test_negative_control_invalid_arb_interval_rejected():
    """Adversarial negative control: verify arb_lower_positive rejects overlapping intervals containing 0."""
    from flint import arb
    overlapping = vzf.iv_from_q(Fraction(-1, 1000), Fraction(1, 1000))
    assert not vzf.arb_lower_positive(overlapping)
    assert not vzf.arb_upper_less_than(overlapping, arb(0))

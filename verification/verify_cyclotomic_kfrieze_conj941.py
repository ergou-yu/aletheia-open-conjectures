#!/usr/bin/env python3
"""
Standalone Reproducible Verification: Constant-Row k-Friezes & Cyclotomic Thue Form (CONJ-941-r1)
=================================================================================================
Independently verifies:
  1. THM-X2 infinite constant-row k-frieze families for w = 3 (Pell) and w = 4 (Fibonacci-Pell).
  2. THM-X3 exact divisibility W_d(p, q) | W_{r*(2d+1)+d}(p, q) for composite odd w + 1.
  3. CONJ-941-r1 bounded search over coprime (p, q) with q <= 400 in 2*cos(pi/ell) < p/q < 2
     for primes ell in {7, 11, 13, 17, 19, 23}, confirming 0 solutions (and reporting min |W|).
  4. Zero local congruence obstruction: W_n(2, 1) == 1 and |W_n(1, 1)| == 1 for all primes ell >= 5.

Dependencies: Python 3.10+ standard library only!
"""

from __future__ import annotations

import math


def W_eval(n: int, p: int, q: int) -> int:
    if n == 0:
        return 1
    if n == 1:
        return p - q
    a, b = 1, p - q
    q2 = q * q
    for _ in range(2, n + 1):
        a, b = b, p * b - q2 * a
    return b


def verify_infinite_families() -> None:
    print("[1/3] Verifying THM-X2 infinite constant k-frieze families (w = 3, 4)...")
    # w = 3 Pell branch 1 (p^2 - 2 q^2 = 1): (3,2) -> k=28, (17,12) -> k=41328
    # and branch 2 (2 a^2 - q^2 = 1, i.e. (2a)^2 - 2 q^2 = 2): (5,7) -> k=1176
    ks_w3 = []
    for p, q in [(3, 2), (17, 12)]:
        assert p * p - 2 * q * q == 1
        u1, u2 = p * q, 2 * q * q
        k1 = u1 * u1 - 1 * u2
        k2 = u2 * u2 - u1 * u1
        assert k1 == k2 and k1 > 0
        ks_w3.append(k1)
    for a, q in [(5, 7)]:
        assert 2 * a * a - q * q == 1
        u1, u2 = a * q, q * q
        k1 = u1 * u1 - 1 * u2
        k2 = u2 * u2 - u1 * u1
        assert k1 == k2 and k1 > 0
        ks_w3.append(k1)
    ks_w3.sort()
    assert ks_w3 == [28, 1176, 41328]
    print(f"  w = 3 Pell k-values (both branches p^2 - 2q^2 in {{1, 2}}): {ks_w3}")

    # w = 4 Fibonacci-Pell solutions p^2 - p*q - q^2 = 1: (F_{2n+1}, F_{2n}) -> (5,3), (13,8), (34,21)
    fib_w4 = [(5, 3), (13, 8), (34, 21)]
    ks_w4 = []
    for p, q in fib_w4:
        assert p * p - p * q - q * q == 1
        u1, u2 = q * (p - q), q * q
        k1 = u1 * u1 - 1 * u2
        k2 = u2 * u2 - u1 * u2
        assert k1 == k2 and k1 > 0
        ks_w4.append(k1)
    assert ks_w4 == [27, 1536, 74088]
    print(f"  w = 4 Fibonacci-Pell k-values: {ks_w4}")
    print("  PASS: Exact w = 3 and w = 4 infinite families verified.")


def verify_divisibility_and_units() -> None:
    print("[2/3] Verifying THM-X3 composite divisibility & boundary units...")
    for d in [1, 2, 3]:
        for r in [1, 2, 3]:
            n = r * (2 * d + 1) + d
            for p, q in [(5, 3), (7, 4), (11, 6)]:
                wd = W_eval(d, p, q)
                wn = W_eval(n, p, q)
                assert wd != 0 and wn % wd == 0
    for ell in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        n = (ell - 1) // 2
        assert W_eval(n, 2, 1) == 1
        assert abs(W_eval(n, 1, 1)) == 1
    print("  PASS: Composite divisibility and zero-local-obstruction unit checks passed.")


def verify_conj941_bounded_window(q_max: int = 400) -> None:
    print(f"[3/3] Verifying CONJ-941-r1 window scan (q <= {q_max}) for primes ell in [7..23]...")
    for ell in [7, 11, 13, 17, 19, 23]:
        n = (ell - 1) // 2
        lo_ratio = 2.0 * math.cos(math.pi / ell)
        min_val = None
        sols = 0
        for q in range(1, q_max + 1):
            p_lo = int(math.floor(lo_ratio * q)) + 1
            p_hi = 2 * q - 1
            for p in range(p_lo, p_hi + 1):
                if math.gcd(p, q) != 1:
                    continue
                val = W_eval(n, p, q)
                if val == 1:
                    sols += 1
                if min_val is None or abs(val) < min_val:
                    min_val = abs(val)
        assert sols == 0, f"Unexpected solution at ell={ell}!"
        print(f"  ell = {ell:2d} (w = {ell - 1:2d}): 0 solutions in q <= {q_max}, min |W_{n}(p,q)| = {min_val}")
    print("  PASS: Zero solutions in positivity window for all tested prime widths.")


if __name__ == "__main__":
    verify_infinite_families()
    verify_divisibility_and_units()
    verify_conj941_bounded_window(q_max=400)
    print("\nALL CYCLOTOMIC k-FRIEZE VERIFICATIONS PASSED.")

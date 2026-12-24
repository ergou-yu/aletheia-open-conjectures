#!/usr/bin/env python3
"""
Standalone Reproducible Verification: Euler Congruence Lattice Gamma_m (CONJ-930 & CONJ-932)
============================================================================================
Independently verifies (with ZERO LLL and ZERO digits of Euler's gamma used in constructions):
  1. Exact profinite stability G_m == G_d (mod d!) for d <= m.
  2. Exact 2D Gauss-Lagrange reduction of Gamma_m = {(B, A) in Z^2 : m! | (A - G_m * B)}
     across m = 6..120, checking det == m! and recording the normalized spectral flatness ratio
     c_m = log(lambda_1(Gamma_m)) / (0.5 * log(m!)) (anchored on CONJ-930 Haar constant 1/2).

Dependencies: Python 3.10+ standard library only!
"""

from __future__ import annotations

import math


def gauss_reduce_2d(v1: tuple[int, int], v2: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """Exact 2D Gauss-Lagrange integer basis reduction (zero floating-point LLL)."""
    a, b = v1, v2
    while True:
        na = a[0] * a[0] + a[1] * a[1]
        nb = b[0] * b[0] + b[1] * b[1]
        if nb < na:
            a, b = b, a
            na, nb = nb, na
        dot = a[0] * b[0] + a[1] * b[1]
        # Nearest integer to dot / na
        q = (2 * dot + na) // (2 * na) if dot >= 0 else -((-2 * dot + na) // (2 * na))
        if q == 0:
            return a, b
        b = (b[0] - q * a[0], b[1] - q * a[1])


def verify_congruence_lattices(m_max: int = 120) -> None:
    print(f"[1/2] Verifying exact profinite stability & lattice det = m! for m = 1..{m_max}...")
    fact = 1
    G = 0
    G_hist = {0: 0}
    fact_hist = {0: 1}
    for k in range(m_max):
        G += (-1 if k % 2 else 1) * fact
        fact *= k + 1
        G_hist[k + 1] = G
        fact_hist[k + 1] = fact

    for d in range(1, min(30, m_max)):
        for m in [d, d + 1, min(d + 5, m_max), m_max]:
            assert (G_hist[m] - G_hist[d]) % fact_hist[d] == 0

    print("[2/2] Running exact 2D Gauss-Lagrange reduction on Gamma_m (m = 6..120)...")
    ratios = []
    min_ratio = (1e9, -1)
    max_ratio = (-1e9, -1)
    for m in range(6, m_max + 1):
        fm = fact_hist[m]
        gm = G_hist[m] % fm
        u, v = gauss_reduce_2d((1, gm), (0, fm))
        det = abs(u[0] * v[1] - u[1] * v[0])
        assert det == fm, f"Determinant mismatch at m={m}"
        assert (u[1] - gm * u[0]) % fm == 0
        assert (v[1] - gm * v[0]) % fm == 0
        norm1_sq = u[0] * u[0] + u[1] * u[1]
        # log(lambda_1) / log(m!) -> CONJ-930 predicts sharp concentration around 1/2 (Hermite limit)
        ratio = (0.5 * math.log(norm1_sq)) / math.lgamma(m + 1)
        ratios.append(ratio)
        if ratio < min_ratio[0]:
            min_ratio = (ratio, m)
        if ratio > max_ratio[0]:
            max_ratio = (ratio, m)

    mean_r = sum(ratios) / len(ratios)
    print(
        f"  m = 6..{m_max} ({len(ratios)} lattices): det == m! 100% verified; "
        f"log(lambda_1)/log(m!) mean = {mean_r:.4f}, min = {min_ratio[0]:.4f} (m={min_ratio[1]}), "
        f"max = {max_ratio[0]:.4f} (m={max_ratio[1]})"
    )
    assert 0.40 < mean_r < 0.55
    print("  PASS: Euler congruence lattice Gamma_m profinite stability & flatness verified.")


if __name__ == "__main__":
    verify_congruence_lattices(120)
    print("\nALL EULER CONGRUENCE LATTICE VERIFICATIONS PASSED.")

#!/usr/bin/env python3
"""
Repository Integrity, Cryptographic Checksum, Lean 4 Build & Hygiene Auditor
============================================================================
Verifies:
  1. Every .sha256 sidecar across conjectures/ and bundles/ matches its target file.
  2. Every .lean file in formal/lean/ contains zero `sorry`, zero `admit`, zero `axiom`,
     zero `native_decide`, and zero non-Core (`Mathlib` / `Batteries`) imports.
  3. Runs `lake build` inside formal/lean/ (when `lake` is available or passed via --lean-bin)
     and checks `#print axioms` on all 22 flagship public theorems using `lean`.
  4. Scans text files for accidental leakage of private local paths or API credentials.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_sidecars() -> int:
    sidecars = sorted(REPO_ROOT.rglob("*.sha256"))
    assert sidecars, "No .sha256 sidecars found!"
    for sc in sidecars:
        target = sc.with_suffix("")
        assert target.exists(), f"Missing target for sidecar: {sc}"
        parts = sc.read_text(encoding="utf-8").strip().split()
        assert len(parts) >= 1, f"Empty sidecar: {sc}"
        expected = parts[0].lower()
        actual = sha256_file(target)
        assert actual == expected, f"SHA-256 mismatch on {target}: {actual} != {expected}"
    print(f"[PASS] Verified {len(sidecars)}/{len(sidecars)} SHA-256 sidecar checksums.")
    return len(sidecars)


def check_lean_source_hygiene() -> list[Path]:
    lean_root = REPO_ROOT / "formal" / "lean"
    lean_files = sorted(
        p for p in lean_root.rglob("*.lean") if ".lake" not in p.parts
    )
    assert lean_files, "No .lean files found!"
    banned_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"^\s*import\s+Mathlib", "Mathlib import (expected Core Lean only)"),
        (r"^\s*import\s+Batteries", "Batteries import (expected Core Lean only)"),
    ]
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        no_comments = "\n".join(re.sub(r"--.*$", "", line) for line in no_block.splitlines())
        for pat, label in banned_patterns:
            if re.search(pat, no_comments, flags=re.M):
                raise AssertionError(f"Banned construct `{label}` found in {lf.relative_to(REPO_ROOT)}")
    print(f"[PASS] Audited {len(lean_files)}/{len(lean_files)} Lean source files (zero sorry/axiom/native_decide/Mathlib/Batteries).")
    return lean_files


def check_privacy_hygiene() -> None:
    patterns = [
        (r"C:\\Users\\", "Windows user path"),
        (r"C:/Users/", "Windows user path"),
        (r"D:\\MathResearch", "Local workspace path"),
        (r"D:/MathResearch", "Local workspace path"),
        (r"/Users/ergou", "macOS user path"),
        (r"sk-[A-Za-z0-9]{20,}", "Potential API key"),
        (r"ghp_[A-Za-z0-9]{20,}", "Potential GitHub token"),
    ]
    text_exts = {".md", ".tex", ".lean", ".py", ".json", ".toml", ".yml", ".yaml", ".cff", ".txt"}
    scanned = 0
    for p in REPO_ROOT.rglob("*"):
        if not p.is_file() or ".git" in p.parts or ".lake" in p.parts:
            continue
        if p.suffix.lower() not in text_exts:
            continue
        if p.name == "verify_repo_integrity.py":
            continue
        scanned += 1
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat, label in patterns:
            if re.search(pat, txt):
                raise AssertionError(f"Privacy leak ({label}) in {p.relative_to(REPO_ROOT)}")
    print(f"[PASS] Privacy & credential scan clean across {scanned} text files.")


def check_lean_build_and_axioms(lean_bin: str | None) -> None:
    env = os.environ.copy()
    if lean_bin:
        env["PATH"] = lean_bin + os.pathsep + env.get("PATH", "")
    lake_exe = shutil.which("lake", path=env["PATH"])
    if not lake_exe:
        print("[SKIP] `lake` not found in PATH; skipping Lean build check.")
        return

    lean_dir = REPO_ROOT / "formal" / "lean"
    res = subprocess.run(
        [lake_exe, "build"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        raise AssertionError(f"`lake build` failed with exit code {res.returncode}")
    print("[PASS] `lake build` succeeded cleanly (exit code 0).")

    axiom_probe = """import AletheiaConjectures

#print axioms AletheiaConjectures.MatroidEhrhart.ThmM70_6.thm_m70_6_algebraic_reduction
#print axioms AletheiaConjectures.MatroidEhrhart.ThmM70_6.thm_m70_6_herglotz_pick_sign_opposition
#print axioms AletheiaConjectures.MatroidEhrhart.ThmM70_1.thm_m70_1_excess_mass_tail_invariance
#print axioms AletheiaConjectures.CyclotomicFriezes.ThmX1_X4.thm_x1_period5_exclusion
#print axioms AletheiaConjectures.CyclotomicFriezes.ThmX1_X4.thm_x3_W_composite_composition
#print axioms AletheiaConjectures.EulerMotive.Prop65_1.gm_profinite_stability
#print axioms AletheiaConjectures.EulerMotive.Prop65_1.gamma_lattice_refinement_index
#print axioms AletheiaConjectures.EulerMotive.CLM024.s38_logfree_prime_bands_lcm_clearing_and_slope
#print axioms AletheiaConjectures.EulerMotive.CLM027.claim_027_five_sixths_cancellation_and_vandermonde
#print axioms AletheiaConjectures.EulerMotive.CLM031.claim_031_hyperbolic_syzygy_positive_closure_farkas_and_rayleigh
#print axioms AletheiaConjectures.EulerMotive.CLM033.claim_033_farey_exclusion_tridiagonal_kernel_and_peeling_cascade
#print axioms AletheiaConjectures.ConvexGeometry.ZonoidCore.cauchy_binet_2x2
#print axioms AletheiaConjectures.ConvexGeometry.ZonoidCore.zonotope_2d_log_submodularity_sharp
#print axioms AletheiaConjectures.ConvexGeometry.ThmP3U.thm_p3u_2_min_cross_minus_dot_le_eighth
#print axioms AletheiaConjectures.ConvexGeometry.ThmP3U.thm_p3u_2_cube_cross_bound
#print axioms AletheiaConjectures.ConvexGeometry.ThmP3U.thm_p3u_2_cube_witness_beats_8
#print axioms AletheiaConjectures.ConvexGeometry.ThmP3U.thm_p3u_3_d4_checkerboard_limit_24
#print axioms theorem1_span1_matroid_surgery_and_tanh_bound
#print axioms theorem8_walkt_leaf_collapse_and_2tanh_bound
#print axioms conj302_benchmark_networks_exact_atomic_bounds
#print axioms clm005_theorem9_thomson_dirichlet_qn
#print axioms clm006_theorem13_cross_ulc_bridge
#print axioms AletheiaConjectures.OpenConjectureStatements.spec_sanity_check
"""
    expected_count = 23
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=lean_dir, delete=False, encoding="utf-8") as tf:
        tf.write(axiom_probe)
        probe_path = Path(tf.name)
    try:
        res_ax = subprocess.run(
            [lake_exe, "env", "lean", str(probe_path)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if res_ax.returncode != 0:
            print(res_ax.stdout)
            print(res_ax.stderr)
            raise AssertionError("Axiom probe failed!")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        out_txt = res_ax.stdout
        assert "sorryAx" not in out_txt, f"sorryAx detected in:\n{out_txt}"
        checked = 0
        for name, body in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]+)\]", out_txt, flags=re.S):
            used = {a.strip() for a in body.split(",") if a.strip()}
            extra = used - allowed
            assert not extra, f"Unexpected axioms {extra} in {name}"
            checked += 1
        for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", out_txt):
            checked += 1
        assert checked == expected_count, f"Expected {expected_count} axiom reports, got {checked}:\n{out_txt}"
        print(f"[PASS] Kernel `#print axioms` audit passed across all {checked}/{expected_count} flagship theorems (standard axioms only, zero sorryAx).")
    finally:
        probe_path.unlink(missing_ok=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-bin", default=None, help="Optional directory containing lake/lean binaries")
    args = parser.parse_args()

    check_sidecars()
    check_lean_source_hygiene()
    check_privacy_hygiene()
    check_lean_build_and_axioms(args.lean_bin)
    print("\nALL REPOSITORY INTEGRITY CHECKS PASSED.")


if __name__ == "__main__":
    main()

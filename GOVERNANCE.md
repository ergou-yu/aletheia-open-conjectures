# Epistemic Governance & Audit Protocol

This repository publishes research outputs produced under the **Aletheia Conjecture Discovery & Formal Audit Protocol**. Every artifact adheres to four strict, machine-checkable rules:

## 1. Strict Separation of Status Flags
- **`machine_verified = True` applies ONLY to exact Lean 4 `theorem` declarations inside `formal/lean/`** that compile cleanly under `leanprover/lean4:v4.29.1` with zero `sorry`, zero custom axioms, zero `native_decide`, and zero non-Core (`Mathlib` / `Batteries`) imports.
- **`machine_verified = False` and `release_eligible = False` apply to ALL 15 active open conjectures in `conjectures/01..04/`**. A kernel-verified structural lemma, asymptotic limit (e.g., `THM-M70-6` or `CLM-006`), or type-checked `Prop` specification (`OpenConjectureStatements.lean`) never certifies the associated open conjecture.
- **Proved theorems, externally resolved conjectures, and Lakatos self-refutations (`CRF2`)** are never left in the active open-conjecture tier:
  - If an isolated debate round produces a short unconditional proof (e.g., `CONJ-701` → `THM-M70-6`, or `CONJ-945` → `THM-P3U-2..3`), the candidate is killed as an open conjecture (`Zone D`) and moved to `proved_structural_theorems`.
  - If an external solution proves a previously active conjecture (as occurred on 2026-12-24 22:35 for `CONJ-941-r1` via Lehmer sequences and Bilu–Hanrot–Voutier 2001), it is immediately moved to `conjectures/resolved-externally/` while preserving any independently proved Lean 4 obstruction modules.

## 2. Witness-Beats-Rhetoric Anti-Inflation Valuation
Each candidate is evaluated independently across six unaveraged axes `(V1..V6)` (0–2 each, total `/12`) after freezing a SHA-256-bound `Stage2aFactDossier`:
- Concrete counterexamples, explicit proofs, or literature overlaps automatically override optimistic advocacy.
- Any conjecture with `V4 = 1` (bounded program impact) is capped at `SERIOUS_CONJECTURE` (Zone B) and never inflated to `PROGRAM_ANCHOR`.
- Same-provider isolated Red/Blue subagent debates explicitly record `cross_provider_verified = False` inside `bundles/*.json`; only genuine multi-provider evaluations (e.g., GPT-6.2 Astra $\times$ Gemini 4 Neon / Claude Opus 5.5 in Euler-$\gamma$ Sprints #38–#52) set `cross_provider_verified = True`.

## 3. Core Lean 4 Trusted Computing Base (Gate K)
All Lean formalizations in `formal/lean/` target **Core Lean 4.29.1 only** (`Init` / `Lean.Elab.Tactic.*`):
- Zero third-party package dependencies (no Mathlib, no Batteries, no custom C FFI, no unverified Lake scripts).
- Every public flagship theorem passes `#print axioms` verification inside `verification/verify_repo_integrity.py`, permitting only `{propext, Classical.choice, Quot.sound}`.

## 4. Cryptographic Reproducibility
- Every conjecture dossier (`.tex` / `.pdf`) and every discovery portfolio JSON in `bundles/` carries a `.sha256` sidecar checked by `verification/verify_repo_integrity.py` and GitHub Actions CI.
- Scoped literature searches (Gate C) establish non-overlap within the searched corpus and are never claimed as certificates of global unsolvedness.

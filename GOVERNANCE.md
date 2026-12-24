# Epistemic Governance & Audit Protocol

This repository publishes research outputs produced under the **Aletheia Conjecture Discovery & Formal Audit Protocol**. Every artifact adheres to four strict, machine-checkable rules:

## 1. Strict Separation of Status Flags
- **`machine_verified = True` applies ONLY to exact Lean 4 theorems inside `formal/lean/`** that compile cleanly under `leanprover/lean4:v4.29.1` with zero `sorry`, zero custom axioms, zero `native_decide`, and zero non-Core (`Mathlib`) imports.
- **`machine_verified = False` and `release_eligible = False` apply to ALL 11 open conjectures in `conjectures/`**. A kernel-verified structural lemma or asymptotic limit (e.g., `THM-M70-6` or `CLM-006`) never certifies the associated open conjecture.
- **Proved theorems & Lakatos self-refutations (`CRF2`)** are never left in the open-conjecture tier; if an isolated debate round produces a short unconditional proof (as occurred for `CONJ-701` → `THM-M70-6`), the candidate is killed as an open conjecture (`Zone D`) and moved to `proved_structural_theorems`.

## 2. Witness-Beats-Rhetoric Anti-Inflation Valuation
Each candidate is evaluated independently across six unaveraged axes `(V1..V6)` (0–2 each, total `/12`) after freezing a SHA-256-bound `Stage2aFactDossier`:
- Concrete counterexamples, explicit proofs, or literature overlaps automatically override optimistic advocacy.
- Any conjecture with `V4 = 1` (bounded program impact) is capped at `SERIOUS_CONJECTURE` (Zone B) and never inflated to `PROGRAM_ANCHOR`.
- Same-provider isolated Red/Blue subagent debates explicitly record `cross_provider_verified = False` inside `bundles/*.json`; only genuine multi-provider evaluations set `cross_provider_verified = True`.

## 3. Core Lean 4 Trusted Computing Base (Gate K)
All Lean formalizations in `formal/lean/` target **Core Lean 4.29.1 only** (`Init` / `Lean.Elab.Tactic.*`):
- Zero third-party package dependencies (no Mathlib, no custom C FFI, no unverified Lake scripts).
- Every public theorem passes `#print axioms` verification inside `verification/verify_repo_integrity.py`, permitting only `{propext, Classical.choice, Quot.sound}`.

## 4. Cryptographic Reproducibility
- Every conjecture dossier (`.tex` / `.pdf`) and every discovery portfolio JSON in `bundles/` carries a `.sha256` sidecar checked by `verification/verify_repo_integrity.py` and GitHub Actions CI.
- Scoped literature searches (Gate C) establish non-overlap within the searched corpus and are never claimed as certificates of global unsolvedness.

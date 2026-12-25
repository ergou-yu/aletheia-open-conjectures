import AletheiaConjectures.MatroidEhrhart.ThmM70_1_Rank2ExcessMass
import AletheiaConjectures.EulerMotive.Prop65_1_CongruenceLattice
import AletheiaConjectures.CyclotomicFriezes.ThmX1_X4_KFriezeObstruction

/-!
# Open Conjecture Formal Specifications (Type-Checked `Prop` Predicates Only)

This module provides unambiguous, kernel type-checked Lean 4.29.1 **statement predicates**
(`def ... : Prop`) for flagship mathematical conjectures archived in this repository.

## Strict Epistemic Boundary
- Every definition here is a **proposition (`Prop`)**, NEVER an `axiom` and NEVER proved
  with `sorry`.
- Including a conjecture specification here means **only** that its mathematical statement
  type-checks cleanly in Core Lean 4.29.1 — NEVER that the conjecture has been proved.
- Exception clearly marked in-line: `CONJ_941_r1_PrimeWidthKFrieze_Statement` was
  independently discovered on 2026-12-24 and subsequently resolved externally on the same
  day (`PROVED_EXTERNALLY`) via Lehmer sequences and the Bilu–Hanrot–Voutier (2001)
  primitive prime divisor theorem; its specification is retained for historical completeness.
-/

namespace AletheiaConjectures.OpenConjectureStatements

open AletheiaConjectures.MatroidEhrhart.ThmM70_1
open AletheiaConjectures.EulerMotive.Prop65_1
open AletheiaConjectures.CyclotomicFriezes.ThmX1_X4

/-- Integer power helper for polynomial evaluation. -/
def intPowNat (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPowNat a n * a

/--
Exact homogeneous polynomial evaluation (cleared rational denominator `q^deg * P(p/q)`):
`evalIntPolyHom coeffs p q` evaluates `∑_k coeffs[k] * p^k * q^{deg - k}`.
-/
def evalIntPolyHomAux (p q deg : Int) : Nat → List Int → Int
  | _, [] => 0
  | k, c :: rest =>
      c * intPowNat p k * intPowNat q (deg.toNat - k) +
      evalIntPolyHomAux p q deg (k + 1) rest

def evalIntPolyHom (coeffs : List Int) (p q : Int) : Int :=
  evalIntPolyHomAux p q (coeffs.length - 1 : Nat) 0 coeffs

/--
Discrete real-rootedness certificate predicate via rational sign-change mesh:
a degree-`d` polynomial `coeffs` (length `d + 1`) admits `d + 1` strictly ordered rational
points `p_0/q_0 < p_1/q_1 < ... < p_d/q_d` at which `P` strictly alternates sign
(guaranteeing `d` distinct real roots by the Intermediate Value Theorem).
-/
def HasDistinctRealRootsBySignChanges (coeffs : List Int) : Prop :=
  ∃ (pts : List (Int × Nat)),
    pts.length = coeffs.length ∧
    (∀ i, (h1 : i < pts.length) → (h2 : i + 1 < pts.length) →
      let pt1 := pts[i]'h1
      let pt2 := pts[i + 1]'h2
      0 < pt1.2 ∧ 0 < pt2.2 ∧
      pt1.1 * (pt2.2 : Int) < pt2.1 * (pt1.2 : Int) ∧
      evalIntPolyHom coeffs pt1.1 (pt1.2 : Int) *
      evalIntPolyHom coeffs pt2.1 (pt2.2 : Int) < 0)

/-- Full coefficient list `[h*_0, h*_1, ..., h*_d]` of the rank-2 matroid `h*`-polynomial. -/
def hstarRank2Coeffs (classes : List Nat) : List Int :=
  let n := listSum classes
  (List.range (n / 2 + 1)).map (fun k => hstarRank2 classes k)

/--
Formal statement predicate for the `s = 5` Isolated Real-Rooted Island part of **`CONJ-702`**
(OPEN CONJECTURE, `machine_verified = False`, `release_eligible = False`):
For every rank-2 paving matroid `M_2(head ++ [b, c])` with total excess mass
`listSum head = 5`, `∀ a ∈ head, 1 ≤ a ∧ a ≤ b`, and `b ≤ c`, the Ehrhart `h*`-polynomial
has exclusively real roots (stated here in the strict sign-change separation form).
-/
def CONJ_702_ExcessMass5Island_Statement : Prop :=
  ∀ (head : List Nat) (b c : Nat),
    listSum head = 5 →
    (∀ a ∈ head, 1 ≤ a ∧ a ≤ b) →
    b ≤ c →
    HasDistinctRealRootsBySignChanges (hstarRank2Coeffs (head ++ [b, c]))

/--
Formal statement predicate for **`CONJ-930`** (OPEN CONJECTURE, `machine_verified = False`,
`release_eligible = False`):
Sharp Borel–Cantelli profinite spectral flatness of the Euler `p`-adic congruence lattices
`Γ_m = {(B, A) ∈ Z^2 : m! ∣ (A - G_m * B)}`.
Stated in cleared integer-power form: for every rational slack `1/K` (`K ≥ 1`), for all
sufficiently large `m`, every nonzero lattice vector `(B, A) ∈ Γ_m` satisfies
`(B^2 + A^2)^K ≥ (m!)^{K - 1}`, i.e., `λ_1(Γ_m) ≥ (m!)^{1/2 - 1/(2K)}`
(`liminf log λ_1(Γ_m) / log(m!) ≥ 1/2`, matching Minkowski's upper bound `1/2`).
-/
def CONJ_930_EulerCongruenceLatticeFlatness_Statement : Prop :=
  ∀ (K : Nat), 1 ≤ K →
    ∃ (M0 : Nat), ∀ (m : Nat), M0 ≤ m →
      ∀ (B A : Int),
        InGammaLattice m B A →
        (B ≠ 0 ∨ A ≠ 0) →
        ((Int.natAbs B * Int.natAbs B + Int.natAbs A * Int.natAbs A) ^ K : Nat)
          ≥ (fact m) ^ (K - 1)

/--
Formal statement predicate for **`CONJ-941-r1`** (**RESOLVED EXTERNALLY** on 2026-12-24 via
Lehmer sequences `R_{2N} = R_N S_N` and the Bilu–Hanrot–Voutier 2001 primitive prime
divisor theorem; retained as the exact formal specification of the cyclotomic Thue equation):
For every odd prime `ℓ = 2*d + 1 ≥ 11` (`d ≥ 5`), there exist no positive coprime integers
`p, q` in the positivity window (`Wseq p q k > 0` for all `k < d`, and `p < 2*q`)
satisfying the real-cyclotomic norm-1 equation `|Wseq p q d| = 1`.
-/
def CONJ_941_r1_PrimeWidthKFrieze_Statement : Prop :=
  ∀ (d : Nat), 5 ≤ d →
    (∀ a b : Nat, 2 ≤ a → 2 ≤ b → a * b ≠ 2 * d + 1) →
    ∀ (p q : Int),
      1 ≤ q → 1 ≤ p → p < 2 * q →
      (∀ k : Nat, k < d → 0 < Wseq p q k) →
      Wseq p q d ≠ 1 ∧ Wseq p q d ≠ -1

/--
Kernel-verified sanity check confirming the `s = 5` partition `[1, 1, 1, 1, 1]` has
excess mass `5` and `hstarRank2Coeffs` computes the expected length-8 coefficient vector
on `M_2(1, 1, 1, 1, 1, 5, 5)` (`n = 15`, `deg = 7`).
-/
theorem spec_sanity_check :
    listSum [1, 1, 1, 1, 1] = 5 ∧
    (hstarRank2Coeffs [1, 1, 1, 1, 1, 5, 5]).length = 8 := by
  decide

end AletheiaConjectures.OpenConjectureStatements

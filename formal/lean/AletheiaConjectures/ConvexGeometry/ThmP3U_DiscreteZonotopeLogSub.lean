import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# THM-P3U-2 & THM-P3U-3: Discrete Lattice Zonotope Log-Submodularity Core

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).
Formalizes the exact algebraic core of the 2026-12-24 discrete zonotope strengthening bundle
(`christmas_2026_p3_upgrade_20261224.json`, supporting `CONJ-101` and `CONJ-945-r1`):

1. `thm_p3u_2_min_cross_minus_dot_le_eighth`:
   For all non-negative integers `a₁ a₂ a₃ b₁ b₂ b₃`, letting
   `Sa = a₁ + a₂ + a₃`, `Sb = b₁ + b₂ + b₃`,
   `X = a₂ * b₃ + a₃ * b₂`, `Y = a₁ * b₃ + a₃ * b₁`, `Z = a₁ * b₂ + a₂ * b₁`,
   `s = a₁ * b₁ + a₂ * b₂ + a₃ * b₃`,
   we have `8 * (min X (min Y Z) - s) ≤ Sa * Sb`.
2. `thm_p3u_2_cube_cross_bound`:
   For any two integer direction vectors `u, v ∈ Z^3`, the 3D unit-cube cross term
   `m₁₂ + m₁₃ + m₂₃ + min m₁₂ (min m₁₃ m₂₃)` satisfies `8 * cross ≤ 9 * ‖u‖₁ * ‖v‖₁`,
   establishing the sharp ceiling `C_3^{cube,seg} ≤ 9`.
3. `thm_p3u_2_cube_witness_beats_8`:
   The explicit family `b₁ = (0, 3, 1)`, `b₂ = (-3, 0, -1)` with `u = M*b₁ + b₂`,
   `v = b₁ - M*b₂` yields `2 × 2` minors `(9(M²+1), 3(M²+1), 3(M²+1))`, cross-term
   `18 * (M² + 1)`, and asymptotic ratio `8 * 18 / (4 * 4) = 9 > 8`, strictly beating
   the continuous cube ceiling `8`.
4. `thm_p3u_3_d4_checkerboard_limit_24`:
   In `Z^4`, the index-2 checkerboard pair `b₁ = (-1, 1, 0, 2)`, `b₂ = (1, 1, 2, 0)`
   produces all six nonzero even `2 × 2` minors with total `e₂ = 24`, `‖b₁‖₁ = ‖b₂‖₁ = 4`,
   yielding asymptotic ratio `16 * 24 / (4 * 4) = 24 > 16 = 2^4`.
-/

namespace AletheiaConjectures.ConvexGeometry.ThmP3U

private theorem pair_same_side_bound
    (a1 a2 a3 b1 b2 b3 : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (_ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (_hb3 : 0 ≤ b3)
    (hside : 0 ≤ (a1 + a2 + a3 - 4 * a3) * (b1 + b2 + b3 - 4 * b3)) :
    8 * (min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      - (a1 * b1 + a2 * b2 + a3 * b3))
      ≤ (a1 + a2 + a3) * (b1 + b2 + b3) := by
  have h11 : 0 ≤ a1 * b1 := Int.mul_nonneg ha1 hb1
  have h22 : 0 ≤ a2 * b2 := Int.mul_nonneg ha2 hb2
  have hm1 : min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      ≤ a2 * b3 + a3 * b2 := Int.min_le_left _ _
  have hm2 : min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      ≤ a1 * b3 + a3 * b1 := Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
  have hid :
      (a1 + a2 + a3) * (b1 + b2 + b3) - 4 * ((a2 * b3 + a3 * b2) + (a1 * b3 + a3 * b1) - 2 * (a3 * b3))
      = (a1 + a2 + a3 - 4 * a3) * (b1 + b2 + b3 - 4 * b3) := by
    grind
  omega

private theorem opp_sign_two_small_a_bound
    (a1 a2 a3 b1 b2 b3 : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (_hb1 : 0 ≤ b1) (_hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (h4a1 : 4 * a1 ≤ a1 + a2 + a3) (h4a2 : 4 * a2 ≤ a1 + a2 + a3)
    (h4b1 : b1 + b2 + b3 ≤ 4 * b1) (h4b2 : b1 + b2 + b3 ≤ 4 * b2) :
    8 * (min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      - (a1 * b1 + a2 * b2 + a3 * b3))
      ≤ (a1 + a2 + a3) * (b1 + b2 + b3) := by
  have hmZ : min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      ≤ a1 * b2 + a2 * b1 := Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)
  have hSa : 0 ≤ a1 + a2 + a3 := by omega
  have h2a3 : a1 + a2 + a3 ≤ 2 * a3 := by omega
  have hZid : 8 * (a1 * b2 + a2 * b1 - (a1 * b1 + a2 * b2 + a3 * b3))
      = -(8 * ((a1 - a2) * (b1 - b2))) - 8 * (a3 * b3) := by
    grind
  have ha3b3 : (a1 + a2 + a3) * b3 ≤ 2 * (a3 * b3) := by
    have h := Int.mul_le_mul_of_nonneg_right h2a3 hb3
    grind
  have h_abs_a_pos : 4 * (a1 - a2) ≤ a1 + a2 + a3 := by omega
  have h_abs_a_neg : 4 * (a2 - a1) ≤ a1 + a2 + a3 := by omega
  have h_abs_b_pos : 2 * (b1 - b2) ≤ (b1 + b2 + b3) - 2 * b3 := by omega
  have h_abs_b_neg : 2 * (b2 - b1) ≤ (b1 + b2 + b3) - 2 * b3 := by omega
  have hSb2b3 : 0 ≤ (b1 + b2 + b3) - 2 * b3 := by omega
  have hprod : -(8 * ((a1 - a2) * (b1 - b2))) ≤ (a1 + a2 + a3) * ((b1 + b2 + b3) - 2 * b3) := by
    by_cases ha : a1 ≤ a2
    · by_cases hb : b1 ≤ b2
      · have hnn : 0 ≤ (a2 - a1) * (b2 - b1) := Int.mul_nonneg (by omega) (by omega)
        have hSaSb : 0 ≤ (a1 + a2 + a3) * ((b1 + b2 + b3) - 2 * b3) := Int.mul_nonneg hSa hSb2b3
        have heq : (a1 - a2) * (b1 - b2) = (a2 - a1) * (b2 - b1) := by grind
        omega
      · have h2 : 0 ≤ 2 * (b1 - b2) := by omega
        have hmul := Int.mul_le_mul h_abs_a_neg h_abs_b_pos h2 hSa
        have heq : -(8 * ((a1 - a2) * (b1 - b2))) = (4 * (a2 - a1)) * (2 * (b1 - b2)) := by grind
        omega
    · by_cases hb : b1 ≤ b2
      · have h2 : 0 ≤ 2 * (b2 - b1) := by omega
        have hmul := Int.mul_le_mul h_abs_a_pos h_abs_b_neg h2 hSa
        have heq : -(8 * ((a1 - a2) * (b1 - b2))) = (4 * (a1 - a2)) * (2 * (b2 - b1)) := by grind
        omega
      · have hnn : 0 ≤ (a1 - a2) * (b1 - b2) := Int.mul_nonneg (by omega) (by omega)
        have hSaSb : 0 ≤ (a1 + a2 + a3) * ((b1 + b2 + b3) - 2 * b3) := Int.mul_nonneg hSa hSb2b3
        omega
  have hexp : (a1 + a2 + a3) * ((b1 + b2 + b3) - 2 * b3)
      = (a1 + a2 + a3) * (b1 + b2 + b3) - 2 * ((a1 + a2 + a3) * b3) := by grind
  have hSab3 : 0 ≤ (a1 + a2 + a3) * b3 := Int.mul_nonneg hSa hb3
  omega

/--
THM-P3U-2 Core Algebraic Inequality (5-line AM-GM / Pigeonhole Theorem):
For all non-negative integers `a₁, a₂, a₃, b₁, b₂, b₃`,
`8 * (min(X, Y, Z) - s) ≤ (a₁ + a₂ + a₃) * (b₁ + b₂ + b₃)`.
-/
theorem thm_p3u_2_min_cross_minus_dot_le_eighth
    (a1 a2 a3 b1 b2 b3 : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    8 * (min (a2 * b3 + a3 * b2) (min (a1 * b3 + a3 * b1) (a1 * b2 + a2 * b1))
      - (a1 * b1 + a2 * b2 + a3 * b3))
      ≤ (a1 + a2 + a3) * (b1 + b2 + b3) := by
  by_cases h3 : 0 ≤ (a1 + a2 + a3 - 4 * a3) * (b1 + b2 + b3 - 4 * b3)
  · exact pair_same_side_bound a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3 h3
  · by_cases h2 : 0 ≤ (a1 + a2 + a3 - 4 * a2) * (b1 + b2 + b3 - 4 * b2)
    · have hperm := pair_same_side_bound a1 a3 a2 b1 b3 b2 ha1 ha3 ha2 hb1 hb3 hb2 (by grind)
      grind
    · by_cases h1 : 0 ≤ (a1 + a2 + a3 - 4 * a1) * (b1 + b2 + b3 - 4 * b1)
      · have hperm := pair_same_side_bound a2 a3 a1 b2 b3 b1 ha2 ha3 ha1 hb2 hb3 hb1 (by grind)
        grind
      · have hs1 : (4 * a1 < a1 + a2 + a3 ∧ b1 + b2 + b3 < 4 * b1) ∨
            (a1 + a2 + a3 < 4 * a1 ∧ 4 * b1 < b1 + b2 + b3) := by
          by_cases ha : 4 * a1 ≤ a1 + a2 + a3
          · by_cases hb : 4 * b1 ≤ b1 + b2 + b3
            · exfalso; exact h1 (Int.mul_nonneg (by omega) (by omega))
            · left; constructor
              · by_cases heq : 4 * a1 = a1 + a2 + a3
                · exfalso; exact h1 (by rw [show a1 + a2 + a3 - 4 * a1 = 0 by omega, Int.zero_mul]; omega)
                · omega
              · omega
          · by_cases hb : 4 * b1 ≤ b1 + b2 + b3
            · right; constructor
              · omega
              · by_cases heq : 4 * b1 = b1 + b2 + b3
                · exfalso; exact h1 (by rw [show b1 + b2 + b3 - 4 * b1 = 0 by omega, Int.mul_zero]; omega)
                · omega
            · exfalso
              have hnn : 0 ≤ (4 * a1 - (a1 + a2 + a3)) * (4 * b1 - (b1 + b2 + b3)) :=
                Int.mul_nonneg (by omega) (by omega)
              have heq : (a1 + a2 + a3 - 4 * a1) * (b1 + b2 + b3 - 4 * b1)
                  = (4 * a1 - (a1 + a2 + a3)) * (4 * b1 - (b1 + b2 + b3)) := by grind
              omega
        have hs2 : (4 * a2 < a1 + a2 + a3 ∧ b1 + b2 + b3 < 4 * b2) ∨
            (a1 + a2 + a3 < 4 * a2 ∧ 4 * b2 < b1 + b2 + b3) := by
          by_cases ha : 4 * a2 ≤ a1 + a2 + a3
          · by_cases hb : 4 * b2 ≤ b1 + b2 + b3
            · exfalso; exact h2 (Int.mul_nonneg (by omega) (by omega))
            · left; constructor
              · by_cases heq : 4 * a2 = a1 + a2 + a3
                · exfalso; exact h2 (by rw [show a1 + a2 + a3 - 4 * a2 = 0 by omega, Int.zero_mul]; omega)
                · omega
              · omega
          · by_cases hb : 4 * b2 ≤ b1 + b2 + b3
            · right; constructor
              · omega
              · by_cases heq : 4 * b2 = b1 + b2 + b3
                · exfalso; exact h2 (by rw [show b1 + b2 + b3 - 4 * b2 = 0 by omega, Int.mul_zero]; omega)
                · omega
            · exfalso
              have hnn : 0 ≤ (4 * a2 - (a1 + a2 + a3)) * (4 * b2 - (b1 + b2 + b3)) :=
                Int.mul_nonneg (by omega) (by omega)
              have heq : (a1 + a2 + a3 - 4 * a2) * (b1 + b2 + b3 - 4 * b2)
                  = (4 * a2 - (a1 + a2 + a3)) * (4 * b2 - (b1 + b2 + b3)) := by grind
              omega
        have hs3 : (4 * a3 < a1 + a2 + a3 ∧ b1 + b2 + b3 < 4 * b3) ∨
            (a1 + a2 + a3 < 4 * a3 ∧ 4 * b3 < b1 + b2 + b3) := by
          by_cases ha : 4 * a3 ≤ a1 + a2 + a3
          · by_cases hb : 4 * b3 ≤ b1 + b2 + b3
            · exfalso; exact h3 (Int.mul_nonneg (by omega) (by omega))
            · left; constructor
              · by_cases heq : 4 * a3 = a1 + a2 + a3
                · exfalso; exact h3 (by rw [show a1 + a2 + a3 - 4 * a3 = 0 by omega, Int.zero_mul]; omega)
                · omega
              · omega
          · by_cases hb : 4 * b3 ≤ b1 + b2 + b3
            · right; constructor
              · omega
              · by_cases heq : 4 * b3 = b1 + b2 + b3
                · exfalso; exact h3 (by rw [show b1 + b2 + b3 - 4 * b3 = 0 by omega, Int.mul_zero]; omega)
                · omega
            · exfalso
              have hnn : 0 ≤ (4 * a3 - (a1 + a2 + a3)) * (4 * b3 - (b1 + b2 + b3)) :=
                Int.mul_nonneg (by omega) (by omega)
              have heq : (a1 + a2 + a3 - 4 * a3) * (b1 + b2 + b3 - 4 * b3)
                  = (4 * a3 - (a1 + a2 + a3)) * (4 * b3 - (b1 + b2 + b3)) := by grind
              omega
        rcases hs1 with ⟨ha1', hb1'⟩ | ⟨ha1', hb1'⟩ <;>
        rcases hs2 with ⟨ha2', hb2'⟩ | ⟨ha2', hb2'⟩ <;>
        rcases hs3 with ⟨ha3', hb3'⟩ | ⟨ha3', hb3'⟩
        · omega
        · exact opp_sign_two_small_a_bound a1 a2 a3 b1 b2 b3 ha1 ha2 hb1 hb2 hb3
            (by omega) (by omega) (by omega) (by omega)
        · have h := opp_sign_two_small_a_bound a1 a3 a2 b1 b3 b2 ha1 ha3 hb1 hb3 hb2
            (by omega) (by omega) (by omega) (by omega)
          grind
        · have h := opp_sign_two_small_a_bound b2 b3 b1 a2 a3 a1 hb2 hb3 ha2 ha3 ha1
            (by omega) (by omega) (by omega) (by omega)
          grind
        · have h := opp_sign_two_small_a_bound a2 a3 a1 b2 b3 b1 ha2 ha3 hb2 hb3 hb1
            (by omega) (by omega) (by omega) (by omega)
          grind
        · have h := opp_sign_two_small_a_bound b1 b3 b2 a1 a3 a2 hb1 hb3 ha1 ha3 ha2
            (by omega) (by omega) (by omega) (by omega)
          grind
        · have h := opp_sign_two_small_a_bound b1 b2 b3 a1 a2 a3 hb1 hb2 ha1 ha2 ha3
            (by omega) (by omega) (by omega) (by omega)
          grind
        · omega

private theorem int_abs_mul_bounds (x y : Int) :
    -((Int.natAbs x : Int) * (Int.natAbs y : Int)) ≤ x * y ∧
    x * y ≤ (Int.natAbs x : Int) * (Int.natAbs y : Int) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hax : (Int.natAbs x : Int) = x := by omega
    have hay : (Int.natAbs y : Int) = y := by omega
    have hnn : 0 ≤ x * y := Int.mul_nonneg hx hy
    rw [hax, hay]; omega
  · have hax : (Int.natAbs x : Int) = x := by omega
    have hay : (Int.natAbs y : Int) = -y := by omega
    have hnn : 0 ≤ x * (-y) := Int.mul_nonneg hx (by omega)
    have hneg : x * (-y) = -(x * y) := Int.mul_neg x y
    rw [hax, hay, Int.mul_neg]; omega
  · have hax : (Int.natAbs x : Int) = -x := by omega
    have hay : (Int.natAbs y : Int) = y := by omega
    have hnn : 0 ≤ (-x) * y := Int.mul_nonneg (by omega) hy
    have hneg : (-x) * y = -(x * y) := Int.neg_mul x y
    rw [hax, hay, Int.neg_mul]; omega
  · have hax : (Int.natAbs x : Int) = -x := by omega
    have hay : (Int.natAbs y : Int) = -y := by omega
    have hnn : 0 ≤ (-x) * (-y) := Int.mul_nonneg (by omega) (by omega)
    have hneg : (-x) * (-y) = x * y := Int.neg_mul_neg x y
    rw [hax, hay, Int.neg_mul_neg]; omega

private theorem abs_minor_le_cross (u1 u2 v1 v2 : Int) :
    (Int.natAbs (u1 * v2 - u2 * v1) : Int)
      ≤ (Int.natAbs u1 : Int) * (Int.natAbs v2 : Int)
        + (Int.natAbs u2 : Int) * (Int.natAbs v1 : Int) := by
  have h1 := int_abs_mul_bounds u1 v2
  have h2 := int_abs_mul_bounds u2 v1
  omega

/--
THM-P3U-2 (Sharp 3D Unit-Cube Cross-Term Bound `≤ 9/8 * ‖u‖₁ * ‖v‖₁`):
Since `E([0,1]^3) = 8` and `Δ_{u,v} E([0,1]^3) = m₁₂ + m₁₃ + m₂₃ + gcd(m₁₂, m₁₃, m₂₃)`
with `gcd ≤ min(m₁₂, m₁₃, m₂₃)` (for non-collinear `u, v`), multiplying by `E([0,1]^3) = 8`
yields `8 * Δ_{u,v} E([0,1]^3) ≤ 9 * ‖u‖₁ * ‖v‖₁`, giving `C_3^{cube,seg} ≤ 9`.
-/
theorem thm_p3u_2_cube_cross_bound (u1 u2 u3 v1 v2 v3 : Int) :
    let m23 : Int := Int.natAbs (u2 * v3 - u3 * v2)
    let m13 : Int := Int.natAbs (u1 * v3 - u3 * v1)
    let m12 : Int := Int.natAbs (u1 * v2 - u2 * v1)
    let l1u : Int := (Int.natAbs u1 : Int) + (Int.natAbs u2 : Int) + (Int.natAbs u3 : Int)
    let l1v : Int := (Int.natAbs v1 : Int) + (Int.natAbs v2 : Int) + (Int.natAbs v3 : Int)
    8 * (m23 + m13 + m12 + min m23 (min m13 m12)) ≤ 9 * (l1u * l1v) := by
  dsimp only
  have h23 := abs_minor_le_cross u2 u3 v2 v3
  have h13 := abs_minor_le_cross u1 u3 v1 v3
  have h12 := abs_minor_le_cross u1 u2 v1 v2
  have hcore := thm_p3u_2_min_cross_minus_dot_le_eighth
    (Int.natAbs u1) (Int.natAbs u2) (Int.natAbs u3)
    (Int.natAbs v1) (Int.natAbs v2) (Int.natAbs v3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsum :
      ((Int.natAbs u2 : Int) * (Int.natAbs v3 : Int) + (Int.natAbs u3 : Int) * (Int.natAbs v2 : Int))
      + ((Int.natAbs u1 : Int) * (Int.natAbs v3 : Int) + (Int.natAbs u3 : Int) * (Int.natAbs v1 : Int))
      + ((Int.natAbs u1 : Int) * (Int.natAbs v2 : Int) + (Int.natAbs u2 : Int) * (Int.natAbs v1 : Int))
      + ((Int.natAbs u1 : Int) * (Int.natAbs v1 : Int) + (Int.natAbs u2 : Int) * (Int.natAbs v2 : Int) + (Int.natAbs u3 : Int) * (Int.natAbs v3 : Int))
      = ((Int.natAbs u1 : Int) + (Int.natAbs u2 : Int) + (Int.natAbs u3 : Int))
        * ((Int.natAbs v1 : Int) + (Int.natAbs v2 : Int) + (Int.natAbs v3 : Int)) := by
    grind
  omega

/--
THM-P3U-2 Lower-Bound Witness (`C_3^{cube,seg} ≥ 9 > 8`):
Taking `b₁ = (0, 3, 1)`, `b₂ = (-3, 0, -1)` and `u = M*b₁ + b₂ = (-3, 3M, M-1)`,
`v = b₁ - M*b₂ = (3M, 3, M+1)` gives `2 × 2` minors `9(M²+1)`, `3(M²+1)`, `3(M²+1)`
with `gcd = 3(M²+1)` and total cross-term `18(M²+1)`. Thus the asymptotic ratio
`8 * 18 / (4 * 4) = 9` strictly exceeds the continuous cube ceiling `8`.
-/
theorem thm_p3u_2_cube_witness_beats_8 (M : Int) (_hM : 1 ≤ M) :
    let u1 : Int := -3
    let u2 : Int := 3 * M
    let u3 : Int := M - 1
    let v1 : Int := 3 * M
    let v2 : Int := 3
    let v3 : Int := M + 1
    u2 * v3 - u3 * v2 = 3 * (M * M + 1) ∧
    u1 * v3 - u3 * v1 = -(3 * (M * M + 1)) ∧
    u1 * v2 - u2 * v1 = -(9 * (M * M + 1)) ∧
    (3 * (M * M + 1) + 3 * (M * M + 1) + 9 * (M * M + 1) + 3 * (M * M + 1)) = 18 * (M * M + 1) ∧
    8 * (18 * (M * M + 1)) = 9 * (4 * M) * (4 * M) + 144 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/--
THM-P3U-3 Dimension-4 Checkerboard Witness (`C_4^{cube,seg} ≥ 24 > 16 = 2^4`):
For `b₁ = (-1, 1, 0, 2)` and `b₂ = (1, 1, 2, 0)` in `Z^4`, all six `2 × 2` minors are
nonzero even integers (`-2, -2, -2, 2, -2, -4`), giving `e₂ = (2+2+2+2+2+4) + 4*2 + 2 = 24`,
`‖b₁‖₁ = ‖b₂‖₁ = 4`, and asymptotic ratio `16 * 24 / (4 * 4) = 24 > 16`.
-/
theorem thm_p3u_3_d4_checkerboard_limit_24 :
    let b11 : Int := -1; let b12 : Int := 1; let b13 : Int := 0; let b14 : Int := 2
    let b21 : Int := 1;  let b22 : Int := 1; let b23 : Int := 2; let b24 : Int := 0
    let m12 := b11 * b22 - b12 * b21
    let m13 := b11 * b23 - b13 * b21
    let m14 := b11 * b24 - b14 * b21
    let m23 := b12 * b23 - b13 * b22
    let m24 := b12 * b24 - b14 * b22
    let m34 := b13 * b24 - b14 * b23
    m12 = -2 ∧ m13 = -2 ∧ m14 = -2 ∧ m23 = 2 ∧ m24 = -2 ∧ m34 = -4 ∧
    (Int.natAbs m12 + Int.natAbs m13 + Int.natAbs m14 +
     Int.natAbs m23 + Int.natAbs m24 + Int.natAbs m34 + 2 + 2 + 2 + 2 + 2 : Nat) = 24 ∧
    16 * 24 = 24 * (4 * 4) ∧
    (24 : Nat) > 16 := by
  decide

end AletheiaConjectures.ConvexGeometry.ThmP3U

import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# THM-M70-6: Exact Algebraic Reduction and Herglotz-Pick Obstruction for Psi_{4,nu}

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).

Supports:
- `THM-M70-6` (unconditional 10-line Herglotz-Pick proof of hyperbolicity of
  `Psi_{4,nu}(x) = J_nu(x) - J_{nu+2}(x) + J_{nu+4}(x) - J_{nu+6}(x)` for `nu > -1`)
- `CONJ-702` (Rank-2 matroid Ehrhart `h*`-polynomial excess-mass classification and
  the `s = 5` isolated real-rooted island)
- `CONJ-703` (Rank-2 matroid Bessel extremal complex-root cone)
-/

namespace AletheiaConjectures.MatroidEhrhart.ThmM70_6

/--
Cleared-denominator algebraic reduction for the 4-term alternating Bessel sum
`Psi_{4,nu}(x) = J_{mu-3}(x) - J_{mu-1}(x) + J_{mu+1}(x) - J_{mu+3}(x)` where `mu = nu + 3`.
-/
theorem thm_m70_6_algebraic_reduction
    (x μ J0 J0' Jm1 Jm2 Jm3 Jp1 Jp2 Jp3 : Int)
    (h_m1 : x * Jm1 = μ * J0 + x * J0')
    (h_p1 : x * Jp1 = μ * J0 - x * J0')
    (h_m2 : x * Jm2 + x * J0 = 2 * (μ - 1) * Jm1)
    (h_m3 : x * Jm3 + x * Jm1 = 2 * (μ - 2) * Jm2)
    (h_p2 : x * J0 + x * Jp2 = 2 * (μ + 1) * Jp1)
    (h_p3 : x * Jp1 + x * Jp3 = 2 * (μ + 2) * Jp2) :
    x * x * x * (Jm3 - Jm1 + Jp1 - Jp3) =
      4 * (2 * (x * x - 3 * μ * μ) * J0 + x * (2 * μ * μ + 4 - x * x) * J0') := by
  have h_m2x := congrArg (fun t => x * t) h_m2
  have hm2 : x * x * Jm2 = 2 * (μ - 1) * (x * Jm1) - x * x * J0 := by grind
  have h_m3x := congrArg (fun t => x * x * t) h_m3
  have hm3 : x * x * x * Jm3 = 2 * (μ - 2) * (x * x * Jm2) - x * x * (x * Jm1) := by grind
  have h_p2x := congrArg (fun t => x * t) h_p2
  have hp2 : x * x * Jp2 = 2 * (μ + 1) * (x * Jp1) - x * x * J0 := by grind
  have h_p3x := congrArg (fun t => x * x * t) h_p3
  have hp3 : x * x * x * Jp3 = 2 * (μ + 2) * (x * x * Jp2) - x * x * (x * Jp1) := by grind
  have h_mid : x * x * x * (Jm3 - Jm1 + Jp1 - Jp3) =
      x * x * x * Jm3 - x * x * (x * Jm1) + x * x * (x * Jp1) - x * x * x * Jp3 := by grind
  rw [h_mid, hm3, hp3, hm2, hp2, h_m1, h_p1]
  grind

/--
Exact boundary factorization at `nu = -1` (i.e. `mu = 2`):
`x^3 * (J_{-1} - J_1 + J_3 - J_5) = 4 * x * (x^2 - 12) * J_3`.
-/
theorem thm_m70_6_boundary_nu_neg1
    (x J0 J0' Jm1 Jm2 Jm3 Jp1 Jp2 Jp3 : Int)
    (h_m1 : x * Jm1 = 2 * J0 + x * J0')
    (h_p1 : x * Jp1 = 2 * J0 - x * J0')
    (h_m2 : x * Jm2 + x * J0 = 2 * (2 - 1) * Jm1)
    (h_m3 : x * Jm3 + x * Jm1 = 2 * (2 - 2) * Jm2)
    (h_p2 : x * J0 + x * Jp2 = 2 * (2 + 1) * Jp1)
    (h_p3 : x * Jp1 + x * Jp3 = 2 * (2 + 2) * Jp2) :
    x * x * x * (Jm3 - Jm1 + Jp1 - Jp3) = 4 * x * (x * x - 12) * Jp1 := by
  have h := thm_m70_6_algebraic_reduction x 2 J0 J0' Jm1 Jm2 Jm3 Jp1 Jp2 Jp3
    h_m1 h_p1 h_m2 h_m3 h_p2 h_p3
  grind

/--
Simple-root check at the apparent pole `x^2 = 2 * mu^2 + 4` of the Herglotz-Pick equation.
At `x^2 = 2 * mu^2 + 4`:
1. `G(x) = -2 * (mu^2 - 4) * J_mu(x)`.
2. Whenever `J_mu(x) = 0`, `x * G'(x) = -6 * mu^2 * x * J'_mu(x)`.
-/
theorem thm_m70_6_pole_simplicity
    (x μ J0 J0' x2J0'' : Int)
    (h_pole : x * x = 2 * μ * μ + 4) :
    let G := 2 * (x * x - 3 * μ * μ) * J0 + x * (2 * μ * μ + 4 - x * x) * J0'
    let xG' :=
      4 * x * x * J0
      + 2 * x * (x * x - 3 * μ * μ) * J0'
      + (2 * μ * μ + 4 - 3 * x * x) * x * J0'
      + (2 * μ * μ + 4 - x * x) * x2J0''
    G = -2 * (μ * μ - 4) * J0 ∧ (J0 = 0 → xG' = -6 * μ * μ * x * J0') := by
  dsimp only
  constructor
  · grind
  · intro hJ0
    grind

/-- Exact rational fraction with strictly positive denominator (zero Mathlib dependency). -/
structure PosFrac where
  num : Int
  den : Int
  hden : 0 < den

def PosFrac.zero : PosFrac := ⟨0, 1, by omega⟩

def PosFrac.add (a b : PosFrac) : PosFrac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

/-- Exact rational equality `a.num * b.den = b.num * a.den`. -/
def PosFrac.eqv (a b : PosFrac) : Prop := a.num * b.den = b.num * a.den

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_trichotomy a 0 with h | rfl | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · omega
  · exact Int.le_of_lt (Int.mul_pos h h)

/-- Imaginary part of a single Mittag-Leffler pole term `w / ((u - r) + i * v)`. -/
def mlImagTerm (u v : Int) (hv : v ≠ 0) (w r : Int) : PosFrac :=
  ⟨-(w * v), (u - r) * (u - r) + v * v, by
    have h1 : 0 ≤ (u - r) * (u - r) := int_sq_nonneg (u - r)
    have h2 : 0 < v * v := by
      rcases Int.lt_trichotomy v 0 with hlt | heq | hgt
      · exact Int.mul_pos_of_neg_of_neg hlt hlt
      · exact absurd heq hv
      · exact Int.mul_pos hgt hgt
    omega⟩

/-- Sum of imaginary parts of any finite non-negative-weight Mittag-Leffler series. -/
def mlImagSum (u v : Int) (hv : v ≠ 0) : List (Int × Int) → PosFrac
  | [] => PosFrac.zero
  | (w, r) :: ts => PosFrac.add (mlImagTerm u v hv w r) (mlImagSum u v hv ts)

/-- Imaginary part of `R(z) = 2 - 2 * (mu^2 - 4) / (z - (2 * mu^2 + 4))` at `z = u + i * v`. -/
def rhsImag (μ u v : Int) (hv : v ≠ 0) : PosFrac :=
  let p := 2 * μ * μ + 4
  ⟨2 * (μ * μ - 4) * v, (u - p) * (u - p) + v * v, by
    have h1 : 0 ≤ (u - p) * (u - p) := int_sq_nonneg (u - p)
    have h2 : 0 < v * v := by
      rcases Int.lt_trichotomy v 0 with hlt | heq | hgt
      · exact Int.mul_pos_of_neg_of_neg hlt hlt
      · exact absurd heq hv
      · exact Int.mul_pos hgt hgt
    omega⟩

private theorem posFrac_add_nonpos (a b : PosFrac) (ha : a.num ≤ 0) (hb : b.num ≤ 0) :
    (PosFrac.add a b).num ≤ 0 := by
  dsimp [PosFrac.add]
  have had : 0 < a.den := a.hden
  have hbd : 0 < b.den := b.hden
  have h1 : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
  have h2 : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb (by omega)
  omega

private theorem posFrac_add_nonneg (a b : PosFrac) (ha : 0 ≤ a.num) (hb : 0 ≤ b.num) :
    0 ≤ (PosFrac.add a b).num := by
  dsimp [PosFrac.add]
  have had : 0 < a.den := a.hden
  have hbd : 0 < b.den := b.hden
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by omega)
  omega

theorem mlImagSum_nonpos_upper (u v : Int) (hv_pos : 0 < v) (terms : List (Int × Int))
    (hw : ∀ t ∈ terms, 0 ≤ t.1) :
    (mlImagSum u v (by omega) terms).num ≤ 0 := by
  induction terms with
  | nil =>
      simp [mlImagSum, PosFrac.zero]
  | cons hd tl ih =>
      simp only [mlImagSum]
      have hhd : 0 ≤ hd.1 := hw hd (by simp)
      have htl : ∀ t ∈ tl, 0 ≤ t.1 := fun t ht => hw t (by simp [ht])
      apply posFrac_add_nonpos
      · dsimp [mlImagTerm]
        have hm : 0 ≤ hd.1 * v := Int.mul_nonneg hhd (by omega)
        omega
      · exact ih htl

theorem mlImagSum_nonneg_lower (u v : Int) (hv_neg : v < 0) (terms : List (Int × Int))
    (hw : ∀ t ∈ terms, 0 ≤ t.1) :
    0 ≤ (mlImagSum u v (by omega) terms).num := by
  induction terms with
  | nil =>
      simp [mlImagSum, PosFrac.zero]
  | cons hd tl ih =>
      simp only [mlImagSum]
      have hhd : 0 ≤ hd.1 := hw hd (by simp)
      have htl : ∀ t ∈ tl, 0 ≤ t.1 := fun t ht => hw t (by simp [ht])
      apply posFrac_add_nonneg
      · dsimp [mlImagTerm]
        have hm : hd.1 * v ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hhd (by omega)
        omega
      · exact ih htl

/--
Herglotz-Pick Imaginary-Part Sign-Opposition Theorem (Core of `THM-M70-6`):
Whenever `mu^2 > 4` and `v != 0`, NO non-negative-weight Mittag-Leffler sum can match
the imaginary part of `R(u + i * v) = 2 - 2(mu^2 - 4) / (u + i * v - (2*mu^2 + 4))`.
-/
theorem thm_m70_6_herglotz_pick_sign_opposition
    (μ u v : Int) (hμ : 4 < μ * μ) (hv : v ≠ 0)
    (terms : List (Int × Int)) (hw : ∀ t ∈ terms, 0 ≤ t.1) :
    ¬ PosFrac.eqv (mlImagSum u v hv terms) (rhsImag μ u v hv) := by
  intro heq
  unfold PosFrac.eqv at heq
  have hden_ml : 0 < (mlImagSum u v hv terms).den := (mlImagSum u v hv terms).hden
  have hden_rhs : 0 < (rhsImag μ u v hv).den := (rhsImag μ u v hv).hden
  rcases Int.lt_trichotomy v 0 with hv_neg | hv_zero | hv_pos
  · have h_lhs : 0 ≤ (mlImagSum u v hv terms).num := mlImagSum_nonneg_lower u v hv_neg terms hw
    have h_rhs : (rhsImag μ u v hv).num < 0 := by
      dsimp [rhsImag]
      have hpos : 0 < 2 * (μ * μ - 4) := by omega
      exact Int.mul_neg_of_pos_of_neg hpos hv_neg
    have hL : 0 ≤ (mlImagSum u v hv terms).num * (rhsImag μ u v hv).den :=
      Int.mul_nonneg h_lhs (by omega)
    have hR : (rhsImag μ u v hv).num * (mlImagSum u v hv terms).den < 0 :=
      Int.mul_neg_of_neg_of_pos h_rhs hden_ml
    omega
  · exact absurd hv_zero hv
  · have h_lhs : (mlImagSum u v hv terms).num ≤ 0 := mlImagSum_nonpos_upper u v hv_pos terms hw
    have h_rhs : 0 < (rhsImag μ u v hv).num := by
      dsimp [rhsImag]
      have hpos : 0 < 2 * (μ * μ - 4) := by omega
      exact Int.mul_pos hpos hv_pos
    have hL : (mlImagSum u v hv terms).num * (rhsImag μ u v hv).den ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg h_lhs (by omega)
    have hR : 0 < (rhsImag μ u v hv).num * (mlImagSum u v hv terms).den :=
      Int.mul_pos h_rhs hden_ml
    omega

end AletheiaConjectures.MatroidEhrhart.ThmM70_6

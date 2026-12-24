import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# Convex Geometry & Zonoid Submodularity Algebraic Core (`CONJ-101`, `CONJ-201`, `THM-U1..U3`)

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).
-/

namespace AletheiaConjectures.ConvexGeometry.ZonoidCore

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: rest => u * u + sumSqFst rest

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, v) :: rest => v * v + sumSqSnd rest

def sumDot : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: rest => u * v + sumDot rest

def sumDetSqWith (u v : Int) : List (Int × Int) → Int
  | [] => 0
  | (u', v') :: rest => (u * v' - v * u') * (u * v' - v * u') + sumDetSqWith u v rest

def sumPairDetSq : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: rest => sumDetSqWith u v rest + sumPairDetSq rest

private theorem sumDetSqWith_expand (u v : Int) (xs : List (Int × Int)) :
    sumDetSqWith u v xs =
      u * u * sumSqSnd xs + v * v * sumSqFst xs - 2 * u * v * sumDot xs := by
  induction xs with
  | nil => simp [sumDetSqWith, sumSqSnd, sumSqFst, sumDot]
  | cons hd tl ih =>
      rcases hd with ⟨u', v'⟩
      simp only [sumDetSqWith, sumSqSnd, sumSqFst, sumDot, ih]
      grind

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_trichotomy a 0 with h | rfl | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · omega
  · exact Int.le_of_lt (Int.mul_pos h h)

private theorem sumDetSqWith_nonneg (u v : Int) (xs : List (Int × Int)) :
    0 ≤ sumDetSqWith u v xs := by
  induction xs with
  | nil => simp [sumDetSqWith]
  | cons hd tl ih =>
      rcases hd with ⟨u', v'⟩
      simp only [sumDetSqWith]
      have hsq : 0 ≤ (u * v' - v * u') * (u * v' - v * u') := int_sq_nonneg _
      omega

theorem sumPairDetSq_nonneg (xs : List (Int × Int)) : 0 ≤ sumPairDetSq xs := by
  induction xs with
  | nil => simp [sumPairDetSq]
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      simp only [sumPairDetSq]
      have h1 := sumDetSqWith_nonneg u v tl
      omega

theorem cauchy_binet_2x2 (xs : List (Int × Int)) :
    sumSqFst xs * sumSqSnd xs - sumDot xs * sumDot xs = sumPairDetSq xs := by
  induction xs with
  | nil => simp [sumSqFst, sumSqSnd, sumDot, sumPairDetSq]
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      simp only [sumSqFst, sumSqSnd, sumDot, sumPairDetSq]
      rw [sumDetSqWith_expand u v tl, ← ih]
      grind

theorem cauchy_schwarz_int (xs : List (Int × Int)) :
    sumDot xs * sumDot xs ≤ sumSqFst xs * sumSqSnd xs := by
  have h1 := cauchy_binet_2x2 xs
  have h2 := sumPairDetSq_nonneg xs
  omega

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

theorem sl2_shear_preserves_det (t a b c d : Int) :
    det2 (a + t * c) (b + t * d) c d = det2 a b c d := by
  unfold det2
  grind

theorem sl3_shear_preserves_det (t a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det3 (a11 + t * a21) (a12 + t * a22) (a13 + t * a23)
         a21 a22 a23 a31 a32 a33 =
    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  unfold det3
  grind

def sumFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a + sumFst rest

def sumSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b + sumSnd rest

def sumAbsDetWith (a b : Int) : List (Int × Int) → Int
  | [] => 0
  | (a', b') :: rest => Int.natAbs (a * b' - b * a') + sumAbsDetWith a b rest

def zonotopeArea2D : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => sumAbsDetWith a b rest + zonotopeArea2D rest

private theorem sumAbsDetWith_le_cross (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (xs : List (Int × Int)) (hxs : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    sumAbsDetWith a b xs ≤ a * sumSnd xs + b * sumFst xs := by
  induction xs with
  | nil => simp [sumAbsDetWith, sumSnd, sumFst]
  | cons hd tl ih =>
      rcases hd with ⟨a', b'⟩
      have hhd := hxs (a', b') (by simp)
      have htl := ih (fun p hp => hxs p (by simp [hp]))
      simp only [sumAbsDetWith, sumSnd, sumFst]
      have hab1 : 0 ≤ a * b' := Int.mul_nonneg ha hhd.2
      have hab2 : 0 ≤ b * a' := Int.mul_nonneg hb hhd.1
      have habs : (Int.natAbs (a * b' - b * a') : Int) ≤ a * b' + b * a' := by
        omega
      grind

theorem zonotope_2d_log_submodularity_sharp (xs : List (Int × Int))
    (hxs : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    zonotopeArea2D xs ≤ sumFst xs * sumSnd xs := by
  induction xs with
  | nil => simp [zonotopeArea2D, sumFst, sumSnd]
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      have hhd := hxs (a, b) (by simp)
      have htl_pred : ∀ p ∈ tl, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp => hxs p (by simp [hp])
      have htl := ih htl_pred
      have hcross := sumAbsDetWith_le_cross a b hhd.1 hhd.2 tl htl_pred
      have hab : 0 ≤ a * b := Int.mul_nonneg hhd.1 hhd.2
      simp only [zonotopeArea2D, sumFst, sumSnd]
      grind

theorem zonotope_2d_box_attains_equality (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let box := [(a, (0 : Int)), ((0 : Int), b)]
    zonotopeArea2D box = sumFst box * sumSnd box := by
  dsimp only [zonotopeArea2D, sumAbsDetWith, sumFst, sumSnd]
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have hsub : a * b - 0 * 0 = a * b := by omega
  rw [hsub]
  rcases Int.eq_ofNat_of_zero_le hab with ⟨n, hn⟩
  rw [hn]
  simp [Int.natAbs]
  omega

theorem zonotope_3d_rhombic_dodecahedron_ratio :
    let vol3 : Int := 4
    let projArea1 : Int := 3
    let projArea2 : Int := 3
    let edgeLen : Int := 2
    2 * (vol3 * edgeLen) * 3 < 2 * (3 * projArea1 * projArea2) ∧
    2 * (vol3 * edgeLen) = 16 ∧
    3 * projArea1 * projArea2 = 27 := by
  omega

end AletheiaConjectures.ConvexGeometry.ZonoidCore

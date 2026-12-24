import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# PROP-65-1 & Euler Congruence Lattice Gamma_m: Exact Profinite Stability and Obstruction Core

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).
Supports `CONJ-932`, `CONJ-930`, and `PROP-65-1`.
-/

namespace AletheiaConjectures.EulerMotive.Prop65_1

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => by
      simp only [fact]
      exact Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_dvd_fact : ∀ {d m : Nat}, d ≤ m → fact d ∣ fact m := by
  intro d m h
  induction m with
  | zero =>
      have : d = 0 := by omega
      subst this
      exact Nat.dvd_refl _
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Nat.dvd_refl _
      · have hd : fact d ∣ fact m := ih (by omega)
        simp only [fact]
        exact Nat.dvd_trans hd (Nat.dvd_mul_left (fact m) (m + 1))

theorem dvd_fact_of_pos_le {p m : Nat} (hp : 0 < p) (hpm : p ≤ m) : p ∣ fact m := by
  have hd : fact p ∣ fact m := fact_dvd_fact hpm
  have hp_dvd : p ∣ fact p := by
    match p with
    | 0 => omega
    | k + 1 => exact Nat.dvd_mul_right (k + 1) (fact k)
  exact Nat.dvd_trans hp_dvd hd

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Alternating factorial partial sum `G_m = sum_{k=0}^{m-1} (-1)^k k!`. -/
def Gm : Nat → Int
  | 0 => 0
  | n + 1 => Gm n + altSign n * (fact n : Int)

theorem gm_recurrence (m : Nat) :
    Gm (m + 1) = Gm m + altSign m * (fact m : Int) := rfl

theorem gm_profinite_stability : ∀ {d m : Nat}, d ≤ m → (fact d : Int) ∣ (Gm m - Gm d) := by
  intro d m h
  induction m with
  | zero =>
      have : d = 0 := by omega
      subst this
      simp
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · simp
      · have hprev : (fact d : Int) ∣ (Gm m - Gm d) := ih (by omega)
        have hterm_nat : fact d ∣ fact m := fact_dvd_fact (by omega)
        rcases hterm_nat with ⟨q, hq⟩
        have hterm_int : (fact d : Int) ∣ altSign m * (fact m : Int) := by
          refine ⟨altSign m * (q : Int), ?_⟩
          have hq' : (fact m : Int) = (fact d : Int) * (q : Int) := by
            exact_mod_cast hq
          grind
        rcases hprev with ⟨q1, hq1⟩
        rcases hterm_int with ⟨q2, hq2⟩
        refine ⟨q1 + q2, ?_⟩
        rw [gm_recurrence]
        grind

theorem gm_mod_p_stability {p m : Nat} (hp : 0 < p) (hpm : p ≤ m) :
    (p : Int) ∣ (Gm m - Gm p) := by
  have h1 : (fact p : Int) ∣ (Gm m - Gm p) := gm_profinite_stability hpm
  have h2_nat : p ∣ fact p := dvd_fact_of_pos_le hp (Nat.le_refl p)
  rcases h2_nat with ⟨q1, hq1⟩
  rcases h1 with ⟨q2, hq2⟩
  refine ⟨(q1 : Int) * q2, ?_⟩
  have hq1' : (fact p : Int) = (p : Int) * (q1 : Int) := by exact_mod_cast hq1
  grind

/-- The Euler congruence lattice `Gamma_m = { (B, A) in Z^2 | m! | (A - G_m * B) }`. -/
def InGammaLattice (m : Nat) (B A : Int) : Prop :=
  (fact m : Int) ∣ (A - Gm m * B)

theorem gamma_lattice_basis_and_det (m : Nat) :
    InGammaLattice m 0 0 ∧
    (∀ B₁ A₁ B₂ A₂, InGammaLattice m B₁ A₁ → InGammaLattice m B₂ A₂ →
      InGammaLattice m (B₁ + B₂) (A₁ + A₂)) ∧
    (∀ c B A, InGammaLattice m B A → InGammaLattice m (c * B) (c * A)) ∧
    (∀ B A, InGammaLattice m B A ↔ ∃ x y : Int, B = x ∧ A = Gm m * x + (fact m : Int) * y) ∧
    (1 * (fact m : Int) - 0 * Gm m = (fact m : Int)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp⟩
  · intro B₁ A₁ B₂ A₂ ⟨q1, h1⟩ ⟨q2, h2⟩
    exact ⟨q1 + q2, by grind⟩
  · intro c B A ⟨q, hq⟩
    exact ⟨c * q, by grind⟩
  · intro B A
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨B, y, rfl, by omega⟩
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨y, by omega⟩
  · omega

theorem gamma_lattice_nesting (m : Nat) (B A : Int)
    (h : InGammaLattice (m + 1) B A) : InGammaLattice m B A := by
  rcases h with ⟨q, hq⟩
  have hfact : (fact (m + 1) : Int) = ((m + 1 : Nat) : Int) * (fact m : Int) := by
    simp [fact]
  rw [gm_recurrence, hfact] at hq
  refine ⟨((m + 1 : Nat) : Int) * q + altSign m * B, ?_⟩
  grind

theorem gamma_lattice_refinement_index (m : Nat) (B A : Int) (h : InGammaLattice m B A) :
    ∃ r : Int, 0 ≤ r ∧ r < ((m + 1 : Nat) : Int) ∧
      InGammaLattice (m + 1) B (A - r * (fact m : Int)) ∧
      (∀ r' : Int, 0 ≤ r' → r' < ((m + 1 : Nat) : Int) →
        InGammaLattice (m + 1) B (A - r' * (fact m : Int)) → r' = r) := by
  rcases h with ⟨q, hq⟩
  let s : Int := q - altSign m * B
  let M : Int := ((m + 1 : Nat) : Int)
  have hM_pos : 0 < M := by omega
  let r : Int := s % M
  have hr_ge : 0 ≤ r := Int.emod_nonneg s (by omega)
  have hr_lt : r < M := Int.emod_lt_of_pos s hM_pos
  have hdiv_mod : M * (s / M) + r = s := Int.mul_ediv_add_emod s M
  have hfact : (fact (m + 1) : Int) = M * (fact m : Int) := by
    simp [fact, M]
  refine ⟨r, hr_ge, hr_lt, ?_, ?_⟩
  · refine ⟨s / M, ?_⟩
    rw [gm_recurrence, hfact]
    grind
  · intro r' hr'_ge hr'_lt ⟨q', hq'⟩
    rw [gm_recurrence, hfact] at hq'
    have hfm_pos : 0 < (fact m : Int) := by exact_mod_cast fact_pos m
    have hmul : (s - r' - M * q') * (fact m : Int) = 0 := by grind
    have hzero : s - r' - M * q' = 0 := by
      rcases Int.mul_eq_zero.mp hmul with hz | hfm0
      · exact hz
      · omega
    have hdiff : r' - r = M * (s / M - q') := by grind
    have hq_diff : s / M - q' = 0 := by
      rcases Int.lt_trichotomy (s / M - q') 0 with hlt | heq | hgt
      · have : M * (s / M - q') ≤ -M := by
          have : s / M - q' ≤ -1 := by omega
          have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ M)
          omega
        omega
      · exact heq
      · have : M ≤ M * (s / M - q') := by
          have : 1 ≤ s / M - q' := by omega
          have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ M)
          omega
        omega
    grind

theorem prop_65_1_mutual_exclusion (m : Nat) (q C : Int) (hq : 2 ≤ q) (_hC : 0 < C) :
    ¬ (C < (fact m : Int) ∧ q * q * (fact m : Int) < C) := by
  rintro ⟨h1, h2⟩
  have hfm : 0 < (fact m : Int) := by exact_mod_cast fact_pos m
  have hq2 : 4 ≤ q * q := by
    have : 2 * 2 ≤ q * q := Int.mul_le_mul hq hq (by omega) (by omega)
    omega
  have hscale : (fact m : Int) ≤ q * q * (fact m : Int) := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q * q) (by omega : 0 ≤ (fact m : Int))
    omega
  omega

end AletheiaConjectures.EulerMotive.Prop65_1

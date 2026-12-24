import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# THM-X1..X4: Algebraic Core of Constant-Row k-Friezes & Cyclotomic Chebyshev Obstructions

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).
Supports `CONJ-941-r1`.
-/

namespace AletheiaConjectures.CyclotomicFriezes.ThmX1_X4

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

theorem intPow_add (a : Int) (m n : Nat) :
    intPow a (m + n) = intPow a m * intPow a n := by
  induction m with
  | zero => simp [intPow]
  | succ m ih =>
      rw [Nat.succ_add, intPow, intPow, ih]
      grind

-- ============================================================================
-- PART 1: THM-X1 — LYNESS INVARIANT & PERIOD-5 EXCLUSION FOR ALL k >= 2
-- ============================================================================

theorem thm_x1_lyness_invariant (u v w k : Int) (hstep : u * w = v + k) :
    (u + 1) * (v + 1) * (u + v + k) * w = (v + 1) * (w + 1) * (v + w + k) * u := by
  grind

theorem thm_x1_period5_exclusion
    (u0 u1 u2 u3 u4 k : Int)
    (hk : 2 ≤ k)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (_hu2 : 0 < u2) (_hu3 : 0 < u3) (_hu4 : 0 < u4)
    (h0 : u0 * u2 = u1 + k)
    (h1 : u1 * u3 = u2 + k)
    (h2 : u2 * u4 = u3 + k)
    (h3 : u3 * u0 = u4 + k)
    (h4 : u4 * u1 = u0 + k) :
    u0 = u1 ∧ u1 = u2 ∧ u2 = u3 ∧ u3 = u4 ∧ u1 * u1 = u1 + k := by
  have t1 : u0 * u1 * u2 * u4 = u1 + k + k * u0 + k * u0 * u1 := by grind
  have t2 : u0 * u1 * u2 * (u0 + k) = (u1 + k) * u1 * (u0 + k) := by grind
  have eqA : u0 * u1 * u2 * (u4 * u1 - (u0 + k)) = 0 := by grind
  have facA : (k - 1) * u0 * u1 * (u0 * u1 - u1 - k) = 0 := by grind
  have hk1_pos : 0 < k - 1 := by omega
  have hu01_pos : 0 < u0 * u1 := Int.mul_pos hu0 hu1
  have hprod_pos : 0 < (k - 1) * u0 * u1 := by
    have : 0 < (k - 1) * (u0 * u1) := Int.mul_pos hk1_pos hu01_pos
    grind
  have h_u0u1 : u0 * u1 = u1 + k := by
    rcases Int.mul_eq_zero.mp facA with hzero | hrel
    · omega
    · omega
  have hu2_eq_u1 : u2 = u1 := by
    have : u0 * (u2 - u1) = 0 := by grind
    rcases Int.mul_eq_zero.mp this with h0z | hdiff
    · omega
    · omega
  have hu3_eq_u0 : u3 = u0 := by
    have : u1 * (u3 - u0) = 0 := by grind
    rcases Int.mul_eq_zero.mp this with h1z | hdiff
    · omega
    · omega
  have hstep_diff : (k - 1) * (u0 - u1) = 0 := by
    have t_mul : u1 * (u0 * u0) = u1 * (u4 + k) := by grind
    grind
  have hu0_eq_u1 : u0 = u1 := by
    rcases Int.mul_eq_zero.mp hstep_diff with hkz | hdiff
    · omega
    · omega
  have h_u1_sq : u1 * u1 = u1 + k := by grind
  have hu4_eq_u1 : u4 = u1 := by
    have : u1 * (u4 - u1) = 0 := by grind
    rcases Int.mul_eq_zero.mp this with hz | hdiff
    · omega
    · omega
  exact ⟨hu0_eq_u1, hu2_eq_u1.symm, by omega, by omega, h_u1_sq⟩

-- ============================================================================
-- PART 2: THM-X2 & THM-X4 — INFINITE CONSTANT & PERIOD-2 FAMILIES (w = 3, 4)
-- ============================================================================

theorem thm_x2_width3_pell_family (p q : Int) (hpell : p * p - 2 * q * q = 1) :
    let u1 := p * q
    let u2 := 2 * q * q
    let k := q * q * (2 * q * q - 1)
    u1 * u1 - 1 * u2 = k ∧ u2 * u2 - u1 * u1 = k := by
  dsimp only
  constructor <;> grind

/-- Second Pell branch `2 * a^2 - q^2 = 1` (i.e. `(2a)^2 - 2 q^2 = 2`, giving `k = 1176` at `(5, 7)`). -/
theorem thm_x2_width3_pell_branch2 (a q : Int) (hpell : 2 * a * a - q * q = 1) :
    let u1 := a * q
    let u2 := q * q
    let k := q * q * (a * a - 1)
    u1 * u1 - 1 * u2 = k ∧ u2 * u2 - u1 * u1 = k := by
  dsimp only
  constructor <;> grind

theorem thm_x2_width4_fibonacci_pell_family (p q : Int) (hpell : p * p - p * q - q * q = 1) :
    let u1 := q * (p - q)
    let u2 := q * q
    let k := q * q * q * (2 * q - p)
    u1 * u1 - 1 * u2 = k ∧ u2 * u2 - u1 * u2 = k := by
  dsimp only
  constructor <;> grind

theorem thm_x4_width3_period2_triangular (m a b k : Int)
    (hab : 2 * a * b = m * (m + 1)) (hk : 2 * k = m * (m - 1)) :
    a * b - k = m ∧ m * m - a * b = k := by
  constructor <;> grind

-- ============================================================================
-- PART 3: THM-X3 — CHEBYSHEV COMPOSITION & COMPOSITE DIVISIBILITY ENGINE
-- ============================================================================

def Vseq (p q : Int) : Nat → Int
  | 0 => 2
  | 1 => p
  | n + 2 => p * Vseq p q (n + 1) - q * q * Vseq p q n

def Wseq (p q : Int) : Nat → Int
  | 0 => 1
  | 1 => p - q
  | n + 2 => p * Wseq p q (n + 1) - q * q * Wseq p q n

def Useq (p q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => p * Useq p q (n + 1) - q * q * Useq p q n

theorem chebyshev_step_identity (p q : Int) (X : Nat → Int)
    (hrec : ∀ n, X (n + 2) = p * X (n + 1) - q * q * X n) :
    ∀ c n : Nat, X (n + 2 * c) + intPow q (2 * c) * X n = Vseq p q c * X (n + c) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      intro n
      match c with
      | 0 =>
          simp [Vseq, intPow]
          omega
      | 1 =>
          simp only [Vseq, intPow, Nat.mul_one]
          have h := hrec n
          grind
      | c + 2 =>
          have hr_mid : X (n + c + 3) + q * q * X (n + c + 1) = p * X (n + c + 2) := by
            have := hrec (n + c + 1)
            grind
          have ih_c1_hi := ih (c + 1) (by omega) (n + 2)
          have ih_c1_lo := ih (c + 1) (by omega) n
          have ih_c_mid := ih c (by omega) (n + 2)
          have e1 : n + 2 + 2 * (c + 1) = n + 2 * (c + 2) := by omega
          have e2 : n + 2 + (c + 1) = n + c + 3 := by omega
          have e3 : n + 2 * (c + 1) = n + 2 + 2 * c := by omega
          have e4 : n + (c + 1) = n + c + 1 := by omega
          have e5 : n + 2 + c = n + c + 2 := by omega
          have e6 : intPow q (2 * (c + 2)) = q * q * intPow q (2 * (c + 1)) := by
            have : 2 * (c + 2) = 2 + 2 * (c + 1) := by omega
            rw [this, intPow_add]
            simp [intPow, Int.mul_assoc]
          have e7 : intPow q (2 * (c + 1)) = q * q * intPow q (2 * c) := by
            have : 2 * (c + 1) = 2 + 2 * c := by omega
            rw [this, intPow_add]
            simp [intPow, Int.mul_assoc]
          rw [e1, e2] at ih_c1_hi
          rw [e3, e4] at ih_c1_lo
          rw [e5] at ih_c_mid
          have hV : Vseq p q (c + 2) = p * Vseq p q (c + 1) - q * q * Vseq p q c := rfl
          have e8 : n + (c + 2) = n + c + 2 := by omega
          rw [e8, hV, e6]
          grind

theorem thm_x3_V_doubling (p q : Int) (m : Nat) :
    Vseq p q (2 * m) = Vseq p q m * Vseq p q m - 2 * intPow q (2 * m) := by
  have h := chebyshev_step_identity p q (Vseq p q) (fun _ => rfl) m 0
  simp only [Nat.zero_add, Vseq] at h
  omega

theorem thm_x3_V_odd_multiple_dvd (p q : Int) (m : Nat) :
    ∀ r : Nat, Vseq p q m ∣ Vseq p q ((2 * r + 1) * m) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      match r with
      | 0 =>
          simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
          exact Int.dvd_refl _
      | 1 =>
          have h := chebyshev_step_identity p q (Vseq p q) (fun _ => rfl) m m
          have e1 : m + 2 * m = (2 * 1 + 1) * m := by omega
          have e2 : m + m = 2 * m := by omega
          rw [e1, e2] at h
          refine ⟨Vseq p q (2 * m) - intPow q (2 * m), ?_⟩
          grind
      | r + 2 =>
          have hstep := chebyshev_step_identity p q (Vseq p q) (fun _ => rfl) (2 * m) ((2 * r + 1) * m)
          have e1 : (2 * r + 1) * m + 2 * (2 * m) = (2 * (r + 2) + 1) * m := by grind
          have e2 : (2 * r + 1) * m + 2 * m = (2 * (r + 1) + 1) * m := by grind
          rw [e1, e2] at hstep
          rcases ih (r + 1) (by omega) with ⟨q1, hq1⟩
          rcases ih r (by omega) with ⟨q0, hq0⟩
          refine ⟨Vseq p q (2 * m) * q1 - intPow q (2 * (2 * m)) * q0, ?_⟩
          grind

theorem Wseq_eq_Useq (p q : Int) : ∀ n : Nat, Wseq p q n = Useq p q (n + 1) - q * Useq p q n
  | 0 => by simp [Wseq, Useq]
  | 1 => by simp [Wseq, Useq]
  | n + 2 => by
      have h1 := Wseq_eq_Useq p q (n + 1)
      have h0 := Wseq_eq_Useq p q n
      have hW : Wseq p q (n + 2) = p * Wseq p q (n + 1) - q * q * Wseq p q n := rfl
      have hU1 : Useq p q (n + 3) = p * Useq p q (n + 2) - q * q * Useq p q (n + 1) := rfl
      have hU0 : Useq p q (n + 2) = p * Useq p q (n + 1) - q * q * Useq p q n := rfl
      rw [hW, h1, h0, hU1, hU0]
      grind

theorem Useq_add (p q : Int) : ∀ a b : Nat,
    Useq p q (a + b + 1) = Useq p q (a + 1) * Useq p q (b + 1) - q * q * Useq p q a * Useq p q b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b
      match a with
      | 0 => simp [Useq]
      | 1 =>
          simp only [Useq]
          have : 1 + b + 1 = b + 2 := by omega
          rw [this, Useq]
          grind
      | a + 2 =>
          have h1 := ih (a + 1) (by omega) b
          have h0 := ih a (by omega) b
          have e1 : a + 2 + b + 1 = (a + b + 1) + 2 := by omega
          have e2 : (a + b + 1) + 1 = (a + 1) + b + 1 := by omega
          rw [e1, Useq, e2, h1, h0]
          have hu : Useq p q (a + 3) = p * Useq p q (a + 2) - q * q * Useq p q (a + 1) := rfl
          have hu2 : Useq p q (a + 2) = p * Useq p q (a + 1) - q * q * Useq p q a := rfl
          grind

theorem Vseq_eq_Useq (p q : Int) : ∀ n : Nat,
    Vseq p q (n + 1) = Useq p q (n + 2) - q * q * Useq p q n
  | 0 => by simp [Vseq, Useq]
  | 1 => by simp [Vseq, Useq]; grind
  | n + 2 => by
      have h1 := Vseq_eq_Useq p q (n + 1)
      have h0 := Vseq_eq_Useq p q n
      simp only [Vseq, Useq] at *
      grind

theorem Useq_odd_eq_W_mul_W_neg (p q : Int) (d : Nat) :
    Useq p q (2 * d + 1) = Wseq p q d * Wseq p (-q) d := by
  have hW1 := Wseq_eq_Useq p q d
  have hW2 := Wseq_eq_Useq p (-q) d
  have hU_neg : ∀ n, Useq p (-q) n = Useq p q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        match n with
        | 0 => rfl
        | 1 => rfl
        | n + 2 =>
            simp only [Useq]
            rw [ih (n + 1) (by omega), ih n (by omega)]
            grind
  rw [hW1, hW2, hU_neg (d + 1), hU_neg d]
  have hadd := Useq_add p q d d
  have e : d + d + 1 = 2 * d + 1 := by omega
  rw [e] at hadd
  grind

theorem thm_x3_W_triple_factor (p q : Int) (d : Nat) :
    Wseq p q (3 * d + 1) = Wseq p q d * (Vseq p q (2 * d + 1) - intPow q (2 * d + 1)) := by
  have docagne : ∀ k m : Nat,
      Useq p q (m + k + 1) * Useq p q m - Useq p q (m + k) * Useq p q (m + 1) =
        -(intPow q (2 * m) * Useq p q k) := by
    intro k m
    induction m with
    | zero =>
        simp [Useq, intPow]
    | succ m ih =>
        have h1 : Useq p q (m + 1 + k + 1) = p * Useq p q (m + k + 1) - q * q * Useq p q (m + k) := by
          have : m + 1 + k + 1 = (m + k) + 2 := by omega
          rw [this]
          rfl
        have h2 : Useq p q (m + 1 + 1) = p * Useq p q (m + 1) - q * q * Useq p q m := rfl
        have e3 : m + 1 + k = m + k + 1 := by omega
        have e4 : intPow q (2 * (m + 1)) = q * q * intPow q (2 * m) := by
          have : 2 * (m + 1) = 2 + 2 * m := by omega
          rw [this, intPow_add]
          simp [intPow, Int.mul_assoc]
        rw [h1, h2, e3, e4]
        grind
  have hW3 := Wseq_eq_Useq p q (3 * d + 1)
  have hWd := Wseq_eq_Useq p q d
  have hV := Vseq_eq_Useq p q (2 * d)
  have ha1 := Useq_add p q (2 * d + 1) d
  have ha2 := Useq_add p q (2 * d) d
  have e1 : 2 * d + 1 + d + 1 = 3 * d + 2 := by omega
  have e2 : 2 * d + d + 1 = 3 * d + 1 := by omega
  rw [e1] at ha1
  rw [e2] at ha2
  have hd1 := docagne (d + 1) d
  have hd2 := docagne d d
  have e3 : d + (d + 1) + 1 = 2 * d + 2 := by omega
  have e4 : d + (d + 1) = 2 * d + 1 := by omega
  have e5 : d + d + 1 = 2 * d + 1 := by omega
  have e6 : d + d = 2 * d := by omega
  rw [e3, e4] at hd1
  rw [e5, e6] at hd2
  have hq : intPow q (2 * d + 1) = q * intPow q (2 * d) := by
    have : 2 * d + 1 = 1 + 2 * d := by omega
    rw [this, intPow_add]; simp [intPow]
  rw [hW3, hWd, hV, ha1, ha2, hq]
  generalize Useq p q (2 * d + 2) = A at hd1 ⊢
  generalize Useq p q (2 * d + 1) = B at hd1 hd2 ⊢
  generalize Useq p q (2 * d) = C at hd2 ⊢
  generalize Useq p q (d + 1) = X at hd1 hd2 ⊢
  generalize Useq p q d = Y at hd1 hd2 ⊢
  generalize intPow q (2 * d) = Q at hd1 hd2 ⊢
  grind

theorem thm_x3_W_composite_composition (p q : Int) (d : Nat) :
    ∀ r : Nat,
      Wseq p q (r * (2 * d + 1) + d) =
        Wseq p q d * Wseq (Vseq p q (2 * d + 1)) (intPow q (2 * d + 1)) r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      match r with
      | 0 => simp [Wseq]
      | 1 =>
          have e : 1 * (2 * d + 1) + d = 3 * d + 1 := by omega
          rw [e]
          simp only [Wseq]
          exact thm_x3_W_triple_factor p q d
      | r + 2 =>
          have hstep := chebyshev_step_identity p q (Wseq p q) (fun _ => rfl) (2 * d + 1) (r * (2 * d + 1) + d)
          have e1 : r * (2 * d + 1) + d + 2 * (2 * d + 1) = (r + 2) * (2 * d + 1) + d := by grind
          have e2 : r * (2 * d + 1) + d + (2 * d + 1) = (r + 1) * (2 * d + 1) + d := by grind
          rw [e1, e2] at hstep
          have ih1 := ih (r + 1) (by omega)
          have ih0 := ih r (by omega)
          have hpow : intPow q (2 * (2 * d + 1)) = intPow q (2 * d + 1) * intPow q (2 * d + 1) := by
            have : 2 * (2 * d + 1) = (2 * d + 1) + (2 * d + 1) := by omega
            rw [this, intPow_add]
          rw [ih1, ih0, hpow] at hstep
          simp only [Wseq]
          grind

theorem thm_x3_W_composite_dvd (p q : Int) (d r : Nat) :
    Wseq p q d ∣ Wseq p q (r * (2 * d + 1) + d) :=
  ⟨Wseq (Vseq p q (2 * d + 1)) (intPow q (2 * d + 1)) r,
   thm_x3_W_composite_composition p q d r⟩

theorem conj941_boundary_unit_2_1 : ∀ n : Nat, Wseq 2 1 n = 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [Wseq, conj941_boundary_unit_2_1 (n + 1), conj941_boundary_unit_2_1 n]
      omega

theorem conj941_boundary_unit_1_1_mod6 : ∀ n : Nat,
    Wseq 1 1 n =
      match n % 6 with
      | 0 => 1
      | 1 => 0
      | 2 => -1
      | 3 => -1
      | 4 => 0
      | _ => 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n + 2 =>
          simp only [Wseq]
          rw [ih (n + 1) (by omega), ih n (by omega)]
          have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
          rcases hmod with h | h | h | h | h | h <;>
            simp [Nat.add_mod, h]

theorem conj941_no_local_obstruction_prime_gt3 (n : Nat) (h3 : (2 * n + 1) % 3 ≠ 0) :
    Wseq 2 1 n = 1 ∧ (Wseq 1 1 n = 1 ∨ Wseq 1 1 n = -1) := by
  refine ⟨conj941_boundary_unit_2_1 n, ?_⟩
  rw [conj941_boundary_unit_1_1_mod6 n]
  have hmod : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hmod with h | h | h | h <;> simp [h]

end AletheiaConjectures.CyclotomicFriezes.ThmX1_X4

namespace AletheiaConjectures.EulerMotive.CLM033

private theorem int_zero_of_abs_lt_prod (L d A B : Int)
    (hlt : A < L * B) (hlo : -A ≤ B * (L * d)) (hhi : B * (L * d) ≤ A) :
    d = 0 := by
  have hLBpos : 0 < L * B := by omega
  have hassoc : B * (L * d) = (L * B) * d := by ac_rfl
  cases d with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n' =>
      have h1 : (1 : Int) ≤ Int.ofNat (n' + 1) :=
        Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n'))
      have hm := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hLBpos)
      rw [Int.mul_one] at hm
      rw [hassoc] at hhi
      omega
  | negSucc n =>
    have hneg : Int.negSucc n ≤ (-1 : Int) := by
      rw [Int.negSucc_eq]
      omega
    have hm := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hLBpos)
    have hm1 : (L * B) * (-1) = -(L * B) := by
      rw [Int.mul_neg, Int.mul_one]
    rw [hassoc] at hlo
    omega

theorem claim_033_farey_exclusion_tridiagonal_kernel_and_peeling_cascade :
    (∀ (a b L P Q np nm k : Int),
      0 < a →
      0 < b →
      -b * np - a * nm = 1 →
      a * b * L = Q * k →
      Q * np < a * (L * P) →
      b * (L * P) < -Q * nm →
      False) ∧
    (∀ (k qk qk1 Hprev : Int),
      k * qk = (k + 1) * qk1 →
      ((-k) + (2 * k + 1) + (-(k + 1)) = 0) ∧
      ((-k) * Hprev + (2 * k + 1) * (Hprev + qk) + (-(k + 1)) * (Hprev + qk + qk1) = 0)) ∧
    (∀ (b bp bm clo c chi : Int),
      0 ≤ bp →
      0 ≤ bm →
      b = bp - bm →
      (bp = 0 ∨ bm = 0) →
      clo ≤ c →
      c ≤ chi →
      c * b ≤ chi * bp - clo * bm ∧
      (chi * bp - clo * bm) - c * b ≤ (chi - clo) * (if 0 ≤ b then b else -b)) ∧
    (∀ (n : Nat) (L : Int) (d A B : Nat → Int),
      (∀ j, j < n → (∀ i, i < j → d i = 0) →
        A j < L * B j ∧ -A j ≤ B j * (L * d j) ∧ B j * (L * d j) ≤ A j) →
      ∀ j, j < n → d j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Clause (i): Unimodular opposite-charge Farey pair exclusion for any Q | a*b*L
    intro a b L P Q np nm k ha hb hdet hdiv hlo hhi
    have h1 : b * (Q * np) < b * (a * (L * P)) := Int.mul_lt_mul_of_pos_left hlo hb
    have h2 : a * (b * (L * P)) < a * (-Q * nm) := Int.mul_lt_mul_of_pos_left hhi ha
    have hba : b * (a * (L * P)) = a * (b * (L * P)) := by ac_rfl
    have habL : a * (b * (L * P)) = Q * (k * P) := by
      calc a * (b * (L * P)) = (a * b * L) * P := by ac_rfl
        _ = (Q * k) * P := by rw [hdiv]
        _ = Q * (k * P) := by ac_rfl
    have hbl : b * (Q * np) = Q * (b * np) := by ac_rfl
    have har : a * (-Q * nm) = Q * (-a * nm) := by
      calc a * (-Q * nm) = a * (-(Q * nm)) := by rw [Int.neg_mul]
        _ = -(a * (Q * nm)) := by rw [Int.mul_neg]
        _ = -(Q * (a * nm)) := by congr 1; ac_rfl
        _ = Q * (-(a * nm)) := by rw [Int.mul_neg]
        _ = Q * (-a * nm) := by rw [Int.neg_mul]
    rw [hbl, hba, habL] at h1
    rw [habL, har] at h2
    have hdiff : Q * (b * np) < Q * (-a * nm) := Int.lt_trans h1 h2
    have hQpos : 0 < Q := by
      have hsub : 0 < Q * (-a * nm) - Q * (b * np) := by omega
      have hfac : Q * (-a * nm) - Q * (b * np) = Q * (-a * nm - b * np) := by
        rw [Int.mul_sub]
      have hone : -a * nm - b * np = 1 := by
        have : -b * np = -(b * np) := Int.neg_mul b np
        have : -a * nm = -(a * nm) := Int.neg_mul a nm
        omega
      rw [hfac, hone, Int.mul_one] at hsub
      exact hsub
    have hlt1 : b * np < k * P := by
      have hd : 0 < Q * (k * P - b * np) := by rw [Int.mul_sub]; omega
      generalize hz : k * P - b * np = z at hd
      cases z with
      | ofNat n =>
        cases n with
        | zero =>
          change 0 < Q * 0 at hd
          rw [Int.mul_zero] at hd; omega
        | succ n' =>
          have hpos : (0 : Int) < Int.ofNat (n' + 1) := Int.ofNat_lt.mpr (Nat.succ_pos n')
          omega
      | negSucc n =>
        have hneg : Int.negSucc n ≤ 0 := by rw [Int.negSucc_eq]; omega
        have hm := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hQpos)
        rw [Int.mul_zero] at hm; omega
    have hlt2 : k * P < -a * nm := by
      have hd : 0 < Q * (-a * nm - k * P) := by rw [Int.mul_sub]; omega
      generalize hz : -a * nm - k * P = z at hd
      cases z with
      | ofNat n =>
        cases n with
        | zero =>
          change 0 < Q * 0 at hd
          rw [Int.mul_zero] at hd; omega
        | succ n' =>
          have hpos : (0 : Int) < Int.ofNat (n' + 1) := Int.ofNat_lt.mpr (Nat.succ_pos n')
          omega
      | negSucc n =>
        have hneg : Int.negSucc n ≤ 0 := by rw [Int.negSucc_eq]; omega
        have hm := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hQpos)
        rw [Int.mul_zero] at hm; omega
    have hone : -a * nm - b * np = 1 := by
      have : -b * np = -(b * np) := Int.neg_mul b np
      have : -a * nm = -(a * nm) := Int.neg_mul a nm
      omega
    omega
  · -- Clause (ii): Minimal tridiagonal harmonic-kernel annihilation (THM-M47-1)
    intro k qk qk1 Hprev hkq
    constructor
    · omega
    · have e1 : (-k) * Hprev = -(k * Hprev) := Int.neg_mul k Hprev
      have e2 : (2 * k + 1) * (Hprev + qk) =
          (2 * (k * Hprev) + Hprev) + (2 * (k * qk) + qk) := by
        rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul,
            Int.mul_assoc, Int.mul_assoc]
      have e3 : (-(k + 1)) * (Hprev + qk + qk1) =
          -((k * Hprev + Hprev) + (k * qk + qk) + (k + 1) * qk1) := by
        rw [Int.neg_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul,
            Int.one_mul, Int.one_mul]
      rw [e1, e2, e3, hkq]
      omega
  · -- Clause (iii): Soundness & tightness of mutual-exclusion outward-interval relaxation
    intro b bp bm clo c chi hbp hbm hb hex hlo hhi
    cases hex with
    | inl hbp0 =>
      subst hbp0
      have hb_eq : b = -bm := by omega
      have hcb : c * b = -(c * bm) := by rw [hb_eq, Int.mul_neg]
      have h1 : 0 ≤ (c - clo) * bm := Int.mul_nonneg (by omega) hbm
      have h2 : (c - clo) * bm ≤ (chi - clo) * bm :=
        Int.mul_le_mul_of_nonneg_right (by omega) hbm
      have hexp : (c - clo) * bm = c * bm - clo * bm := Int.sub_mul c clo bm
      have h0 : chi * 0 = 0 := Int.mul_zero chi
      rw [hcb, h0]
      cases bm with
      | ofNat n =>
        cases n with
        | zero =>
          change -(c * 0) ≤ 0 - clo * 0 ∧ 0 - clo * 0 - -(c * 0) ≤ (chi - clo) * if 0 ≤ b then b else -b
          have hb0 : b = 0 := by
            change b = -0 at hb_eq
            omega
          rw [hb0, if_pos (Int.le_refl 0)]
          simp only [Int.mul_zero, Int.sub_zero, Int.neg_zero]
          exact ⟨Int.le_refl 0, Int.le_refl 0⟩
        | succ n' =>
          have hpos : (0 : Int) < Int.ofNat (n' + 1) := Int.ofNat_lt.mpr (Nat.succ_pos n')
          have hnot : ¬ (0 ≤ b) := fun h => by omega
          have hnegb : -b = Int.ofNat (n' + 1) := by omega
          rw [if_neg hnot, hnegb]
          exact ⟨by omega, by omega⟩
      | negSucc n =>
        rw [Int.negSucc_eq] at hbm
        omega
    | inr hbm0 =>
      subst hbm0
      have hb_eq : b = bp := by omega
      have h1 : 0 ≤ (chi - c) * bp := Int.mul_nonneg (by omega) hbp
      have h2 : (chi - c) * bp ≤ (chi - clo) * bp :=
        Int.mul_le_mul_of_nonneg_right (by omega) hbp
      have hexp : (chi - c) * bp = chi * bp - c * bp := Int.sub_mul chi c bp
      have h0 : clo * 0 = 0 := Int.mul_zero clo
      rw [hb_eq, h0, if_pos hbp]
      exact ⟨by omega, by omega⟩
  · -- Clause (iv): Arbitrary n-step sequential peeling cascade by constructive Nat induction
    intro n L d A B hstep
    have hprefix : ∀ m, m ≤ n → ∀ j, j < m → d j = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ j hj
        omega
      | succ m' ih =>
        intro hle j hj
        have hprev : ∀ i, i < m' → d i = 0 := ih (Nat.le_of_succ_le hle)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hlt => exact hprev j hlt
        | inr heq =>
          rw [heq]
          have hjm := hstep m' hle hprev
          exact int_zero_of_abs_lt_prod L (d m') (A m') (B m') hjm.1 hjm.2.1 hjm.2.2
    exact hprefix n (Nat.le_refl n)

end AletheiaConjectures.EulerMotive.CLM033

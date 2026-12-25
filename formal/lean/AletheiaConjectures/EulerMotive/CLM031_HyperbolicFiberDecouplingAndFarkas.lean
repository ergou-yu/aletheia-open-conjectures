namespace AletheiaConjectures.EulerMotive.CLM031

private theorem foldr_map_neg2 (xs : List Int) :
    (xs.map (fun r => -2 * r)).foldr (· + ·) 0 = -2 * xs.foldr (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rw [Int.mul_add]

private theorem foldr_nonneg_prod (xs : List (Int × Int))
    (hnn : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    0 ≤ xs.foldr (fun p acc => p.1 * p.2 + acc) 0 := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha := hnn a (List.mem_cons_self ..)
    have htl := ih (fun p hp => hnn p (List.mem_cons_of_mem a hp))
    have hprod : 0 ≤ a.1 * a.2 := Int.mul_nonneg ha.1 ha.2
    omega

theorem claim_031_hyperbolic_syzygy_positive_closure_farkas_and_rayleigh :
    ((∀ (f_ii : Int), f_ii = -f_ii → f_ii = 0) ∧
     (∀ (i j r : Int),
       j ≠ i →
       ((i - j) * r + (j - i) * (-r)) = (j - i) * (-2 * r) ∧
       ((i - j) * r + (j - i) * (-r)) / (j - i) = -2 * r) ∧
     (∀ (xs : List Int),
       xs.foldr (· + ·) 0 = 0 →
       (xs.map (fun r => -2 * r)).foldr (· + ·) 0 = 0)) ∧
    (∀ (Q P L q h M_num M_den : Int),
      0 < Q →
      0 < M_den →
      0 < P * (L * q) - Q * h →
      M_den * (P * (L * q) - Q * h) ≤ Q * M_num →
      M_den ≤ Q * M_num ∧ 0 < M_num) ∧
    (∀ (xs : List (Int × Int)),
      (∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∃ p ∈ xs, 0 < p.1 ∧ 0 < p.2) →
      0 < xs.foldr (fun p acc => p.1 * p.2 + acc) 0) ∧
    ((∀ (b d : Int),
      b ≠ 0 →
      ∃ (x y : Int), x * x * 0 + 2 * x * y * b + y * y * d < 0) ∧
     (∀ (u t L T q1 q2 : Int),
      0 < u + 2 →
      T = -(u + 2) * L →
      2 * t ≤ q1 →
      10 * t ≤ q2 →
      3 * q1 + q2 = 2 * L →
      8 * (u + 2) * t ≤ -T) ∧
     (∀ (M a b : Nat),
      a ≤ M →
      b ≤ M →
      2 * M - a - b = (M - a) + (M - b))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro f_ii hf
    omega
  · intro i j r hne
    have hji : j - i ≠ 0 := by omega
    have hmul : (i - j) * r + (j - i) * (-r) = (j - i) * (-2 * r) := by
      have h1 : i - j = -(j - i) := by omega
      rw [h1, Int.neg_mul, Int.mul_neg]
      have h2 : (j - i) * (-2 * r) = -((j - i) * (2 * r)) := by
        rw [show (-2 : Int) * r = -(2 * r) by omega, Int.mul_neg]
      have h3 : (j - i) * (2 * r) = (j - i) * r + (j - i) * r := by
        rw [show (2 : Int) * r = r + r by omega, Int.mul_add]
      omega
    have hdiv : ((i - j) * r + (j - i) * (-r)) / (j - i) = -2 * r := by
      rw [hmul]
      exact Int.mul_ediv_cancel_left (-2 * r) hji
    exact ⟨hmul, hdiv⟩
  · intro xs hsum
    rw [foldr_map_neg2, hsum, Int.mul_zero]
  · intro Q P L q h M_num M_den hQ hMden hgap hle
    have hgap1 : (1 : Int) ≤ P * (L * q) - Q * h := by omega
    have hstep := Int.mul_le_mul_of_nonneg_left hgap1 (Int.le_of_lt hMden)
    have hm1 : M_den * 1 = M_den := Int.mul_one M_den
    have hbound : M_den ≤ Q * M_num := by omega
    have hQMpos : 0 < Q * M_num := by omega
    have hMnumpos : 0 < M_num := by
      cases M_num with
      | ofNat n =>
        cases n with
        | zero =>
          change 0 < Q * 0 at hQMpos
          rw [Int.mul_zero] at hQMpos
          omega
        | succ n' =>
          exact Int.ofNat_lt.mpr (Nat.succ_pos n')
      | negSucc n =>
        have hneg : Int.negSucc n ≤ (-1 : Int) := by
          rw [Int.negSucc_eq]
          omega
        have hmul_neg := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hQ)
        have hQm1 : Q * (-1) = -Q := by rw [Int.mul_neg, Int.mul_one]
        omega
    exact ⟨hbound, hMnumpos⟩
  · intro xs hnn hex
    induction xs with
    | nil =>
      rcases hex with ⟨_, hmem, _⟩
      cases hmem
    | cons a tl ih =>
      simp only [List.foldr_cons]
      have ha := hnn a (List.mem_cons_self ..)
      have htl_nn : ∀ p ∈ tl, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp => hnn p (List.mem_cons_of_mem a hp)
      rcases hex with ⟨p, hmem, hp1, hp2⟩
      cases hmem with
      | head =>
        have hpos : 0 < a.1 * a.2 := Int.mul_pos hp1 hp2
        have htl := foldr_nonneg_prod tl htl_nn
        omega
      | tail _ hmem_tl =>
        have hpos_tl := ih htl_nn ⟨p, hmem_tl, hp1, hp2⟩
        have ha_nn : 0 ≤ a.1 * a.2 := Int.mul_nonneg ha.1 ha.2
        omega
  · intro b d hb
    let K : Int := Int.ofNat d.natAbs + 1
    refine ⟨-b * K, 1, ?_⟩
    have hb2 : (1 : Int) ≤ b * b := by
      cases b with
      | ofNat n =>
        cases n with
        | zero => exact absurd rfl hb
        | succ n' =>
          have h1 : (1 : Int) ≤ Int.ofNat (n' + 1) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n'))
          have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
          simpa using hm
      | negSucc n =>
        have hm1 : Int.negSucc n ≤ (-1 : Int) := by
          rw [Int.negSucc_eq]
          omega
        have hp1 : (1 : Int) ≤ -(Int.negSucc n) := by omega
        have hm := Int.mul_le_mul hp1 hp1 (by omega) (by omega)
        have hneg : (-(Int.negSucc n)) * (-(Int.negSucc n)) = Int.negSucc n * Int.negSucc n := by
          rw [Int.neg_mul_neg]
        rw [hneg] at hm
        simpa using hm
    have hKpos : (0 : Int) < K := by
      dsimp [K]
      omega
    have hKd : d ≤ K - 1 := by
      dsimp [K]
      cases d with
      | ofNat n => omega
      | negSucc n =>
        rw [Int.negSucc_eq]
        omega
    have hmul : K ≤ (b * b) * K := by
      have := Int.mul_le_mul_of_nonneg_right hb2 (Int.le_of_lt hKpos)
      simpa [Int.one_mul] using this
    have hsimp : (-b * K) * (-b * K) * 0 + 2 * (-b * K) * 1 * b + 1 * 1 * d = -(2 * ((b * b) * K)) + d := by
      have t0 : (-b * K) * (-b * K) * 0 = 0 := Int.mul_zero _
      have t1 : (1 : Int) * 1 * d = d := by omega
      have t2 : 2 * (-b * K) * 1 * b = -(2 * ((b * b) * K)) := by
        rw [Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_mul]
        have t3 : 2 * (b * K) * b = 2 * ((b * b) * K) := by ac_rfl
        rw [t3]
      rw [t0, t1, t2]
      omega
    rw [hsimp]
    omega
  · intro u t L T q1 q2 hu hT hq1 hq2 hcomb
    have h8t : 8 * t ≤ L := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left h8t (Int.le_of_lt hu)
    have h1 : (u + 2) * (8 * t) = 8 * (u + 2) * t := by ac_rfl
    have h2 : -T = (u + 2) * L := by
      rw [hT, Int.neg_mul, Int.neg_neg]
    rw [h1, ← h2] at hmul
    exact hmul
  · intro M a b ha hb
    omega

end AletheiaConjectures.EulerMotive.CLM031

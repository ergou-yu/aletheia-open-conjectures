namespace AletheiaConjectures.EulerMotive.CLM027

theorem claim_027_five_sixths_cancellation_and_vandermonde :
    (∀ (p c_p c_2p S_num S_den : Int),
      c_p + c_2p = 0 →
      (2 * p) * S_num = (2 * c_p + c_2p) * S_den →
      (∀ a b : Int, p ∣ a * b → p ∣ a ∨ p ∣ b) →
      ¬ (p ∣ S_den) →
      ∃ k : Int, c_p = p * k ∧ 4 * c_p + c_2p = 3 * p * k) ∧
    (∀ (D M2_num M2_den : Int),
      0 < M2_den →
      D ≠ 0 →
      (∃ z : Int, D * M2_num = z * M2_den) →
      -M2_den < D * M2_num →
      D * M2_num < M2_den →
      M2_num = 0) ∧
    (∀ (p c1 c2 c3 : Int),
      c1 + c2 + c3 = 0 →
      p ∣ (6 * c1 + 3 * c2 + 2 * c3) →
      p ∣ (36 * c1 + 9 * c2 + 4 * c3) →
      (∀ a b : Int, p ∣ a * b → p ∣ a ∨ p ∣ b) →
      ¬ (p ∣ 2) →
      ¬ (p ∣ 3) →
      p ∣ c1 ∧ p ∣ c2 ∧ p ∣ c3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p c_p c_2p S_num S_den hsum heq hprime hndvd
    have hsub : 2 * c_p + c_2p = c_p := by omega
    rw [hsub] at heq
    have h1 : c_p * S_den = p * (2 * S_num) := by
      rw [← heq]
      ac_rfl
    have hdvd : p ∣ c_p * S_den := ⟨2 * S_num, h1⟩
    rcases hprime c_p S_den hdvd with hcp | hsd
    · rcases hcp with ⟨k, hk⟩
      have h3 : 4 * c_p + c_2p = 3 * p * k := by
        have h3a : 3 * (p * k) = 3 * p * k := by ac_rfl
        omega
      exact ⟨k, hk, h3⟩
    · exact absurd hsd hndvd
  · intro D M2_num M2_den hden hD hz hlo hhi
    rcases hz with ⟨z, hz⟩
    have hz0 : z = 0 := by
      by_cases h1 : z ≤ -1
      · have hle := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hden)
        simp only [Int.neg_mul, Int.one_mul] at hle
        omega
      · by_cases h2 : 1 ≤ z
        · have hge := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hden)
          simp only [Int.one_mul] at hge
          omega
        · omega
    rw [hz0, Int.zero_mul] at hz
    rcases Int.mul_eq_zero.mp hz with hDz | hMz
    · exact absurd hDz hD
    · exact hMz
  · intro p c1 c2 c3 hsum h1 h2 hprime hnd2 hnd3
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    have hA : 4 * c1 + c2 = p * k1 := by omega
    have hB : 32 * c1 + 5 * c2 = p * k2 := by omega
    have h12 : 2 * (2 * (3 * c1)) = p * (k2 - 5 * k1) := by
      have hmul : p * (k2 - 5 * k1) = p * k2 - 5 * (p * k1) := by
        rw [Int.mul_sub]
        have h5 : p * (5 * k1) = 5 * (p * k1) := by ac_rfl
        rw [h5]
      omega
    have hd12 : p ∣ 2 * (2 * (3 * c1)) := ⟨k2 - 5 * k1, h12⟩
    have hdc1 : p ∣ c1 := by
      rcases hprime 2 (2 * (3 * c1)) hd12 with h | h
      · exact absurd h hnd2
      · rcases hprime 2 (3 * c1) h with h | h
        · exact absurd h hnd2
        · rcases hprime 3 c1 h with h | h
          · exact absurd h hnd3
          · exact h
    rcases hdc1 with ⟨m1, hm1⟩
    have hdc2 : p ∣ c2 := by
      refine ⟨k1 - 4 * m1, ?_⟩
      have hmul : p * (k1 - 4 * m1) = p * k1 - 4 * (p * m1) := by
        rw [Int.mul_sub]
        have h4 : p * (4 * m1) = 4 * (p * m1) := by ac_rfl
        rw [h4]
      omega
    rcases hdc2 with ⟨m2, hm2⟩
    have hdc3 : p ∣ c3 := by
      refine ⟨-(m1 + m2), ?_⟩
      have hmul : p * (-(m1 + m2)) = -(p * m1 + p * m2) := by
        rw [Int.mul_neg, Int.mul_add]
      omega
    exact ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩, hdc3⟩

end AletheiaConjectures.EulerMotive.CLM027

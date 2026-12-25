import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

namespace AletheiaConjectures.EulerMotive.CLM024

private theorem foldr_add_shift (xs : List Int) (b : Int) :
    xs.foldr (· + ·) b = xs.foldr (· + ·) 0 + b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.foldr, Int.add_assoc] using congrArg (fun t : Int => x + t) ih

private theorem prefix_step (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map (fun i => f (i + 1))).foldr (· + ·) 0 =
    ((List.range n).map (fun i => f (i + 1))).foldr (· + ·) 0 + f (n + 1) := by
  rw [List.range_succ, List.map_append, List.foldr_append]
  simp only [List.map, List.foldr, Int.add_zero]
  exact foldr_add_shift _ _

private theorem jump_at (p n : Nat) (a : Int) :
    (if p ≤ n + 1 then a else 0) =
    (if p ≤ n then a else 0) + (if n + 1 = p then a else 0) := by
  by_cases h : p ≤ n
  · have h' : p ≤ n + 1 := by omega
    have e : n + 1 ≠ p := by omega
    simp [h, h', e]
  · by_cases e : n + 1 = p
    · subst p
      simp [h]
    · have h' : ¬ p ≤ n + 1 := by omega
      simp [h, h', e]

private theorem sparse_prefix (n : Nat) (f : Nat → Int) (p q : Nat) (a b : Int)
    (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ j, 1 ≤ j → j ≤ n → f j = (if j = p then a else 0) + (if j = q then b else 0)) :
    ((List.range n).map (fun i => f (i + 1))).foldr (· + ·) 0 =
    (if p ≤ n then a else 0) + (if q ≤ n then b else 0) := by
  induction n with
  | zero =>
    simp [show ¬ p ≤ 0 by omega, show ¬ q ≤ 0 by omega]
  | succ n ih =>
    rw [prefix_step, ih (fun j hj h => hf j hj (by omega)),
        hf (n + 1) (by omega) (by omega), jump_at p n a, jump_at q n b]
    omega

theorem s38_logfree_prime_bands_lcm_clearing_and_slope :
    (∀ (c : Nat → Int) (v : Nat → Nat) (M p : Nat),
      1 ≤ p →
      p ≤ M →
      v p = 1 →
      (∀ j, 1 ≤ j → j ≤ M → j ≠ p → v j = 0) →
      ((List.range M).map (fun i => c (i + 1) * Int.ofNat (v (i + 1)))).foldr (· + ·) 0 = 0 →
      c p = 0) ∧
    (∀ (c : Nat → Int) (v : Nat → Nat) (M p w2 : Nat),
      1 ≤ p →
      2 * p ≤ M →
      v p = 1 →
      v (2 * p) = w2 →
      (∀ j, 1 ≤ j → j ≤ M → j ≠ p → j ≠ 2 * p → v j = 0) →
      ((List.range M).map (fun i => c (i + 1) * Int.ofNat (v (i + 1)))).foldr (· + ·) 0 = 0 →
      c p + c (2 * p) * Int.ofNat w2 = 0) ∧
    (∀ (M L : Nat),
      0 < L →
      (∀ j, 1 ≤ j → j < M → j ∣ L) →
      ∃ u h : Nat → Nat,
        h 0 = 0 ∧
        ∀ j, 1 ≤ j → j < M → j * u j = L ∧ h j = h (j - 1) + u j) ∧
    (∀ (r : Nat) (d : Nat → Nat),
      0 < r →
      ((∃ j, j < r ∧ d r < d j) →
        ¬ (∀ i, i ≤ r → d i ≤ d r) ∧
        ∃ j, j < r ∧ 0 < r - j ∧ 0 < d j - d r ∧ r * d r < r * d j) ∧
      ((∀ i, i ≤ r → d i ≤ d r) → ∀ j, j < r → d j - d r = 0)) ∧
    (∀ (m L u_m u_2m u_2m1 : Nat),
      (2 * m + 2) * m = (2 * m) * (m + 1) ∧
      (m * u_m = L →
        (2 * m) * u_2m = L →
        (2 * m + 1) * u_2m1 = L →
        Int.ofNat ((2 * m) * (2 * m + 1)) * (Int.ofNat u_2m + Int.ofNat u_2m1 - Int.ofNat u_m) = -Int.ofNat L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c v M p hp hm hv h0 hz
    have t := sparse_prefix M (fun j => c j * Int.ofNat (v j)) p p (c p) 0 (by omega) (by omega) (by
      intro j hj hM
      by_cases e : j = p
      · subst j
        simp [hv]
      · simp [e, h0 j hj hM e])
    simpa [hm] using t.symm.trans hz
  · intro c v M p w2 hp hm hv hw h0 hz
    have hpm : p ≤ M := by omega
    have hne : p ≠ 2 * p := by omega
    have t := sparse_prefix M (fun j => c j * Int.ofNat (v j)) p (2 * p) (c p) (c (2 * p) * Int.ofNat w2)
      (by omega) (by omega) (by
        intro j hj hM
        by_cases e : j = p
        · subst j
          simp [hv, hne]
        · by_cases u : j = 2 * p
          · subst j
            simp [hw, Ne.symm hne]
          · simp [e, u, h0 j hj hM e u])
    simpa [hpm, hm] using t.symm.trans hz
  · intro M L _hL hd
    let u : Nat → Nat := fun j => L / j
    let h : Nat → Nat := Nat.rec 0 (fun n z => z + u (n + 1))
    refine ⟨u, h, rfl, ?_⟩
    intro j hj1 hjM
    refine ⟨Nat.mul_div_cancel' (hd j hj1 hjM), ?_⟩
    cases j with
    | zero => omega
    | succ k => rfl
  · intro r d hr
    constructor
    · intro ⟨j, hj, hdeg⟩
      refine ⟨?_, j, hj, by omega, by omega, Nat.mul_lt_mul_of_pos_left hdeg hr⟩
      intro hall
      have hle := hall j (Nat.le_of_lt hj)
      omega
    · intro hall j hj
      exact Nat.sub_eq_zero_of_le (hall j (Nat.le_of_lt hj))
  · intro m L u_m u_2m u_2m1
    constructor
    · grind
    · intro h1 h2 h3
      have h1i : Int.ofNat m * Int.ofNat u_m = Int.ofNat L := by
        simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat h1
      have h2i : (2 * Int.ofNat m) * Int.ofNat u_2m = Int.ofNat L := by
        simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat h2
      have h3i : (2 * Int.ofNat m + 1) * Int.ofNat u_2m1 = Int.ofNat L := by
        simpa only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add] using congrArg Int.ofNat h3
      have hcoef : Int.ofNat ((2 * m) * (2 * m + 1)) = (2 * Int.ofNat m) * (2 * Int.ofNat m + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add]
        rfl
      rw [hcoef]
      grind

end AletheiaConjectures.EulerMotive.CLM024

import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# THM-M70-1: Rank-2 Matroid Ehrhart h*-Polynomial Cut Formula & Excess-Mass Tail Invariance

Core-only Lean 4.29.1 formalization (zero Mathlib, zero `sorry`, standard axioms only).
Supports `CONJ-702` and `CONJ-703`.
-/

namespace AletheiaConjectures.MatroidEhrhart.ThmM70_1

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ n k : Nat, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp only [choose]
      have h1 : choose n k = 0 := choose_eq_zero_of_lt n k (by omega)
      have h2 : choose n (k + 1) = 0 := choose_eq_zero_of_lt n (k + 1) (by omega)
      omega

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

theorem sumNat_eq_zero (f : Nat → Nat) (m : Nat) (hf : ∀ j, j < m → f j = 0) :
    sumNat f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat]
      have h1 := ih (fun j hj => hf j (by omega))
      have h2 := hf m (by omega)
      omega

/-- Ferroni's rank-2 parallel-class cut contribution `[z^k] H_{a, n}(z)`. -/
def hstarCut (a n k : Nat) : Int :=
  if k = 0 ∨ a < 2 then 0
  else
    let b := n - a
    let mainSum : Nat := sumNat (fun j => choose a (2 * k - j) * choose b j) k
    let edgeTerm : Nat := if b = 0 then 0 else choose a k * choose (b - 1) (k - 1)
    let linearCorr : Int := if k = 1 then (a : Int) else 0
    (mainSum : Int) + (edgeTerm : Int) - linearCorr

theorem hstarCut_eq_zero_of_gt (a n k : Nat) (hgt : a < k) :
    hstarCut a n k = 0 := by
  unfold hstarCut
  split
  · rfl
  · rename_i hnot
    have hk_ne1 : k ≠ 1 := by omega
    have hmain : sumNat (fun j => choose a (2 * k - j) * choose (n - a) j) k = 0 := by
      apply sumNat_eq_zero
      intro j hj
      have hlt : a < 2 * k - j := by omega
      rw [choose_eq_zero_of_lt a (2 * k - j) hlt]
      simp
    have hedge : (if n - a = 0 then 0 else choose a k * choose (n - a - 1) (k - 1)) = 0 := by
      split
      · rfl
      · rw [choose_eq_zero_of_lt a k hgt]
        simp
    have hlin : (if k = 1 then (a : Int) else 0) = 0 := by simp [hk_ne1]
    simp [hmain, hedge, hlin]

def sumCuts (n k : Nat) : List Nat → Int
  | [] => 0
  | a :: rest => hstarCut a n k + sumCuts n k rest

theorem sumCuts_append (n k : Nat) (xs ys : List Nat) :
    sumCuts n k (xs ++ ys) = sumCuts n k xs + sumCuts n k ys := by
  induction xs with
  | nil => simp [sumCuts]
  | cons a rest ih =>
      simp only [List.cons_append, sumCuts, ih]
      omega

theorem sumCuts_eq_zero_of_all_lt (n k : Nat) (xs : List Nat) (h : ∀ a ∈ xs, a < k) :
    sumCuts n k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [sumCuts]
      have ha : hstarCut a n k = 0 := hstarCut_eq_zero_of_gt a n k (h a (by simp))
      have hr : sumCuts n k rest = 0 := ih (fun x hx => h x (by simp [hx]))
      omega

def listSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + listSum rest

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons a rest ih =>
      simp only [List.cons_append, listSum, ih]
      omega

theorem mem_le_listSum (xs : List Nat) : ∀ a ∈ xs, a ≤ listSum xs := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
      intro a ha
      simp only [List.mem_cons] at ha
      simp only [listSum]
      rcases ha with rfl | hrest
      · omega
      · have := ih a hrest
        omega

/-- Exact closed-form `z^k`-coefficient of the Ehrhart `h*`-polynomial of `M_2(classes)`. -/
def hstarRank2 (classes : List Nat) (k : Nat) : Int :=
  let n := listSum classes
  let base : Int := (choose n (2 * k) : Int) - (if k = 1 then (n : Int) else 0)
  base - sumCuts n k classes

/--
THM-M70-1 (Excess-Mass Tail-Identity Invariance Theorem):
For any two small-class heads with identical total excess mass `listSum head1 = listSum head2`,
every tail coefficient `k` strictly exceeding all small parts is strictly identical.
-/
theorem thm_m70_1_excess_mass_tail_invariance
    (head₁ head₂ : List Nat) (b c k : Nat)
    (hmass : listSum head₁ = listSum head₂)
    (hk₁ : ∀ a ∈ head₁, a < k)
    (hk₂ : ∀ a ∈ head₂, a < k) :
    hstarRank2 (head₁ ++ [b, c]) k = hstarRank2 (head₂ ++ [b, c]) k := by
  unfold hstarRank2
  dsimp only
  have hn : listSum (head₁ ++ [b, c]) = listSum (head₂ ++ [b, c]) := by
    simp [listSum_append, hmass]
  rw [hn]
  rw [sumCuts_append, sumCuts_append]
  rw [sumCuts_eq_zero_of_all_lt _ k head₁ hk₁]
  rw [sumCuts_eq_zero_of_all_lt _ k head₂ hk₂]

theorem thm_m70_1_excess_mass_tail_invariance_gt_sum
    (head₁ head₂ : List Nat) (b c k : Nat)
    (hmass : listSum head₁ = listSum head₂)
    (hk : listSum head₁ < k) :
    hstarRank2 (head₁ ++ [b, c]) k = hstarRank2 (head₂ ++ [b, c]) k := by
  apply thm_m70_1_excess_mass_tail_invariance head₁ head₂ b c k hmass
  · intro a ha
    have := mem_le_listSum head₁ a ha
    omega
  · intro a ha
    have := mem_le_listSum head₂ a ha
    omega

/-- All 5 partitions of `s = 4` share identical `h*`-polynomial tails for all `k >= 5`. -/
theorem thm_m70_1_s4_all_five_partitions_identical_tail (b c k : Nat) (hk : 5 ≤ k) :
    hstarRank2 ([4] ++ [b, c]) k = hstarRank2 ([2, 2] ++ [b, c]) k ∧
    hstarRank2 ([4] ++ [b, c]) k = hstarRank2 ([1, 3] ++ [b, c]) k ∧
    hstarRank2 ([4] ++ [b, c]) k = hstarRank2 ([1, 1, 2] ++ [b, c]) k ∧
    hstarRank2 ([4] ++ [b, c]) k = hstarRank2 ([1, 1, 1, 1] ++ [b, c]) k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact thm_m70_1_excess_mass_tail_invariance_gt_sum _ _ b c k rfl (by simp [listSum]; omega)

/-- All 7 partitions of `s = 5` share identical `h*`-polynomial tails for all `k >= 6`. -/
theorem thm_m70_1_s5_all_seven_partitions_identical_tail (b c k : Nat) (hk : 6 ≤ k) :
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([1, 4] ++ [b, c]) k ∧
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([2, 3] ++ [b, c]) k ∧
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([1, 1, 3] ++ [b, c]) k ∧
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([1, 2, 2] ++ [b, c]) k ∧
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([1, 1, 1, 2] ++ [b, c]) k ∧
    hstarRank2 ([5] ++ [b, c]) k = hstarRank2 ([1, 1, 1, 1, 1] ++ [b, c]) k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact thm_m70_1_excess_mass_tail_invariance_gt_sum _ _ b c k rfl (by simp [listSum]; omega)

end AletheiaConjectures.MatroidEhrhart.ThmM70_1

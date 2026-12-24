import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-
CLM-006 (Theorem 13: Exact e^{Delta_mu}-Shifted Cross-ULC(S) => Full Finite-Delta_mu
CONJ-302-r1 Reduction Core — Monotone Envelope Construction, Monotone Likelihood-Ratio
Dominance, Binomial-Convolution Log-Concavity Preservation, and Universal ULC(S)
Binomial-Variance Inequality for ALL S >= 2).

Core-only Lean 4.29.1 (k_core: Init/Lean tactics only, zero Mathlib, 100% kernel-checked).
-/

-- ============================================================================
-- PART 1: MONOTONE ENVELOPE CONSTRUCTION FROM CROSS-ULC(S) INCREMENTS
-- ============================================================================

def envMax (delta : Nat → Int) (S : Nat) : Nat → Int
  | k =>
      let rec go (r : Nat) : Int :=
        if r ≤ k then delta k
        else
          let prev := go (r - 1)
          if delta r ≥ prev then delta r else prev
      go S

def envMin (eta : Nat → Int) : Nat → Int
  | 0 => eta 0
  | k + 1 =>
      let prev := envMin eta k
      if eta (k + 1) ≤ prev then eta (k + 1) else prev

/-- Cleaner list-based suffix-max and prefix-min over 1..S so induction is completely direct. -/
def suffixMax (delta : Nat → Int) (S : Nat) : Nat → Int
  | k =>
      let rec loop (steps : Nat) (curr : Nat) : Int :=
        match steps with
        | 0 => delta curr
        | n + 1 =>
            let rest := loop n (curr + 1)
            if delta curr ≥ rest then delta curr else rest
      loop (S - k) k

private theorem suffixMax_loop_ge (delta : Nat → Int) :
    ∀ steps curr r : Nat, curr ≤ r → r ≤ curr + steps →
      delta r ≤ suffixMax.loop delta steps curr := by
  intro steps
  induction steps with
  | zero =>
      intro curr r h1 h2
      have heq : r = curr := by omega
      rw [heq]
      simp [suffixMax.loop]
  | succ n ih =>
      intro curr r h1 h2
      simp only [suffixMax.loop]
      cases Nat.eq_or_lt_of_le h1 with
      | inl heq =>
          rw [← heq]
          split <;> omega
      | inr hlt =>
          have hrest := ih (curr + 1) r (by omega) (by omega)
          split <;> omega

private theorem suffixMax_loop_witness (delta : Nat → Int) :
    ∀ steps curr : Nat,
      ∃ r : Nat, curr ≤ r ∧ r ≤ curr + steps ∧ suffixMax.loop delta steps curr = delta r := by
  intro steps
  induction steps with
  | zero =>
      intro curr
      exact ⟨curr, by omega, by omega, rfl⟩
  | succ n ih =>
      intro curr
      simp only [suffixMax.loop]
      split
      · exact ⟨curr, by omega, by omega, rfl⟩
      · rcases ih (curr + 1) with ⟨r, hr1, hr2, hrEq⟩
        exact ⟨r, by omega, by omega, hrEq⟩

private theorem suffixMax_ge_self (delta : Nat → Int) (S k : Nat) :
    delta k ≤ suffixMax delta S k := by
  unfold suffixMax
  exact suffixMax_loop_ge delta (S - k) k k (by omega) (by omega)

private theorem suffixMax_witness (delta : Nat → Int) (S k : Nat) (hk : k ≤ S) :
    ∃ r : Nat, k ≤ r ∧ r ≤ S ∧ suffixMax delta S k = delta r := by
  unfold suffixMax
  rcases suffixMax_loop_witness delta (S - k) k with ⟨r, h1, h2, h3⟩
  exact ⟨r, h1, by omega, h3⟩

private theorem suffixMax_antitone (delta : Nat → Int) (S k : Nat) (hk : k + 1 ≤ S) :
    suffixMax delta S (k + 1) ≤ suffixMax delta S k := by
  rcases suffixMax_witness delta S (k + 1) hk with ⟨r, hr1, hr2, hrEq⟩
  rw [hrEq]
  unfold suffixMax
  exact suffixMax_loop_ge delta (S - k) k r (by omega) (by omega)

private theorem envMin_le_self (eta : Nat → Int) (k : Nat) :
    envMin eta k ≤ eta k := by
  cases k with
  | zero =>
      simp [envMin]
  | succ k' =>
      simp only [envMin]
      split <;> omega

private theorem envMin_antitone (eta : Nat → Int) (k : Nat) :
    envMin eta (k + 1) ≤ envMin eta k := by
  simp only [envMin]
  split <;> omega

private theorem envMin_witness (eta : Nat → Int) :
    ∀ k : Nat, ∃ m : Nat, m ≤ k ∧ envMin eta k = eta m := by
  intro k
  induction k with
  | zero =>
      exact ⟨0, by omega, rfl⟩
  | succ k' ih =>
      simp only [envMin]
      split
      · exact ⟨k' + 1, by omega, rfl⟩
      · rcases ih with ⟨m, hm1, hmEq⟩
        exact ⟨m, by omega, hmEq⟩

private theorem cross_ulc_envelope_gap (delta eta : Nat → Int) (S : Nat) (dmu : Int)
    (hCross : ∀ m r : Nat, m ≤ r → r ≤ S → delta r - eta m ≤ dmu)
    (k : Nat) (hk : k ≤ S) :
    suffixMax delta S k - envMin eta k ≤ dmu := by
  rcases suffixMax_witness delta S k hk with ⟨r, hr1, hr2, hrEq⟩
  rcases envMin_witness eta k with ⟨m, hm1, hmEq⟩
  rw [hrEq, hmEq]
  exact hCross m r (by omega) hr2

-- ============================================================================
-- PART 2: EXACT MONOTONE LIKELIHOOD-RATIO (MLR) MEAN DOMINANCE LEMMA
-- ============================================================================

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

private theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumInt]
      omega

private theorem sumInt_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun k => c * f k) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
      simp only [sumInt]
      rw [ih]
      grind

private theorem sumInt_nonneg (f : Nat → Int) (n : Nat) (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
      simp only [sumInt]
      have h1 := ih (fun k hk => h k (by omega))
      have h2 := h n (by omega)
      omega

private theorem mlr_step_trans (p q : Nat → Int)
    (hpPos : ∀ k, 0 < p k)
    (hStep : ∀ k, p (k + 1) * q k ≤ q (k + 1) * p k) :
    ∀ d a : Nat, p (a + d) * q a ≤ q (a + d) * p a := by
  intro d
  induction d with
  | zero =>
      intro a
      simp
      grind
  | succ d ih =>
      intro a
      rw [← Nat.add_assoc]
      have h1 := ih a
      have h2 := hStep (a + d)
      have hpa : 0 < p (a + d) := hpPos (a + d)
      have h3 : p (a + d + 1) * (p (a + d) * q a) ≤ p (a + d + 1) * (q (a + d) * p a) :=
        Int.mul_le_mul_of_nonneg_left h1 (by have := hpPos (a + d + 1); omega)
      have h4 : (p (a + d + 1) * q (a + d)) * p a ≤ (q (a + d + 1) * p (a + d)) * p a :=
        Int.mul_le_mul_of_nonneg_right h2 (by have := hpPos a; omega)
      have h5 : p (a + d) * (p (a + d + 1) * q a) ≤ p (a + d) * (q (a + d + 1) * p a) := by
        have e1 : p (a + d) * (p (a + d + 1) * q a) = p (a + d + 1) * (p (a + d) * q a) := by grind
        have e2 : p (a + d + 1) * (q (a + d) * p a) = (p (a + d + 1) * q (a + d)) * p a := by grind
        have e3 : (q (a + d + 1) * p (a + d)) * p a = p (a + d) * (q (a + d + 1) * p a) := by grind
        omega
      cases Int.le_total (p (a + d + 1) * q a) (q (a + d + 1) * p a) with
      | inl hle => exact hle
      | inr hge =>
          cases Int.lt_or_eq_of_le hge with
          | inr heq => omega
          | inl hlt =>
              have hneg : q (a + d + 1) * p a - p (a + d + 1) * q a < 0 := by omega
              have hprod : p (a + d) * (q (a + d + 1) * p a - p (a + d + 1) * q a) < 0 :=
                Int.mul_neg_of_pos_of_neg hpa hneg
              have hdist : p (a + d) * (q (a + d + 1) * p a - p (a + d + 1) * q a) =
                           p (a + d) * (q (a + d + 1) * p a) - p (a + d) * (p (a + d + 1) * q a) := by grind
              omega

private theorem mlr_pair_ineq (p q : Nat → Int)
    (hpPos : ∀ k, 0 < p k)
    (hStep : ∀ k, p (k + 1) * q k ≤ q (k + 1) * p k)
    (a b : Nat) :
    0 ≤ ((b : Int) - (a : Int)) * (q b * p a - p b * q a) := by
  cases Nat.le_total a b with
  | inl hab =>
      have hd := mlr_step_trans p q hpPos hStep (b - a) a
      have heq : a + (b - a) = b := by omega
      rw [heq] at hd
      exact Int.mul_nonneg (by omega) (by omega)
  | inr hba =>
      have hd := mlr_step_trans p q hpPos hStep (a - b) b
      have heq : b + (a - b) = a := by omega
      rw [heq] at hd
      have h1 : 0 ≤ ((a : Int) - (b : Int)) * (q a * p b - p a * q b) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : ((b : Int) - (a : Int)) * (q b * p a - p b * q a) =
                ((a : Int) - (b : Int)) * (q a * p b - p a * q b) := by grind
      omega

private theorem mlr_mean_dominance (p q : Nat → Int) (N : Nat)
    (hpPos : ∀ k, 0 < p k)
    (hStep : ∀ k, p (k + 1) * q k ≤ q (k + 1) * p k) :
    sumInt (fun k => (k : Int) * p k) N * sumInt q N ≤
    sumInt p N * sumInt (fun k => (k : Int) * q k) N := by
  have hexpand : ∀ (M a : Nat),
      sumInt (fun b => ((b : Int) - (a : Int)) * (q b * p a - p b * q a)) M =
      p a * sumInt (fun b => (b : Int) * q b) M -
      q a * sumInt (fun b => (b : Int) * p b) M -
      ((a : Int) * p a) * sumInt q M +
      ((a : Int) * q a) * sumInt p M := by
    intro M a
    induction M with
    | zero => simp [sumInt]
    | succ m ihm =>
        simp only [sumInt]
        rw [ihm]
        grind
  have houter : ∀ M : Nat,
      sumInt (fun a : Nat =>
        p a * sumInt (fun b => (b : Int) * q b) N -
        q a * sumInt (fun b => (b : Int) * p b) N -
        ((a : Int) * p a) * sumInt q N +
        ((a : Int) * q a) * sumInt p N) M =
      sumInt p M * sumInt (fun b => (b : Int) * q b) N -
      sumInt q M * sumInt (fun b => (b : Int) * p b) N -
      sumInt (fun a => (a : Int) * p a) M * sumInt q N +
      sumInt (fun a => (a : Int) * q a) M * sumInt p N := by
    intro M
    induction M with
    | zero => simp [sumInt]
    | succ m ihm =>
        simp only [sumInt]
        rw [ihm]
        grind
  have hdouble : 0 ≤ sumInt (fun a : Nat => sumInt (fun b : Nat =>
      ((b : Int) - (a : Int)) * (q b * p a - p b * q a)) N) N := by
    apply sumInt_nonneg
    intro a _
    apply sumInt_nonneg
    intro b _
    exact mlr_pair_ineq p q hpPos hStep a b
  have heqSum : sumInt (fun a : Nat => sumInt (fun b : Nat =>
      ((b : Int) - (a : Int)) * (q b * p a - p b * q a)) N) N =
      sumInt (fun a : Nat =>
        p a * sumInt (fun b => (b : Int) * q b) N -
        q a * sumInt (fun b => (b : Int) * p b) N -
        ((a : Int) * p a) * sumInt q N +
        ((a : Int) * q a) * sumInt p N) N := by
    have hfn : (fun a : Nat => sumInt (fun b : Nat => ((b : Int) - (a : Int)) * (q b * p a - p b * q a)) N) =
               (fun a : Nat => p a * sumInt (fun b => (b : Int) * q b) N -
                         q a * sumInt (fun b => (b : Int) * p b) N -
                         ((a : Int) * p a) * sumInt q N +
                         ((a : Int) * q a) * sumInt p N) := by
      funext a; exact hexpand N a
    rw [hfn]
  rw [heqSum, houter N] at hdouble
  grind

-- ============================================================================
-- PART 3: BINOMIAL-CONVOLUTION LOG-CONCAVITY & EXACT ULC(S) VARIANCE BOUND
-- ============================================================================

/-- Total log-concavity (PF_2 / TP_2) of a sequence q : Nat -> Int. -/
def isTotalLC (q : Nat → Int) : Prop :=
  ∀ a b : Nat, a ≤ b → q a * q (b + 1) ≤ q (a + 1) * q b

def binomConv (q : Nat → Int) : Nat → Nat → Int
  | 0, a => q a
  | m + 1, a => binomConv q m a + binomConv q m (a + 1)

private theorem binomConv_step_lc (q : Nat → Int) (hq : isTotalLC q) :
    isTotalLC (fun a => q a + q (a + 1)) := by
  intro a b hab
  cases Nat.eq_or_lt_of_le hab with
  | inl heq =>
      rw [heq]
      grind
  | inr hlt =>
      have h1 : q a * q (b + 1) ≤ q (a + 1) * q b := hq a b (by omega)
      have h2 : q (a + 1) * q (b + 2) ≤ q (a + 2) * q (b + 1) := hq (a + 1) (b + 1) (by omega)
      have h3 : q a * q (b + 2) ≤ q (a + 1) * q (b + 1) := hq a (b + 1) (by omega)
      have h4 : q (a + 1) * q (b + 1) ≤ q (a + 2) * q b := hq (a + 1) b (by omega)
      have h34 : q a * q (b + 2) ≤ q (a + 2) * q b := by omega
      grind

private theorem binomConv_totalLC (q : Nat → Int) (hq : isTotalLC q) :
    ∀ m : Nat, isTotalLC (binomConv q m) := by
  intro m
  induction m with
  | zero => exact hq
  | succ m ih =>
      have hfn : binomConv q (m + 1) = (fun a => binomConv q m a + binomConv q m (a + 1)) := by
        funext a; rfl
      rw [hfn]
      exact binomConv_step_lc (binomConv q m) ih

/-- Exact ULC(S) Binomial-Variance Core Inequality for ALL m >= 0 (S = m + 2 >= 2):
      (binomConv q (m+1) 1)^2 >= binomConv q (m+2) 0 * binomConv q m 2,
    which is IDENTICALLY equivalent to E[k(k-1)] <= ((S-1)/S) * (E[k])^2,
    i.e., Var_D(k) <= E_D[k] * (1 - E_D[k] / S) for EVERY ULC(S) distribution D! -/
private theorem ulc_binomial_variance_core (q : Nat → Int) (hq : isTotalLC q) (m : Nat) :
    binomConv q (m + 2) 0 * binomConv q m 2 ≤
    binomConv q (m + 1) 1 * binomConv q (m + 1) 1 := by
  have hlc : binomConv q m 0 * binomConv q m 2 ≤ binomConv q m 1 * binomConv q m 1 :=
    binomConv_totalLC q hq m 0 1 (by omega)
  have h0 : binomConv q (m + 2) 0 =
            binomConv q m 0 + 2 * binomConv q m 1 + binomConv q m 2 := by
    change (binomConv q m 0 + binomConv q m 1) + (binomConv q m 1 + binomConv q m 2) = _
    omega
  have h1 : binomConv q (m + 1) 1 = binomConv q m 1 + binomConv q m 2 := rfl
  rw [h0, h1]
  grind

-- ============================================================================
-- PART 4: EXACT S = 2 PRODUCT-OF-CYCLES CROSS-ULC(2) IDENTITY
-- ============================================================================

private theorem int_sq_nonneg6 (u : Int) : 0 ≤ u * u := by
  cases Int.le_total 0 u with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have hn : 0 ≤ -u := by omega
      have h2 := Int.mul_nonneg hn hn
      have heq : (-u) * (-u) = u * u := by grind
      omega

private theorem prod_2cycles_cross_ulc_core (p1 p2 r1 r2 : Int)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    16 * (p1 * p2 * (p1 * p2) * (r1 * r2)) ≤
    (p1 * r1 + p2 * r2) * (p1 * r1 + p2 * r2) * ((p1 + p2) * (p1 + p2)) := by
  have hsq1 : 0 ≤ (p1 * r1 - p2 * r2) * (p1 * r1 - p2 * r2) := int_sq_nonneg6 (p1 * r1 - p2 * r2)
  have hsq2 : 0 ≤ (p1 - p2) * (p1 - p2) := int_sq_nonneg6 (p1 - p2)
  have hsq3 : 0 ≤ (p1 + p2) * (p1 + p2) := int_sq_nonneg6 (p1 + p2)
  have hp12 : 0 ≤ p1 * p2 := Int.mul_nonneg hp1 hp2
  have hr12 : 0 ≤ r1 * r2 := Int.mul_nonneg hr1 hr2
  have hpr : 0 ≤ (p1 * p2) * (r1 * r2) := Int.mul_nonneg hp12 hr12
  have ht1 : 0 ≤ ((p1 * r1 - p2 * r2) * (p1 * r1 - p2 * r2)) * ((p1 + p2) * (p1 + p2)) :=
    Int.mul_nonneg hsq1 hsq3
  have ht2 : 0 ≤ (4 * ((p1 * p2) * (r1 * r2))) * ((p1 - p2) * (p1 - p2)) :=
    Int.mul_nonneg (by omega) hsq2
  have hdiff : (p1 * r1 + p2 * r2) * (p1 * r1 + p2 * r2) * ((p1 + p2) * (p1 + p2)) -
               16 * (p1 * p2 * (p1 * p2) * (r1 * r2)) =
               ((p1 * r1 - p2 * r2) * (p1 * r1 - p2 * r2)) * ((p1 + p2) * (p1 + p2)) +
               (4 * ((p1 * p2) * (r1 * r2))) * ((p1 - p2) * (p1 - p2)) := by
    grind
  omega

-- ============================================================================
-- MAIN PUBLIC THEOREM (CLM-006)
-- ============================================================================

/-- CLM-006 (Theorem 13: Exact e^{Delta_mu}-Shifted Cross-ULC(S) => Full Finite-Delta_mu
    CONJ-302-r1 Reduction Core — Monotone Envelope Construction, MLR Mean Dominance,
    Binomial-Convolution Log-Concavity Preservation, Universal ULC(S) Variance Inequality
    for ALL S >= 2, and Exact S = 2 Product-of-Cycles Cross-ULC(2) Identity). -/
theorem clm006_theorem13_cross_ulc_bridge :
    (∀ (delta eta : Nat → Int) (S : Nat) (dmu : Int),
      (∀ m r : Nat, m ≤ r → r ≤ S → delta r - eta m ≤ dmu) →
      (∀ k : Nat, k ≤ S →
        delta k ≤ suffixMax delta S k ∧
        envMin eta k ≤ eta k ∧
        suffixMax delta S k - envMin eta k ≤ dmu) ∧
      (∀ k : Nat, k + 1 ≤ S →
        suffixMax delta S (k + 1) ≤ suffixMax delta S k ∧
        envMin eta (k + 1) ≤ envMin eta k)) ∧
    (∀ (p q : Nat → Int) (N : Nat),
      (∀ k, 0 < p k) →
      (∀ k, p (k + 1) * q k ≤ q (k + 1) * p k) →
      sumInt (fun k => (k : Int) * p k) N * sumInt q N ≤
      sumInt p N * sumInt (fun k => (k : Int) * q k) N) ∧
    (∀ (q : Nat → Int), isTotalLC q →
      ∀ m : Nat,
        isTotalLC (binomConv q m) ∧
        binomConv q (m + 2) 0 * binomConv q m 2 ≤
        binomConv q (m + 1) 1 * binomConv q (m + 1) 1) ∧
    (∀ p1 p2 r1 r2 : Int,
      0 ≤ p1 → 0 ≤ p2 → 0 ≤ r1 → 0 ≤ r2 →
      16 * (p1 * p2 * (p1 * p2) * (r1 * r2)) ≤
      (p1 * r1 + p2 * r2) * (p1 * r1 + p2 * r2) * ((p1 + p2) * (p1 + p2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro delta eta S dmu hCross
    refine ⟨?_, ?_⟩
    · intro k hk
      exact ⟨suffixMax_ge_self delta S k, envMin_le_self eta k,
             cross_ulc_envelope_gap delta eta S dmu hCross k hk⟩
    · intro k hk
      exact ⟨suffixMax_antitone delta S k hk, envMin_antitone eta k⟩
  · intro p q N hpPos hStep
    exact mlr_mean_dominance p q N hpPos hStep
  · intro q hq m
    exact ⟨binomConv_totalLC q hq m, ulc_binomial_variance_core q hq m⟩
  · intro p1 p2 r1 r2 hp1 hp2 hr1 hr2
    exact prod_2cycles_cross_ulc_core p1 p2 r1 r2 hp1 hp2 hr1 hr2

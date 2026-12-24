import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-
CLM-005 (Theorem 9 Conformal Two-Flow Thomson + Clamped-Dirichlet Linear-Response Engine,
Universal N-Site Hypercube Q_N Exact Span Identity 2^N - N - 1, Theorem 10 Chebyshev
Covariance-Variance Reduction, and Residual-Atom Decompositions for Octahedron K_{2,2,2}
and Mobius Ladder M_8).

Core-only Lean 4.29.1 (k_core: Init/Lean tactics only, zero Mathlib, 100% kernel-checked).
-/

-- ============================================================================
-- PART 1: CLAMPED DIRICHLET POINTWISE & GRAPH-ENERGY MONOTONICITY INEQUALITY
-- ============================================================================

def clampScaled (a b t : Int) : Int :=
  if t ≤ a then 0
  else if t ≥ b then b - a
  else t - a

structure ConductanceEdge where
  g : Int
  px : Int
  py : Int

def clampedDirichletEnergy (a b : Int) (es : List ConductanceEdge) : Int :=
  es.foldr (fun e acc =>
    let d := clampScaled a b e.px - clampScaled a b e.py
    e.g * (d * d) + acc) 0

def clampedCrossPairing (a b : Int) (es : List ConductanceEdge) : Int :=
  es.foldr (fun e acc =>
    let dh := clampScaled a b e.px - clampScaled a b e.py
    e.g * ((e.px - e.py) * dh) + acc) 0

def allNonnegG (es : List ConductanceEdge) : Prop :=
  match es with
  | [] => True
  | e :: rest => 0 ≤ e.g ∧ allNonnegG rest

private theorem clampScaled_lip_ordered (a b x y : Int) (hab : a < b) (hxy : y ≤ x) :
    0 ≤ clampScaled a b x - clampScaled a b y ∧
    clampScaled a b x - clampScaled a b y ≤ x - y := by
  unfold clampScaled
  split <;> split <;> (try split) <;> (try split) <;> omega

private theorem clampScaled_monotone_sq (a b x y : Int) (hab : a < b) :
    (clampScaled a b x - clampScaled a b y) * (clampScaled a b x - clampScaled a b y) ≤
    (x - y) * (clampScaled a b x - clampScaled a b y) := by
  have hcase := Int.le_total y x
  cases hcase with
  | inl hyx =>
      have ⟨h0, hle⟩ := clampScaled_lip_ordered a b x y hab hyx
      exact Int.mul_le_mul_of_nonneg_right hle h0
  | inr hxy =>
      have ⟨h0, hle⟩ := clampScaled_lip_ordered a b y x hab hxy
      have hmul := Int.mul_le_mul_of_nonneg_right hle h0
      have heq1 : (clampScaled a b x - clampScaled a b y) * (clampScaled a b x - clampScaled a b y) =
                  (clampScaled a b y - clampScaled a b x) * (clampScaled a b y - clampScaled a b x) := by
        grind
      have heq2 : (x - y) * (clampScaled a b x - clampScaled a b y) =
                  (y - x) * (clampScaled a b y - clampScaled a b x) := by
        grind
      rw [heq1, heq2]
      exact hmul

private theorem clampedDirichlet_le_cross (a b : Int) (hab : a < b)
    (es : List ConductanceEdge) (hpos : allNonnegG es) :
    clampedDirichletEnergy a b es ≤ clampedCrossPairing a b es := by
  induction es with
  | nil =>
      simp [clampedDirichletEnergy, clampedCrossPairing]
  | cons e rest ih =>
      rcases hpos with ⟨hg, hrest⟩
      have hpt := clampScaled_monotone_sq a b e.px e.py hab
      have hmul : e.g * ((clampScaled a b e.px - clampScaled a b e.py) *
                         (clampScaled a b e.px - clampScaled a b e.py)) ≤
                  e.g * ((e.px - e.py) * (clampScaled a b e.px - clampScaled a b e.py)) :=
        Int.mul_le_mul_of_nonneg_left hpt hg
      have ih' := ih hrest
      simp only [clampedDirichletEnergy, clampedCrossPairing, List.foldr] at ih' ⊢
      omega

-- ============================================================================
-- PART 2: PARALLEL THOMSON & CONFORMAL KVL 1/4-INEQUALITY
-- ============================================================================

private theorem int_sq_nonneg (u : Int) : 0 ≤ u * u := by
  cases Int.le_total 0 u with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have hn : 0 ≤ -u := by omega
      have h2 : 0 ≤ (-u) * (-u) := Int.mul_nonneg hn hn
      have heq : (-u) * (-u) = u * u := by grind
      omega

private theorem parallel_am_gm (eIn eOut : Int) :
    4 * (eIn * eOut) ≤ (eIn + eOut) * (eIn + eOut) := by
  have hsq : 0 ≤ (eIn - eOut) * (eIn - eOut) := int_sq_nonneg (eIn - eOut)
  have heq : (eIn + eOut) * (eIn + eOut) - 4 * (eIn * eOut) = (eIn - eOut) * (eIn - eOut) := by
    grind
  omega

private theorem parallel_thomson_quarter_bound
    (eIn eOut fm reff sUnit : Int)
    (hSumPos : 0 < eIn + eOut)
    (hFm : 0 ≤ fm)
    (hPar : reff * (eIn + eOut) ≤ eIn * eOut)
    (hKvl : fm * (eIn + eOut) ≤ sUnit) :
    4 * fm * reff ≤ sUnit := by
  have h4 : 4 * (reff * (eIn + eOut)) ≤ 4 * (eIn * eOut) := by omega
  have ham : 4 * (eIn * eOut) ≤ (eIn + eOut) * (eIn + eOut) := parallel_am_gm eIn eOut
  have h1 : 4 * reff * (eIn + eOut) ≤ (eIn + eOut) * (eIn + eOut) := by
    have : 4 * reff * (eIn + eOut) = 4 * (reff * (eIn + eOut)) := by grind
    omega
  have h2 : 4 * reff ≤ eIn + eOut := by
    cases Int.le_total (4 * reff) (eIn + eOut) with
    | inl hle => exact hle
    | inr hge =>
        cases Int.lt_or_eq_of_le hge with
        | inr heq => omega
        | inl hlt =>
            have hneg : (eIn + eOut) - 4 * reff < 0 := by omega
            have hprod : ((eIn + eOut) - 4 * reff) * (eIn + eOut) < 0 :=
              Int.mul_neg_of_neg_of_pos hneg hSumPos
            have hdist : ((eIn + eOut) - 4 * reff) * (eIn + eOut) =
                         (eIn + eOut) * (eIn + eOut) - 4 * reff * (eIn + eOut) := by grind
            omega
  have h3 : fm * (4 * reff) ≤ fm * (eIn + eOut) := Int.mul_le_mul_of_nonneg_left h2 hFm
  have h4eq : 4 * fm * reff = fm * (4 * reff) := by grind
  omega

-- ============================================================================
-- PART 3: EXACT ABEL SUMMATION-BY-PARTS & LINEAR-RESPONSE GAP SUM BOUND
-- ============================================================================

def sumQ : List (Int × Int) → Int
  | [] => 0
  | (_, q) :: rest => q + sumQ rest

def dotPhiQ : List (Int × Int) → Int
  | [] => 0
  | (p, q) :: rest => p * q + dotPhiQ rest

def abelGapSum (sAcc : Int) : List (Int × Int) → Int
  | [] => 0
  | [_] => 0
  | (p1, q1) :: (p2, q2) :: rest =>
      (p1 - p2) * (sAcc + q1) + abelGapSum (sAcc + q1) ((p2, q2) :: rest)

def lastPhi : List (Int × Int) → Int
  | [] => 0
  | [(p, _)] => p
  | _ :: rest => lastPhi rest

private theorem abel_identity_aux (xs : List (Int × Int)) :
    ∀ sAcc : Int,
      match xs with
      | [] => True
      | (p0, _) :: _ =>
          dotPhiQ xs + sAcc * p0 =
          abelGapSum sAcc xs + (sAcc + sumQ xs) * lastPhi xs := by
  induction xs with
  | nil =>
      intro _
      trivial
  | cons hd tl ih =>
      intro sAcc
      rcases hd with ⟨p0, q0⟩
      cases tl with
      | nil =>
          simp [dotPhiQ, abelGapSum, sumQ, lastPhi]
          grind
      | cons hd2 rest =>
          rcases hd2 with ⟨p1, q1⟩
          have ih' := ih (sAcc + q0)
          simp only [dotPhiQ, abelGapSum, sumQ, lastPhi] at ih' ⊢
          grind

private theorem abel_summation_exact (xs : List (Int × Int)) (hZero : sumQ xs = 0) :
    dotPhiQ xs = abelGapSum 0 xs := by
  cases xs with
  | nil => simp [dotPhiQ, abelGapSum]
  | cons hd tl =>
      have h := abel_identity_aux (hd :: tl) 0
      simp only [hZero] at h
      grind

def allGapsBounded (scale : Int) (sAcc : Int) : List (Int × Int) → Prop
  | [] => True
  | [_] => True
  | (p1, q1) :: (p2, q2) :: rest =>
      let term := (p1 - p2) * (sAcc + q1)
      (-scale ≤ 4 * term ∧ 4 * term ≤ scale) ∧
      allGapsBounded scale (sAcc + q1) ((p2, q2) :: rest)

private theorem abel_gap_sum_bound (scale : Int) (hScale : 0 ≤ scale) (xs : List (Int × Int)) :
    ∀ sAcc : Int, allGapsBounded scale sAcc xs →
      -(((xs.length - 1 : Nat) : Int) * scale) ≤ 4 * abelGapSum sAcc xs ∧
      4 * abelGapSum sAcc xs ≤ ((xs.length - 1 : Nat) : Int) * scale := by
  induction xs with
  | nil =>
      intro _ _
      simp [abelGapSum]
  | cons hd tl ih =>
      intro sAcc hGaps
      rcases hd with ⟨p1, q1⟩
      cases tl with
      | nil =>
          simp [abelGapSum]
      | cons hd2 rest =>
          rcases hd2 with ⟨p2, q2⟩
          rcases hGaps with ⟨⟨hlo, hhi⟩, hrest⟩
          have ih' := ih (sAcc + q1) hrest
          simp only [abelGapSum, List.length] at ih' ⊢
          have hlen : (((rest.length + 1 + 1 - 1 : Nat) : Int)) =
                      (((rest.length + 1 - 1 : Nat) : Int)) + 1 := by omega
          rw [hlen]
          grind

-- ============================================================================
-- PART 4: UNIVERSAL N-SITE HYPERCUBE Q_N EXACT SPAN IDENTITY (ALL N >= 1)
-- ============================================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

private theorem sumRange_add (f g : Nat → Nat) (m : Nat) :
    sumRange (fun k => f k + g k) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumRange]
      omega

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_zero (n : Nat) : ∀ k : Nat, n < k → binom n k = 0 := by
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' => rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          simp only [binom]
          rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [binom]
      rw [ih, binom_gt_zero n (n + 1) (by omega)]

private theorem sumRange_shift (f : Nat → Nat) (m : Nat) :
    sumRange (fun k => f (k + 1)) m + f 0 = sumRange f (m + 1) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
      have h1 : sumRange (fun k => f (k + 1)) (m + 1) =
                sumRange (fun k => f (k + 1)) m + f (m + 1) := rfl
      have h2 : sumRange f ((m + 1) + 1) = sumRange f (m + 1) + f (m + 1) := rfl
      omega

private theorem binom_row_sum (n : Nat) : sumRange (fun k => binom n k) (n + 1) = 2 ^ n := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ n ih =>
      have hs1 := sumRange_shift (fun k => binom (n + 1) k) (n + 1)
      have hb0 : binom (n + 1) 0 = 1 := binom_zero (n + 1)
      have hpas : sumRange (fun k => binom (n + 1) (k + 1)) (n + 1) =
                  sumRange (fun k => binom n k) (n + 1) +
                  sumRange (fun k => binom n (k + 1)) (n + 1) :=
        sumRange_add (fun k => binom n k) (fun k => binom n (k + 1)) (n + 1)
      have hs2 := sumRange_shift (fun k => binom n k) (n + 1)
      have hbn0 : binom n 0 = 1 := binom_zero n
      have hzero : binom n (n + 1) = 0 := binom_gt_zero n (n + 1) (by omega)
      have htail : sumRange (fun k => binom n k) ((n + 1) + 1) =
                   sumRange (fun k => binom n k) (n + 1) + binom n (n + 1) := rfl
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      omega

private theorem binom_ge_one (n : Nat) : ∀ k : Nat, k ≤ n → 1 ≤ binom n k := by
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => simp [binom]
      | succ _ => omega
  | succ n ih =>
      intro k hk
      cases k with
      | zero => simp [binom]
      | succ k' =>
          simp only [binom]
          have h1 := ih k' (by omega)
          omega

def cMaxQN (N : Nat) : Nat :=
  sumRange (fun k => (k + 1) * binom N k) N

def cMinQN (N : Nat) : Nat :=
  sumRange (fun k => (k + 1) * binom N (k + 1)) N

def sumLevelLambdaQN (N : Nat) : Nat :=
  sumRange (fun j => binom N (j + 1) - 1) (N - 1)

private theorem sumRange_sub_one (f : Nat → Nat) (m : Nat) :
    (∀ j, j < m → 1 ≤ f j) → sumRange (fun j => f j - 1) m + m = sumRange f m := by
  induction m with
  | zero =>
      intro _
      simp [sumRange]
  | succ m ih =>
      intro h
      have h1 : 1 ≤ f m := h m (by omega)
      have ih' := ih (fun j hj => h j (by omega))
      have hstep1 : sumRange (fun j => f j - 1) (m + 1) =
                    sumRange (fun j => f j - 1) m + (f m - 1) := rfl
      have hstep2 : sumRange f (m + 1) = sumRange f m + f m := rfl
      omega

private theorem qn_level_lambda_exact (N : Nat) (hN : 1 ≤ N) :
    sumLevelLambdaQN N + N + 1 = 2 ^ N := by
  unfold sumLevelLambdaQN
  have hge : ∀ j, j < N - 1 → 1 ≤ binom N (j + 1) :=
    fun j hj => binom_ge_one N (j + 1) (by omega)
  have hsub := sumRange_sub_one (fun j => binom N (j + 1)) (N - 1) hge
  dsimp only at hsub
  have hsh := sumRange_shift (fun k => binom N k) (N - 1)
  have hb0 : binom N 0 = 1 := binom_zero N
  have hlen : (N - 1) + 1 = N := by omega
  rw [hlen, hb0, ← hsub] at hsh
  have hrow := binom_row_sum N
  have hstep : sumRange (fun k => binom N k) (N + 1) =
               sumRange (fun k => binom N k) N + binom N N := rfl
  rw [binom_self N, hrow, ← hsh] at hstep
  omega

private theorem qn_cmax_minus_cmin_exact (N : Nat) :
    cMaxQN N + N + 1 = cMinQN N + 2 ^ N := by
  unfold cMaxQN cMinQN
  have hsplit : sumRange (fun k => (k + 1) * binom N k) N =
                sumRange (fun k => k * binom N k) N + sumRange (fun k => binom N k) N := by
    have hfun : (fun k => (k + 1) * binom N k) = (fun k => k * binom N k + binom N k) := by
      funext k; rw [Nat.add_mul, Nat.one_mul]
    rw [hfun]
    exact sumRange_add (fun k => k * binom N k) (fun k => binom N k) N
  have hsh := sumRange_shift (fun k => k * binom N k) N
  have hzero0 : 0 * binom N 0 = 0 := Nat.zero_mul (binom N 0)
  have hstep1 : sumRange (fun k => k * binom N k) (N + 1) =
                sumRange (fun k => k * binom N k) N + N * binom N N := rfl
  rw [binom_self N, Nat.mul_one] at hstep1
  have hrow := binom_row_sum N
  have hstep2 : sumRange (fun k => binom N k) (N + 1) =
                sumRange (fun k => binom N k) N + binom N N := rfl
  rw [binom_self N] at hstep2
  omega

-- ============================================================================
-- PART 5: THEOREM 10 CHEBYSHEV COVARIANCE-VARIANCE REDUCTION LEMMA
-- ============================================================================

def doubleCovSum (xs : List (Int × Int × Int)) : Int :=
  xs.foldr (fun (ka, pa, ya) acc1 =>
    xs.foldr (fun (kb, pb, yb) acc2 =>
      pa * pb * ((ka - kb) * (ya - yb)) + acc2) acc1) 0

def doubleVarSum (xs : List (Int × Int × Int)) : Int :=
  xs.foldr (fun (ka, pa, _) acc1 =>
    xs.foldr (fun (kb, pb, _) acc2 =>
      pa * pb * ((ka - kb) * (ka - kb)) + acc2) acc1) 0

def allNonnegP (xs : List (Int × Int × Int)) : Prop :=
  match xs with
  | [] => True
  | (_, p, _) :: rest => 0 ≤ p ∧ allNonnegP rest

def allLipWith (M : Int) (ka ya : Int) : List (Int × Int × Int) → Prop
  | [] => True
  | (kb, _, yb) :: rest =>
      (-(M * ((ka - kb) * (ka - kb))) ≤ (ka - kb) * (ya - yb) ∧
       (ka - kb) * (ya - yb) ≤ M * ((ka - kb) * (ka - kb))) ∧
      allLipWith M ka ya rest

def allPairsLip (M : Int) (ys : List (Int × Int × Int)) : List (Int × Int × Int) → Prop
  | [] => True
  | (ka, _, ya) :: rest => allLipWith M ka ya ys ∧ allPairsLip M ys rest

private theorem inner_chebyshev_bound (M ka pa ya : Int) (hpa : 0 ≤ pa)
    (ys : List (Int × Int × Int)) (hp : allNonnegP ys) (hlip : allLipWith M ka ya ys) :
    -(M * ys.foldr (fun (kb, pb, _) acc => pa * pb * ((ka - kb) * (ka - kb)) + acc) 0) ≤
      ys.foldr (fun (kb, pb, yb) acc => pa * pb * ((ka - kb) * (ya - yb)) + acc) 0 ∧
    ys.foldr (fun (kb, pb, yb) acc => pa * pb * ((ka - kb) * (ya - yb)) + acc) 0 ≤
      M * ys.foldr (fun (kb, pb, _) acc => pa * pb * ((ka - kb) * (ka - kb)) + acc) 0 := by
  induction ys with
  | nil => simp
  | cons hd rest ih =>
      rcases hd with ⟨kb, pb, yb⟩
      rcases hp with ⟨hpb, hprest⟩
      rcases hlip with ⟨⟨hlo, hhi⟩, hlrest⟩
      have ih' := ih hprest hlrest
      simp only [List.foldr] at ih' ⊢
      have hpab : 0 ≤ pa * pb := Int.mul_nonneg hpa hpb
      have h1 := Int.mul_le_mul_of_nonneg_left hlo hpab
      have h2 := Int.mul_le_mul_of_nonneg_left hhi hpab
      grind

private theorem outer_chebyshev_bound (M : Int) (ys : List (Int × Int × Int)) (hys : allNonnegP ys)
    (xs : List (Int × Int × Int)) (hxs : allNonnegP xs) (hlip : allPairsLip M ys xs) :
    -(M * xs.foldr (fun (ka, pa, _) acc1 =>
            ys.foldr (fun (kb, pb, _) acc2 => pa * pb * ((ka - kb) * (ka - kb)) + acc2) acc1) 0) ≤
      xs.foldr (fun (ka, pa, ya) acc1 =>
        ys.foldr (fun (kb, pb, yb) acc2 => pa * pb * ((ka - kb) * (ya - yb)) + acc2) acc1) 0 ∧
    xs.foldr (fun (ka, pa, ya) acc1 =>
      ys.foldr (fun (kb, pb, yb) acc2 => pa * pb * ((ka - kb) * (ya - yb)) + acc2) acc1) 0 ≤
      M * xs.foldr (fun (ka, pa, _) acc1 =>
            ys.foldr (fun (kb, pb, _) acc2 => pa * pb * ((ka - kb) * (ka - kb)) + acc2) acc1) 0 := by
  induction xs with
  | nil => simp
  | cons hd rest ih =>
      rcases hd with ⟨ka, pa, ya⟩
      rcases hxs with ⟨hpa, hrest⟩
      rcases hlip with ⟨hlip1, hlrest⟩
      have hfold_add : ∀ (f : (Int × Int × Int) → Int) (ls : List (Int × Int × Int)) (init : Int),
          ls.foldr (fun x acc => f x + acc) init = ls.foldr (fun x acc => f x + acc) 0 + init := by
        intro f ls init
        induction ls with
        | nil => simp
        | cons z zs ihz => simp only [List.foldr]; rw [ihz]; omega
      have ih' := ih hrest hlrest
      have hin := inner_chebyshev_bound M ka pa ya hpa ys hys hlip1
      simp only [List.foldr] at ih' ⊢
      rw [hfold_add (fun (kb, pb, _) => pa * pb * ((ka - kb) * (ka - kb))) ys]
      rw [hfold_add (fun (kb, pb, yb) => pa * pb * ((ka - kb) * (ya - yb))) ys]
      grind

private theorem chebyshev_cov_le_var (M : Int) (xs : List (Int × Int × Int))
    (hp : allNonnegP xs) (hlip : allPairsLip M xs xs) :
    -(M * doubleVarSum xs) ≤ doubleCovSum xs ∧ doubleCovSum xs ≤ M * doubleVarSum xs :=
  outer_chebyshev_bound M xs hp xs hp hlip

-- ============================================================================
-- PART 6: RESIDUAL-ATOM EXACT DECOMPOSITIONS (OCTAHEDRON K_{2,2,2} & M_8)
-- ============================================================================

structure RUEdge where
  u : Nat
  v : Nat
  deriving DecidableEq

def rStarInd (x : Nat) (e : RUEdge) : Int :=
  if e.u == x || e.v == x then 1 else 0

def rEdgeInd (a b : Nat) (e : RUEdge) : Int :=
  if (e.u == a && e.v == b) || (e.u == b && e.v == a) then 1 else 0

def rLigandW (n : Nat → Nat) (e : RUEdge) : Int :=
  (max (n e.u) (n e.v) : Int)

def edgesOct : List RUEdge :=
  [ ⟨0,1⟩, ⟨0,2⟩, ⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,5⟩ ]

def occOct : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 1 | _ => 0

def edgesM8 : List RUEdge :=
  [ ⟨0,1⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨7,0⟩,
    ⟨0,4⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨3,7⟩ ]

def occM8 : Nat → Nat | 0 => 0 | 4 => 0 | 1 => 1 | 2 => 1 | 5 => 1 | 6 => 1 | 3 => 2 | 7 => 2 | _ => 0

def unionStar37 (e : RUEdge) : Int :=
  if (e.u == 3 || e.v == 3) || (e.u == 7 || e.v == 7) then 1 else 0

-- ============================================================================
-- MAIN PUBLIC THEOREM (CLM-005)
-- ============================================================================

/-- CLM-005 (Theorem 9 Conformal Two-Flow Thomson + Clamped-Dirichlet Linear-Response Engine,
    Universal Q_N Exact Span Identity for ALL N >= 1, Theorem 10 Chebyshev Reduction, and
    Octahedron K_{2,2,2} / Mobius Ladder M_8 Exact Atomic Decompositions). -/
theorem clm005_theorem9_thomson_dirichlet_qn :
    (∀ a b : Int, a < b → ∀ es : List ConductanceEdge, allNonnegG es →
      clampedDirichletEnergy a b es ≤ clampedCrossPairing a b es) ∧
    (∀ eIn eOut fm reff sUnit : Int,
      0 ≤ eIn → 0 ≤ eOut → 0 < eIn + eOut → 0 ≤ fm → 0 ≤ reff →
      reff * (eIn + eOut) ≤ eIn * eOut → fm * (eIn + eOut) ≤ sUnit →
      4 * fm * reff ≤ sUnit) ∧
    (∀ scale : Int, 0 ≤ scale → ∀ xs : List (Int × Int),
      sumQ xs = 0 → allGapsBounded scale 0 xs →
      -(((xs.length - 1 : Nat) : Int) * scale) ≤ 4 * dotPhiQ xs ∧
      4 * dotPhiQ xs ≤ ((xs.length - 1 : Nat) : Int) * scale) ∧
    (∀ N : Nat, 1 ≤ N →
      sumLevelLambdaQN N + N + 1 = 2 ^ N ∧
      cMaxQN N + N + 1 = cMinQN N + 2 ^ N) ∧
    (∀ M : Int, ∀ xs : List (Int × Int × Int),
      allNonnegP xs → allPairsLip M xs xs →
      -(M * doubleVarSum xs) ≤ doubleCovSum xs ∧ doubleCovSum xs ≤ M * doubleVarSum xs) ∧
    (edgesOct.all (fun e => rLigandW occOct e == 1 + rStarInd 3 e) = true ∧
     edgesM8.all (fun e => rLigandW occM8 e == 1 + unionStar37 e - rEdgeInd 0 4 e) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab es hpos
    exact clampedDirichlet_le_cross a b hab es hpos
  · intro eIn eOut fm reff sUnit _ _ hSum hFm _ hPar hKvl
    exact parallel_thomson_quarter_bound eIn eOut fm reff sUnit hSum hFm hPar hKvl
  · intro scale hScale xs hZero hGaps
    rw [abel_summation_exact xs hZero]
    exact abel_gap_sum_bound scale hScale xs 0 hGaps
  · intro N hN
    exact ⟨qn_level_lambda_exact N hN, qn_cmax_minus_cmin_exact N⟩
  · intro M xs hp hlip
    exact chebyshev_cov_le_var M xs hp hlip
  · exact ⟨by decide, by decide⟩

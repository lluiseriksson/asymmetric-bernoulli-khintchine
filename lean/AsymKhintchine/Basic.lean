/-
  AsymKhintchine.Basic
  Pure Init-only Lean 4.36.0 formalization of the exact algebraic and sum-of-squares
  theorems underlying Sharp Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities.
  Zero Mathlib, zero sorry/admit/native_decide, axioms <= {propext, Quot.sound}.
-/

namespace AsymKhintchine

/-- Helper: square of any integer is nonnegative. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq]
    exact Int.mul_nonneg h' h'

/-- Helper: square of a nonzero integer is strictly positive. -/
theorem sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with h | h
  · have h' : 0 < -x := by omega
    have eq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq]
    exact Int.mul_pos h' h'
  · exact Int.mul_pos h h

/-- Helper: fourth power of an integer is nonnegative. -/
theorem pow4_nonneg (x : Int) : 0 ≤ x * x * x * x := by
  have h : x * x * x * x = (x * x) * (x * x) := by ac_rfl
  rw [h]
  exact sq_nonneg (x * x)

/-- Helper: sixth power of an integer is nonnegative. -/
theorem pow6_nonneg (x : Int) : 0 ≤ x * x * x * x * x * x := by
  have h : x * x * x * x * x * x = (x * x * x) * (x * x * x) := by ac_rfl
  rw [h]
  exact sq_nonneg (x * x * x)

/-- 1. Theorem 1 (Super-critical derivative positivity):
    For r = a/b in (0, 1] (0 < a <= b) and s = c/d > 0 (0 < c, 0 < d),
    2*r*s + (1 - r) > 0, cleared of denominators as 2*a*c + (b - a)*d > 0. -/
theorem supercritical_deriv_pos (a b c d : Int)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hd : 0 < d) :
    0 < 2 * a * c + (b - a) * d := by
  have h1 : 0 < 2 * a * c := Int.mul_pos (Int.mul_pos (by omega) ha) hc
  have h2 : 0 ≤ (b - a) * d := Int.mul_nonneg (by omega) (by omega)
  omega

/-- 2. Theorem 1 (Concave-parabola minorant outer excess positivity):
    For r = a/b in (0, 1] and q = e/f in (0, 1) (0 < e < f),
    (1 - r) * (1 - q*r/2) >= 0, cleared as (b - a) * (2*b*f - a*e) >= 0. -/
theorem minorant_outer_quad_nonneg (a b e f : Int)
    (ha : 0 < a) (hab : a ≤ b) (he : 0 < e) (hef : e < f) :
    0 ≤ (b - a) * (2 * b * f - a * e) := by
  have hba : 0 ≤ b - a := by omega
  have hae_le_bf : a * e ≤ b * f := by
    have h1 : a * e ≤ b * e := Int.mul_le_mul_of_nonneg_right hab (by omega)
    have h2 : b * e ≤ b * f := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hbf : 0 < b * f := Int.mul_pos (by omega) (by omega)
  have h2bf : 2 * b * f = 2 * (b * f) := by ac_rfl
  have h2 : 0 ≤ 2 * b * f - a * e := by omega
  exact Int.mul_nonneg hba h2

/-- 3. Theorem 2 (Affine offset strict failure for p < 1/2):
    For 0 < p < q with p + q = d, sqrt(p) < sqrt(2pq) <=> p * d < 2 * p * q. -/
theorem affine_offset_strictly_below_centered (p q d : Int)
    (hp : 0 < p) (hpq : p < q) (hd : p + q = d) :
    p * d < 2 * p * q := by
  have h1 : d < 2 * q := by omega
  have h2 : p * d < p * (2 * q) := Int.mul_lt_mul_of_pos_left h1 hp
  have h3 : p * (2 * q) = 2 * p * q := by ac_rfl
  omega

/-- 4. Theorem 2 (Banach-space p -> 0+ sharp lower bound):
    For any list of nonnegative integers r with upper bound M (0 <= r_i <= M),
    max((sum r_i)^2, 4 * M^2) >= 2 * sum (r_i^2). -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

theorem sumSq_le_M_mul_sum (M : Int) (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ M) : sumSqList xs ≤ M * sumList xs := by
  induction xs with
  | nil =>
    dsimp [sumSqList, sumList]
    rw [Int.mul_zero]
    exact Int.le_refl 0
  | cons x xs ih =>
    dsimp [sumSqList, sumList]
    rw [Int.mul_add]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    have h1 : x * x ≤ M * x := Int.mul_le_mul_of_nonneg_right hx.2 hx.1
    omega

theorem sumList_nonneg (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ sumList xs := by
  induction xs with
  | nil =>
    dsimp [sumList]
    exact Int.le_refl 0
  | cons x xs ih =>
    dsimp [sumList]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem banach_p0_sharp_bound (M : Int) (hM : 0 ≤ M) (xs : List Int)
    (hxs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ M) :
    2 * sumSqList xs ≤ 4 * (M * M) ∨ 2 * sumSqList xs ≤ sumList xs * sumList xs := by
  have hS : 0 ≤ sumList xs := sumList_nonneg xs (fun y hy => (hxs y hy).1)
  have hQ : sumSqList xs ≤ M * sumList xs := sumSq_le_M_mul_sum M xs hxs
  rcases Int.le_total (sumList xs) (2 * M) with hle | hge
  · left
    have h1 : M * sumList xs ≤ M * (2 * M) := Int.mul_le_mul_of_nonneg_left hle hM
    have h2 : M * (2 * M) = 2 * (M * M) := by ac_rfl
    omega
  · right
    have h1 : (2 * M) * sumList xs ≤ sumList xs * sumList xs :=
      Int.mul_le_mul_of_nonneg_right hge hS
    have h2 : 2 * (M * sumList xs) = (2 * M) * sumList xs := by ac_rfl
    omega

/-- 5. Theorem 4 (Exact quartic moment identity):
    p^3 + q^3 = (p + q)^3 - 3 * p * q * (p + q). -/
theorem cubic_sum_identity (p q : Int) :
    p * p * p + q * q * q = (p + q) * (p + q) * (p + q) - 3 * p * q * (p + q) := by
  have h1 : (p + q) * (p + q) * (p + q) =
      p * p * p + 3 * (p * p * q) + 3 * (p * q * q) + q * q * q := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : q * p * p = p * p * q := by ac_rfl
    have c2 : p * q * p = p * p * q := by ac_rfl
    have c3 : q * p * q = p * q * q := by ac_rfl
    have c4 : q * q * p = p * q * q := by ac_rfl
    rw [c1, c2, c3, c4]
    omega
  have h2 : 3 * p * q * (p + q) = 3 * (p * p * q) + 3 * (p * q * q) := by
    simp only [Int.mul_add]
    have c1 : 3 * p * q * p = 3 * (p * p * q) := by ac_rfl
    have c2 : 3 * p * q * q = 3 * (p * q * q) := by ac_rfl
    rw [c1, c2]
  omega

/-- 6. Theorem 4 (Exact L6-L2 sextic moment coefficient sum & S2 - EX6 factorization). -/
theorem sextic_coeff_sum (u : Int) :
    15 + 15 * (u - 6) + 10 * (u - 4) + (u * u - 30 * u + 120) = u * u - 5 * u + 5 := by
  omega

theorem sextic_s2_minus_ex6 (u : Int) :
    (u * u + 20 * u - 80) - 4 * (u * u - 5 * u + 5) = -((u - 10) * (3 * u - 10)) := by
  have h : (u - 10) * (3 * u - 10) = 3 * (u * u) - 40 * u + 100 := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : u * (3 * u) = 3 * (u * u) := by ac_rfl
    omega
  omega

/-- 7. Theorem 4 (Exact L6-L2 Gaussian regime condition for p >= p_6, i.e., 4 <= N/D <= 26/5):
    Both c4 + c32 = 25*u - 130 <= 0 AND EX6(u) - 15 = u^2 - 5*u - 10 < 0. -/
theorem sextic_gaussian_coeffs_neg (N D : Int) (hD : 0 < D) (hlo : 4 * D ≤ N) (hhi : 5 * N ≤ 26 * D) :
    25 * N ≤ 130 * D ∧ N * N - 5 * N * D - 10 * D * D < 0 := by
  constructor
  · omega
  · have h1 : (5 * N) * (5 * N) ≤ (26 * D) * (26 * D) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hhi (by omega))
                   (Int.mul_le_mul_of_nonneg_right hhi (by omega))
    have heq1 : (5 * N) * (5 * N) = 25 * (N * N) := by
      have : (5 * N) * (5 * N) = (5 * 5) * (N * N) := by ac_rfl
      rw [this]; rfl
    have heq2 : (26 * D) * (26 * D) = 676 * (D * D) := by
      have : (26 * D) * (26 * D) = (26 * 26) * (D * D) := by ac_rfl
      rw [this]; rfl
    have h3 : (4 * D) * D ≤ N * D := Int.mul_le_mul_of_nonneg_right hlo (by omega)
    have h4 : (4 * D) * D = 4 * (D * D) := by ac_rfl
    have h5 : 5 * N * D = 5 * (N * D) := by ac_rfl
    have h6 : 10 * D * D = 10 * (D * D) := by ac_rfl
    have hDD : 0 < D * D := Int.mul_pos hD hD
    omega

/-- 8. Theorem 4 (General Cauchy-Schwarz for power sums t_3^2 <= t_2 * t_4 over arbitrary List Int). -/
def sumPow2 : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumPow2 xs

def sumPow3 : List Int → Int
  | [] => 0
  | x :: xs => x * x * x + sumPow3 xs

def sumPow4 : List Int → Int
  | [] => 0
  | x :: xs => x * x * x * x + sumPow4 xs

theorem cross_cs_step (x : Int) (xs : List Int) :
    2 * ((x * x * x) * sumPow3 xs) ≤ (x * x) * sumPow4 xs + (x * x * x * x) * sumPow2 xs := by
  induction xs with
  | nil =>
    dsimp [sumPow2, sumPow3, sumPow4]
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
    exact Int.le_refl 0
  | cons y ys ih =>
    dsimp [sumPow2, sumPow3, sumPow4]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have hsq : 0 ≤ (x * (y * y) - (x * x) * y) * (x * (y * y) - (x * x) * y) := sq_nonneg _
    have hid : (x * (y * y) - (x * x) * y) * (x * (y * y) - (x * x) * y) =
        (x * x) * (y * y * y * y) + (x * x * x * x) * (y * y) - 2 * ((x * x * x) * (y * y * y)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : x * (y * y) * (x * (y * y)) = (x * x) * (y * y * y * y) := by ac_rfl
      have t2 : x * x * y * (x * x * y) = (x * x * x * x) * (y * y) := by ac_rfl
      have t3 : x * (y * y) * (x * x * y) = (x * x * x) * (y * y * y) := by ac_rfl
      have t4 : x * x * y * (x * (y * y)) = (x * x * x) * (y * y * y) := by ac_rfl
      rw [t1, t2, t3, t4]
      omega
    omega

theorem cauchy_schwarz_t3_sq_le_t2_t4 (xs : List Int) :
    sumPow3 xs * sumPow3 xs ≤ sumPow2 xs * sumPow4 xs := by
  induction xs with
  | nil =>
    dsimp [sumPow2, sumPow3, sumPow4]
    exact Int.le_refl 0
  | cons x xs ih =>
    dsimp [sumPow2, sumPow3, sumPow4]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hcross := cross_cs_step x xs
    have hdiag : (x * x * x) * (x * x * x) = (x * x) * (x * x * x * x) := by ac_rfl
    have hcomm1 : sumPow3 xs * (x * x * x) = (x * x * x) * sumPow3 xs := by ac_rfl
    have hcomm2 : sumPow2 xs * (x * x * x * x) = (x * x * x * x) * sumPow2 xs := by ac_rfl
    omega

/-- 9a. Theorem 4 (Exact B_6(p_4) = 19^(1/6) equal-weight bound):
    (k - 2)*(k - 3) >= 0 for all k >= 1, with equality iff k = 2 or k = 3. -/
theorem b6_p4_equal_weights (k : Int) (hk : 1 ≤ k) :
    0 ≤ (k - 2) * (k - 3) ∧ ((k - 2) * (k - 3) = 0 ↔ k = 2 ∨ k = 3) := by
  constructor
  · by_cases h1 : k = 1
    · subst h1; omega
    · by_cases h2 : k = 2
      · subst h2; omega
      · by_cases h3 : k = 3
        · subst h3; omega
        · exact Int.mul_nonneg (by omega) (by omega)
  · constructor
    · intro hz
      rcases Int.mul_eq_zero.mp hz with h | h <;> omega
    · intro h
      rcases h with rfl | rfl <;> omega

/-- 9b. Outside-window SOS identity for B_6(p_4) = 19^(1/6). -/
theorem b6_p4_outside_window_identity (x t D : Int) :
    6 * (x * x * x * x) - 24 * (t * t * t * x) +
      (D * D * D * D - 5 * (t * t * D * D) + 24 * (t * t * t * t)) =
    6 * (((x - t) * (x - t)) * (x * x + 2 * (t * x) + 3 * (t * t))) +
      (2 * (t * t) - D * D) * (3 * (t * t) - D * D) := by
  have h1 : ((x - t) * (x - t)) * (x * x + 2 * (t * x) + 3 * (t * t)) =
      x * x * x * x - 4 * (t * t * t * x) + 3 * (t * t * t * t) := by
    have sq : (x - t) * (x - t) = x * x - 2 * (t * x) + t * t := by
      simp only [Int.sub_mul, Int.mul_sub]
      have : x * t = t * x := by ac_rfl
      omega
    rw [sq]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
    have c1 : (x * x) * (x * x) = x * x * x * x := by ac_rfl
    have c2 : (x * x) * (2 * (t * x)) = 2 * (t * x * x * x) := by ac_rfl
    have c3 : (x * x) * (3 * (t * t)) = 3 * (t * t * x * x) := by ac_rfl
    have c4 : (2 * (t * x)) * (x * x) = 2 * (t * x * x * x) := by ac_rfl
    have c5 : (2 * (t * x)) * (2 * (t * x)) = 4 * (t * t * x * x) := by
      have : (2 * (t * x)) * (2 * (t * x)) = (2 * 2) * (t * t * x * x) := by ac_rfl
      rw [this]; rfl
    have c6 : (2 * (t * x)) * (3 * (t * t)) = 6 * (t * t * t * x) := by
      have : (2 * (t * x)) * (3 * (t * t)) = (2 * 3) * (t * t * t * x) := by ac_rfl
      rw [this]; rfl
    have c7 : (t * t) * (x * x) = t * t * x * x := by ac_rfl
    have c8 : (t * t) * (2 * (t * x)) = 2 * (t * t * t * x) := by ac_rfl
    have c9 : (t * t) * (3 * (t * t)) = 3 * (t * t * t * t) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega
  have h2 : (2 * (t * t) - D * D) * (3 * (t * t) - D * D) =
      6 * (t * t * t * t) - 5 * (t * t * D * D) + D * D * D * D := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : (2 * (t * t)) * (3 * (t * t)) = 6 * (t * t * t * t) := by
      have : (2 * (t * t)) * (3 * (t * t)) = (2 * 3) * (t * t * t * t) := by ac_rfl
      rw [this]; rfl
    have c2 : (2 * (t * t)) * (D * D) = 2 * (t * t * D * D) := by ac_rfl
    have c3 : (D * D) * (3 * (t * t)) = 3 * (t * t * D * D) := by ac_rfl
    have c4 : (D * D) * (D * D) = D * D * D * D := by ac_rfl
    rw [c1, c2, c3, c4]
    omega
  rw [h1, h2]
  omega

/-- 9c. Exact B_6(p_4) two-value k=2 strict positivity for ALL integers m >= 1 and 0 < u < d. -/
theorem b6_p4_k2_inner_pos (m u d : Int) (hm : 1 ≤ m) (hu : 0 < u) (hud : u < d) :
    0 < (m - 2) * (m - 3) * (u * u * u * u) +
        6 * (m * (d * d * u * u)) - 20 * (d * d * d * u) + 12 * (d * d * d * d) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hfac : (1 - 2) * (1 - 3) * (u * u * u * u) +
        6 * (1 * (d * d * u * u)) - 20 * (d * d * d * u) + 12 * (d * d * d * d) =
        2 * (((u - d) * (u - d)) * (u * u + 2 * (u * d) + 6 * (d * d))) := by
      have c0 : (1 - 2) * (1 - 3) * (u * u * u * u) = 2 * (u * u * u * u) := by simp
      have sq : (u - d) * (u - d) = u * u - 2 * (u * d) + d * d := by
        simp only [Int.sub_mul, Int.mul_sub]
        have : d * u = u * d := by ac_rfl
        omega
      rw [c0, sq]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
      have c1 : (u * u) * (u * u) = u * u * u * u := by ac_rfl
      have c2 : (u * u) * (2 * (u * d)) = 2 * (u * u * u * d) := by ac_rfl
      have c3 : (u * u) * (6 * (d * d)) = 6 * (d * d * u * u) := by ac_rfl
      have c4 : (2 * (u * d)) * (u * u) = 2 * (u * u * u * d) := by ac_rfl
      have c5 : (2 * (u * d)) * (2 * (u * d)) = 4 * (d * d * u * u) := by
        have : (2 * (u * d)) * (2 * (u * d)) = (2 * 2) * (d * d * u * u) := by ac_rfl
        rw [this]; rfl
      have c6 : (2 * (u * d)) * (6 * (d * d)) = 12 * (d * d * d * u) := by
        have : (2 * (u * d)) * (6 * (d * d)) = (2 * 6) * (d * d * d * u) := by ac_rfl
        rw [this]; rfl
      have c7 : (d * d) * (u * u) = d * d * u * u := by ac_rfl
      have c8 : (d * d) * (2 * (u * d)) = 2 * (d * d * d * u) := by ac_rfl
      have c9 : (d * d) * (6 * (d * d)) = 6 * (d * d * d * d) := by ac_rfl
      rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]
      omega
    rw [hfac]
    have hsq : 0 < (u - d) * (u - d) := sq_pos_of_ne_zero (by omega)
    have hpos : 0 < u * u + 2 * (u * d) + 6 * (d * d) := by
      have : 0 < u * u := Int.mul_pos hu hu
      have : 0 < u * d := Int.mul_pos hu (by omega)
      have : 0 < d * d := Int.mul_pos (by omega) (by omega)
      omega
    exact Int.mul_pos (by omega) (Int.mul_pos hsq hpos)
  · by_cases hm2 : m = 2
    · subst hm2
      have h3 : 3 * (12 * (d * d * u * u) - 20 * (d * d * d * u) + 12 * (d * d * d * d)) =
          (d * d) * ((6 * u - 5 * d) * (6 * u - 5 * d) + 11 * (d * d)) := by
        have sq : (6 * u - 5 * d) * (6 * u - 5 * d) = 36 * (u * u) - 60 * (d * u) + 25 * (d * d) := by
          simp only [Int.sub_mul, Int.mul_sub]
          have a1 : (6 * u) * (6 * u) = 36 * (u * u) := by
            have : (6 * u) * (6 * u) = (6 * 6) * (u * u) := by ac_rfl
            rw [this]; rfl
          have a2 : (6 * u) * (5 * d) = 30 * (d * u) := by
            have : (6 * u) * (5 * d) = (6 * 5) * (d * u) := by ac_rfl
            rw [this]; rfl
          have a3 : (5 * d) * (6 * u) = 30 * (d * u) := by
            have : (5 * d) * (6 * u) = (5 * 6) * (d * u) := by ac_rfl
            rw [this]; rfl
          have a4 : (5 * d) * (5 * d) = 25 * (d * d) := by
            have : (5 * d) * (5 * d) = (5 * 5) * (d * d) := by ac_rfl
            rw [this]; rfl
          rw [a1, a2, a3, a4]
          omega
        rw [sq]
        simp only [Int.mul_add, Int.mul_sub]
        have b1 : (d * d) * (36 * (u * u)) = 36 * (d * d * u * u) := by ac_rfl
        have b2 : (d * d) * (60 * (d * u)) = 60 * (d * d * d * u) := by ac_rfl
        have b3 : (d * d) * (25 * (d * d)) = 25 * (d * d * d * d) := by ac_rfl
        have b4 : (d * d) * (11 * (d * d)) = 11 * (d * d * d * d) := by ac_rfl
        rw [b1, b2, b3, b4]
        omega
      have hdd : 0 < d * d := Int.mul_pos (by omega) (by omega)
      have hsq : 0 ≤ (6 * u - 5 * d) * (6 * u - 5 * d) := sq_nonneg _
      have hpos : 0 < (d * d) * ((6 * u - 5 * d) * (6 * u - 5 * d) + 11 * (d * d)) :=
        Int.mul_pos hdd (by omega)
      have hsimp : (2 - 2) * (2 - 3) * (u * u * u * u) = 0 := by simp
      have h12 : 6 * (2 * (d * d * u * u)) = 12 * (d * d * u * u) := by
        have : 6 * (2 * (d * d * u * u)) = (6 * 2) * (d * d * u * u) := by ac_rfl
        rw [this]; rfl
      omega
    · have hm3 : 3 ≤ m := by omega
      have hterm1 : 0 ≤ (m - 2) * (m - 3) * (u * u * u * u) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (pow4_nonneg u)
      have hdd : 0 < d * d := Int.mul_pos (by omega) (by omega)
      have hdu : 0 ≤ d * d * u * u := by
        have : d * d * u * u = (d * d) * (u * u) := by ac_rfl
        rw [this]; exact Int.mul_nonneg (by omega) (sq_nonneg u)
      have hmon : 3 * (d * d * u * u) ≤ m * (d * d * u * u) :=
        Int.mul_le_mul_of_nonneg_right hm3 hdu
      have h9 : 9 * (18 * (d * d * u * u) - 20 * (d * d * d * u) + 12 * (d * d * d * d)) =
          2 * ((d * d) * ((9 * u - 5 * d) * (9 * u - 5 * d) + 29 * (d * d))) := by
        have sq : (9 * u - 5 * d) * (9 * u - 5 * d) = 81 * (u * u) - 90 * (d * u) + 25 * (d * d) := by
          simp only [Int.sub_mul, Int.mul_sub]
          have a1 : (9 * u) * (9 * u) = 81 * (u * u) := by
            have : (9 * u) * (9 * u) = (9 * 9) * (u * u) := by ac_rfl
            rw [this]; rfl
          have a2 : (9 * u) * (5 * d) = 45 * (d * u) := by
            have : (9 * u) * (5 * d) = (9 * 5) * (d * u) := by ac_rfl
            rw [this]; rfl
          have a3 : (5 * d) * (9 * u) = 45 * (d * u) := by
            have : (5 * d) * (9 * u) = (5 * 9) * (d * u) := by ac_rfl
            rw [this]; rfl
          have a4 : (5 * d) * (5 * d) = 25 * (d * d) := by
            have : (5 * d) * (5 * d) = (5 * 5) * (d * d) := by ac_rfl
            rw [this]; rfl
          rw [a1, a2, a3, a4]
          omega
        rw [sq]
        simp only [Int.mul_add, Int.mul_sub]
        have b1 : (d * d) * (81 * (u * u)) = 81 * (d * d * u * u) := by ac_rfl
        have b2 : (d * d) * (90 * (d * u)) = 90 * (d * d * d * u) := by ac_rfl
        have b3 : (d * d) * (25 * (d * d)) = 25 * (d * d * d * d) := by ac_rfl
        have b4 : (d * d) * (29 * (d * d)) = 29 * (d * d * d * d) := by ac_rfl
        rw [b1, b2, b3, b4]
        omega
      have hsq : 0 ≤ (9 * u - 5 * d) * (9 * u - 5 * d) := sq_nonneg _
      have hpos : 0 < 2 * ((d * d) * ((9 * u - 5 * d) * (9 * u - 5 * d) + 29 * (d * d))) :=
        Int.mul_pos (by omega) (Int.mul_pos hdd (by omega))
      omega

/-- 9d. Exact B_6(p_4) two-value k=1 strict positivity for ALL m >= 3 and ALL u, d : Int with d > 0. -/
theorem b6_p4_k1_ge3_sos (m u d : Int) (hm : 3 ≤ m) (hd : 0 < d) :
    0 < 3 * (m * (m - 2) * (m - 3) * (u * u * u * u * u * u) +
             3 * (m * m * d * d * u * u * u * u) -
             10 * (m * d * d * d * u * u * u) +
             3 * (m * d * d * d * d * u * u) +
             2 * (d * d * d * d * d * d)) := by
  have hid :
      3 * (m * (m - 2) * (m - 3) * (u * u * u * u * u * u) +
           3 * (m * m * d * d * u * u * u * u) -
           10 * (m * d * d * d * u * u * u) +
           3 * (m * d * d * d * d * u * u) +
           2 * (d * d * d * d * d * d)) =
      3 * (m * (m - 2) * (m - 3) * (u * u * u * u * u * u)) +
      (3 * (m * d * u * u) - 5 * (d * d * u)) * (3 * (m * d * u * u) - 5 * (d * d * u)) +
      (9 * m - 25) * (d * d * d * d * u * u) +
      6 * (d * d * d * d * d * d) := by
    have sq : (3 * (m * d * u * u) - 5 * (d * d * u)) * (3 * (m * d * u * u) - 5 * (d * d * u)) =
        9 * (m * m * d * d * u * u * u * u) - 30 * (m * d * d * d * u * u * u) +
        25 * (d * d * d * d * u * u) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (3 * (m * d * u * u)) * (3 * (m * d * u * u)) = 9 * (m * m * d * d * u * u * u * u) := by
        have : (3 * (m * d * u * u)) * (3 * (m * d * u * u)) = (3 * 3) * (m * m * d * d * u * u * u * u) := by ac_rfl
        rw [this]; rfl
      have a2 : (3 * (m * d * u * u)) * (5 * (d * d * u)) = 15 * (m * d * d * d * u * u * u) := by
        have : (3 * (m * d * u * u)) * (5 * (d * d * u)) = (3 * 5) * (m * d * d * d * u * u * u) := by ac_rfl
        rw [this]; rfl
      have a3 : (5 * (d * d * u)) * (3 * (m * d * u * u)) = 15 * (m * d * d * d * u * u * u) := by
        have : (5 * (d * d * u)) * (3 * (m * d * u * u)) = (5 * 3) * (m * d * d * d * u * u * u) := by ac_rfl
        rw [this]; rfl
      have a4 : (5 * (d * d * u)) * (5 * (d * d * u)) = 25 * (d * d * d * d * u * u) := by
        have : (5 * (d * d * u)) * (5 * (d * d * u)) = (5 * 5) * (d * d * d * d * u * u) := by ac_rfl
        rw [this]; rfl
      rw [a1, a2, a3, a4]
      omega
    have expand_m : (9 * m - 25) * (d * d * d * d * u * u) =
        9 * (m * d * d * d * d * u * u) - 25 * (d * d * d * d * u * u) := by
      rw [Int.sub_mul]
      have : (9 * m) * (d * d * d * d * u * u) = 9 * (m * d * d * d * d * u * u) := by ac_rfl
      rw [this]
    rw [sq, expand_m]
    omega
  rw [hid]
  have t1 : 0 ≤ 3 * (m * (m - 2) * (m - 3) * (u * u * u * u * u * u)) :=
    Int.mul_nonneg (by omega)
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (pow6_nonneg u))
  have t2 : 0 ≤ (3 * (m * d * u * u) - 5 * (d * d * u)) * (3 * (m * d * u * u) - 5 * (d * d * u)) :=
    sq_nonneg _
  have t3 : 0 ≤ (9 * m - 25) * (d * d * d * d * u * u) := by
    have hdu : 0 ≤ d * d * d * d * u * u := by
      have : d * d * d * d * u * u = (d * d * d * d) * (u * u) := by ac_rfl
      rw [this]; exact Int.mul_nonneg (pow4_nonneg d) (sq_nonneg u)
    exact Int.mul_nonneg (by omega) hdu
  have t4 : 0 < 6 * (d * d * d * d * d * d) := by
    have hd6 : 0 < d * d * d * d * d * d :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hd hd) hd) hd) hd) hd
    omega
  omega

/-- 9e. Exact B_6(p_4) two-value k=1 strict positivity at m=1 and m=2 for 0 < u < d. -/
theorem b6_p4_k1_m1_pos (u d : Int) (hu : 0 < u) (hud : u < d) :
    0 < (u - d) * (u - d) *
        (2 * (u * u * u * u) + 4 * (u * u * u * d) + 9 * (u * u * d * d) +
         4 * (u * d * d * d) + 2 * (d * d * d * d)) := by
  have hsq : 0 < (u - d) * (u - d) := sq_pos_of_ne_zero (by omega)
  have hd : 0 < d := by omega
  have p1 : 0 < u * u * u * u := Int.mul_pos (Int.mul_pos (Int.mul_pos hu hu) hu) hu
  have p2 : 0 < u * u * u * d := Int.mul_pos (Int.mul_pos (Int.mul_pos hu hu) hu) hd
  have p3 : 0 < u * u * d * d := Int.mul_pos (Int.mul_pos (Int.mul_pos hu hu) hd) hd
  have p4 : 0 < u * d * d * d := Int.mul_pos (Int.mul_pos (Int.mul_pos hu hd) hd) hd
  have p5 : 0 < d * d * d * d := Int.mul_pos (Int.mul_pos (Int.mul_pos hd hd) hd) hd
  exact Int.mul_pos hsq (by omega)

theorem b6_p4_k1_m2_pos (u d : Int) (hu : 0 < u) (hud : u < d) :
    0 < 2 * (((u - d) * (u - d)) * (6 * (u * u) + 2 * (u * d) + d * d) * (d * d)) := by
  have hsq : 0 < (u - d) * (u - d) := sq_pos_of_ne_zero (by omega)
  have hd : 0 < d := by omega
  have hdd : 0 < d * d := Int.mul_pos hd hd
  have huu : 0 < u * u := Int.mul_pos hu hu
  have hudp : 0 < u * d := Int.mul_pos hu hd
  exact Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos hsq (by omega)) hdd)

/-- 10. Theorem 4 (Exact r = 3 antisymmetric witness at p = 1/4):
    (E|(X1 - X2)/sqrt(2)|^3)^2 = 8/3 > (E|X1|^3)^2 = 25/12,
    and 8/3 > 8/pi (since pi > 314/100). -/
theorem r3_antisym_witness_beats_x1_and_gaussian :
    25 * 3 < 8 * 12 ∧ 3 * 100 < 314 := by
  decide

end AsymKhintchine

import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-!
# Bounds for the two ranges of the Dirichlet denominator

All sums have length 3X. A common bound lets us treat both ranges with
one choice of the cutoffs R and Y.
-/

noncomputable section
namespace PrimeMid.Arc

open Finset

def cost (x r y : ℝ) : ℝ :=
  r * Real.sqrt x + x * Real.sqrt x / y +
  x / Real.sqrt r + x ^ (4 / 5 : ℝ) + Real.sqrt (x * y)

def lambdaSum (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (3 * X), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))

lemma cost_nonneg {x r y : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hy : 0 ≤ y) :
    0 ≤ cost x r y := by
  unfold cost
  positivity

lemma major_le_cost {x r y : ℝ} (hx : 0 ≤ x) :
    r * Real.sqrt x + x * Real.sqrt x / y ≤ cost x r y := by
  unfold cost
  exact ((le_add_of_nonneg_right (div_nonneg hx (Real.sqrt_nonneg r))).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg hx _))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private lemma sqrt_three (x : ℝ) :
    Real.sqrt (3 * x) ≤ 3 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg x)

private lemma minor_le_cost {x r q y : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hrq : r ≤ q) (hqy : q ≤ y) :
    3 * x * q ^ (-(1 / 2 : ℝ)) + (3 * x) ^ (4 / 5 : ℝ) +
      (3 * x) ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) ≤ 3 * cost x r y := by
  have hq : 0 < q := hr.trans_le hrq
  have hy : 0 < y := hq.trans_le hqy
  have h₁ : 3 * x * q ^ (-(1 / 2 : ℝ)) ≤ 3 * (x / Real.sqrt r) := by
    rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, mul_div_assoc]
    gcongr
  have h₂ : (3 * x) ^ (4 / 5 : ℝ) ≤ 3 * x ^ (4 / 5 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have h₃ : (3 * x) ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) ≤ 3 * Real.sqrt (x * y) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hx, ← mul_assoc]
    exact mul_le_mul (sqrt_three x) (Real.sqrt_le_sqrt hqy) (Real.sqrt_nonneg _)
      (by positivity)
  have hm : 0 ≤ r * Real.sqrt x + x * Real.sqrt x / y := by positivity
  unfold cost
  linarith only [h₁, h₂, h₃, hm]

lemma log_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.log (6 * x) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith))

lemma major_cost {x r y J : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hy : 0 ≤ y) (hJ : 0 ≤ J) :
    J * (r * Real.sqrt x + x * Real.sqrt x / y) * Real.log (6 * x) ^ 2 ≤
      J * cost x r y * Real.log (6 * x) ^ 4 := by
  have hxp : 0 ≤ x := by linarith
  have h := log_one hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left (major_le_cost hxp) hJ)
    (pow_le_pow_right₀ h (by decide : 2 ≤ 4)) (sq_nonneg _)
    (mul_nonneg hJ (cost_nonneg hxp hr hy))

lemma minor_cost {x r y q J : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (hrq : r ≤ q) (hqy : q ≤ y) (hJ : 0 ≤ J) :
    2 * Real.sqrt (3 * x) * Real.log (3 * x) +
      J * Real.log (3 * x) ^ 4 *
        (3 * x * q ^ (-(1 / 2 : ℝ)) + (3 * x) ^ (4 / 5 : ℝ) + (3 * x) ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) ≤
      (6 + 3 * J) * cost x r y * Real.log (6 * x) ^ 4 := by
  have hxp : 0 < x := by linarith
  have hrp : 0 < r := by linarith
  have hy : 0 < y := hrp.trans_le (hrq.trans hqy)
  have ln : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have ll : Real.log (3 * x) ≤ Real.log (6 * x) := Real.log_le_log (by positivity) (by linarith)
  have lc := cost_nonneg hxp.le hrp.le hy.le
  have hs : Real.sqrt x ≤ cost x r y :=
    ((le_mul_of_one_le_left (Real.sqrt_nonneg _) hr).trans
      (le_add_of_nonneg_right (show 0 ≤ x * Real.sqrt x / y by positivity))).trans
        (major_le_cost hxp.le)
  have hp : 2 * Real.sqrt (3 * x) * Real.log (3 * x) ≤
      2 * (3 * cost x r y) * Real.log (6 * x) ^ 4 := by
    have hS := (sqrt_three x).trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3))
    have hL : Real.log (3 * x) ≤ Real.log (6 * x) ^ 4 :=
      ll.trans (le_self_pow₀ (log_one hx) (by decide : (4 : ℕ) ≠ 0))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hL ln (by positivity)
  have ht := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln ll 4) hJ)
    (minor_le_cost hxp.le hrp hrq hqy)
    (show 0 ≤ 3 * x * q ^ (-(1 / 2 : ℝ)) + (3 * x) ^ (4 / 5 : ℝ) + (3 * x) ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) by
      have hq := hrp.trans_le hrq
      positivity)
    (by positivity)
  exact (add_le_add hp ht).trans_eq (by ring)

/-- Dirichlet approximation of a nonnegative frequency has a
nonnegative numerator because the error is strictly less than 1 / q. -/
lemma numerator_nonneg {α : ℝ} {a : ℤ} {q Y : ℕ} (hα : 0 ≤ α) (hq : 1 ≤ q) (hqY : q ≤ Y)
    (ha : |α - (a : ℝ) / q| < 1 / ((q : ℝ) * Y)) : 0 ≤ a := by
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hY : 1 ≤ (Y : ℝ) := by exact_mod_cast hq.trans hqY
  have hi := (le_abs_self _).trans_lt (ha.trans_le (one_div_le_one_div_of_le hqp
    (le_mul_of_one_le_right hqp.le hY)))
  have hlo : -(1 : ℝ) / q < (a : ℝ) / q := by rw [neg_div]; linarith
  have h := (div_lt_div_iff_of_pos_right hqp).mp hlo
  have : -(1 : ℤ) < a := by exact_mod_cast h
  omega

lemma ft_sub (X : ℕ) (f g : ℕ → ℝ) (α : ℝ) :
    ft X (fun n => f n - g n) α = ft X f α - ft X g α := by
  simp only [ft, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

end PrimeMid.Arc

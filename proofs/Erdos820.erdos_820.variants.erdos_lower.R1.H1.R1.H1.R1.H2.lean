import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1
import Mathlib

/-!
Chebyshev lower bound: y at most 2 theta(y) for large y.
Uses Mathlib's Chebyshev.theta_ge: n log 2 - log(n+1) - 2 sqrt n log n at most theta n.
With t = sqrt (sqrt n): log n = 4 log t at most 4 t, so the error terms are at most
16 t + 8 t^3, while n = t^4 and 2 log 2 - 1 is above 0.386; t at least 100 suffices.
-/

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2
  filter_upwards [Filter.eventually_ge_atTop (100000000 : ℕ)] with n hn
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  have hth := Chebyshev.theta_ge n
  have hnR : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set t := Real.sqrt (Real.sqrt n) with ht
  have hs : Real.sqrt n = t ^ 2 := by
    rw [ht, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hnt : (n : ℝ) = t ^ 4 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← hs, Real.sq_sqrt hn0]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht100 : 100 ≤ t := by
    by_contra h
    rw [not_le] at h
    have : t ^ 4 < 100 ^ 4 := by
      apply pow_lt_pow_left₀ h ht0 (by norm_num)
    linarith
  have htpos : 0 < t := by linarith
  have hlogn : Real.log n = 4 * Real.log t := by
    rw [hnt, Real.log_pow]; norm_num
  have hlogt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos htpos; linarith
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hl2 := Real.log_two_gt_d9
  rw [hs, hlogn] at hth
  rw [hlogn] at hlog1
  have e1 : 2 * t ^ 2 * (4 * Real.log t) ≤ 8 * t ^ 3 := by
    have : t ^ 2 * Real.log t ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left hlogt (by positivity)
    nlinarith
  have e2 : (n : ℝ) * Real.log 2 ≥ n * 0.6931471803 := by
    exact mul_le_mul_of_nonneg_left hl2.le hn0
  have e3 : t ^ 4 ≥ 100 * t ^ 3 := by
    have : t ^ 3 * 100 ≤ t ^ 3 * t := mul_le_mul_of_nonneg_left ht100 (by positivity)
    nlinarith
  have e4 : t ^ 3 ≥ t := by nlinarith
  nlinarith

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1

-- For large `m`, `c * L ^ (1 + η) ≥ 4 * L ≥ 2 * log m` with `L = log (log (4 ^ m)) ≥ log m / 2`
-- (the argument of the first merged proof): the terms are at most `m ^ (-2)`.
open Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1.H2 := by
  intro c η hc hη
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine .of_norm_bounded_eventually_nat (summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)) ?_
  filter_upwards [((tendsto_rpow_atTop hη).comp (l.atTop_div_const two_pos)).eventually_ge_atTop (4 / c),
    eventually_ge_atTop 1, l.eventually_gt_atTop 0] with m (h : 4 / c ≤ (log m / 2) ^ η) k (g : 0 < log m)
  have k : (1 : ℝ) ≤ m := by exact_mod_cast k
  have f : 1 ≤ log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [log_two_gt_d9]
  have a : log m ≤ log (m * log 4) := log_le_log (by linarith) (by nlinarith)
  have b := h.trans (rpow_le_rpow (by linarith) (by linarith : log m / 2 ≤ log (m * log 4)) hη.le)
  rw [div_le_iff₀ hc] at b
  rw [norm_of_nonneg (exp_pos _).le, log_pow, rpow_def_of_pos (by linarith : (0 : ℝ) < m), exp_le_exp,
    rpow_add (by linarith), rpow_one]
  nlinarith

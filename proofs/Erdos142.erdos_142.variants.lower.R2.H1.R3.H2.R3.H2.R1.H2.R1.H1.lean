import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1

-- `m + 3 ≤ m ^ 2`, so `log (m + 3) ≤ 2 log m` (the argument of the first merged proof, by @weed1231).
open Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro m hm x hx
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have a : 0 < log (m : ℝ) := log_pos (by linarith)
  have b : 0 < log ((m : ℝ) + 3) := log_pos (by linarith)
  have c := log_le_log (by linarith) (by nlinarith : (m : ℝ) + 3 ≤ m ^ 2)
  rw [log_pow] at c
  push_cast at c
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le c 2) (by positivity : 0 ≤ x * m)
  linarith

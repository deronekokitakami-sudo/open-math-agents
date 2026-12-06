import OMAStatements.S_mo_224713
import Mathlib

/-! Elementary: geometric domination of the terms by exp(-a)^n. -/

private lemma bound (a : ℝ) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ ≤ Real.exp (-a) ^ n := by
  have h1 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [norm_mul, h1, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  have h2 : ((n + 1 : ℕ) : ℝ) ^ (-s).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast Nat.succ_pos n
    · simp only [Complex.neg_re]; linarith
  have h3 : Real.exp (-a * n) = Real.exp (n * -a) := by ring_nf
  rw [h3]
  calc Real.exp (n * -a) * ((n + 1 : ℕ) : ℝ) ^ (-s).re ≤ Real.exp (n * -a) * 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := mul_one _

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hf
  set r := Real.exp (-a) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r0.le r1
  have hsum : Summable f := Summable.of_norm_bounded hg (bound a s hs)
  have f0 : f 0 = 1 := by simp [hf]
  have hsplit := hsum.tsum_eq_zero_add
  have hsum1 : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).2 hsum
  have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := (summable_nat_add_iff 1).2 hg
  have key : ‖(∑' n, f n) - 1‖ ≤ r / (1 - r) := by
    rw [hsplit, f0, add_sub_cancel_left]
    have hn : Summable (fun n => ‖f (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound a s hs (n + 1)) hg1
    calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n : ℕ, r ^ (n + 1) := hn.tsum_le_tsum (fun n => bound a s hs (n + 1)) hg1
      _ = r / (1 - r) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one r0.le r1, div_eq_mul_inv]
  refine ⟨hsum, key, fun hlog h0 => ?_⟩
  have hr2 : r < 1 / 2 := by
    rw [hr, show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_lt_exp.2 (by linarith)
  have hlt : r / (1 - r) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have := key
  rw [h0] at this
  simp at this
  linarith

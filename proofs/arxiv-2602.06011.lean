import OMAStatements.S_arxiv_2602_06011
import Mathlib

-- Group the product by clusters, exchange sum and product (Fintype.prod_sum),
-- and use sum over b of sign(b)^k = (-1)^k + 1.

namespace OMA.Helpers2602

open OMA.S_arxiv_2602_06011

theorem sum_sign_pow (k : ℕ) :
    (∑ b : Bool, sign b ^ k) = if Even k then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sign, if_true, Bool.false_eq_true, if_false, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

end OMA.Helpers2602

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  classical
  have step1 : ∀ spins : C → Bool, (∏ v ∈ A, OMA.S_arxiv_2602_06011.sign (spins (cluster v))) =
      ∏ c, OMA.S_arxiv_2602_06011.sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
    intro spins
    rw [← Finset.prod_fiberwise A cluster]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl (fun v hv => ?_)
    rw [(Finset.mem_filter.mp hv).2]
  simp_rw [step1]
  rw [← Fintype.prod_sum (fun c b => OMA.S_arxiv_2602_06011.sign b ^ (A.filter fun v => cluster v = c).card)]
  simp_rw [OMA.Helpers2602.sum_sign_pow]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun c _ => if_pos (h c)), Finset.prod_const, Finset.card_univ]
  · push Not at h
    obtain ⟨c, hc⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

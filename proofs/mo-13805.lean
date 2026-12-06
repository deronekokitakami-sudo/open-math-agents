import OMAStatements.S_mo_13805

-- Proof: apply the hypothesis to (m/d, n/d), reindex k = d*e, and use sum over d | k of mu(d) = [k = 1].

open ArithmeticFunction

namespace OMA.S_mo_13805_proof

theorem mu_sum (R : Type) [CommRing R] (k : ℕ) :
    (∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : R)) = if k = 1 then 1 else 0 := by
  have h : (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ)) = if k = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

theorem reindex (R : Type) [CommRing R] (G : ℕ → R) (g d : ℕ) (hg : 0 < g) (hd : d ∣ g) :
    ∑ e ∈ (g / d).divisors, G (d * e) = ∑ k ∈ g.divisors, if d ∣ k then G k else 0 := by
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd hg
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun e => d * e) (fun k => k / d)
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    exact ⟨⟨Nat.mul_dvd_of_dvd_div hd he.1, hg.ne'⟩, Dvd.intro e rfl⟩
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hk ⊢
    refine ⟨Nat.div_dvd_div hk.2 hk.1.1, ?_⟩
    exact (Nat.div_pos (Nat.le_of_dvd hg hd) dpos).ne'
  · intro e he
    exact Nat.mul_div_cancel_left e dpos
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro e he
    rfl

theorem arith (m n d e : ℕ) (hdm : d ∣ m) (hdn : d ∣ n) (dpos : 0 < d) :
    m / d * (n / d) / e ^ 2 = m * n / (d * e) ^ 2 := by
  obtain ⟨a, rfl⟩ := hdm
  obtain ⟨b, rfl⟩ := hdn
  rw [Nat.mul_div_cancel_left a dpos, Nat.mul_div_cancel_left b dpos]
  have h1 : d * a * (d * b) = (a * b) * d ^ 2 := by ring
  have h2 : (d * e) ^ 2 = e ^ 2 * d ^ 2 := by ring
  rw [h1, h2, Nat.mul_div_mul_right _ _ (by positivity)]

end OMA.S_mo_13805_proof

open OMA.S_mo_13805_proof in
theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have step1 : ∀ d ∈ (Nat.gcd m n).divisors,
      (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) =
        ∑ k ∈ (Nat.gcd m n).divisors, if d ∣ k then (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2) else 0 := by
    intro d hd
    have hd' : d ∣ Nat.gcd m n := (Nat.mem_divisors.mp hd).1
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd' hg
    have hdm : d ∣ m := hd'.trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hd'.trans (Nat.gcd_dvd_right m n)
    rw [hT (m / d) (n / d) (Nat.div_pos (Nat.le_of_dvd hm hdm) dpos)
      (Nat.div_pos (Nat.le_of_dvd hn hdn) dpos), Nat.gcd_div hdm hdn, Finset.mul_sum]
    rw [← reindex R (fun k => (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2)) _ d hg hd']
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [arith m n d e hdm hdn dpos]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ k ∈ (Nat.gcd m n).divisors,
      (∑ d ∈ (Nat.gcd m n).divisors, if d ∣ k then (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2) else 0) =
        if k = 1 then T (m * n / k ^ 2) else 0 := by
    intro k hk
    have hk' : k ∣ Nat.gcd m n := (Nat.mem_divisors.mp hk).1
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hg.ne' hk', ← Finset.sum_mul,
      mu_sum R k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step2, Finset.sum_ite_eq']
  simp [hg.ne']

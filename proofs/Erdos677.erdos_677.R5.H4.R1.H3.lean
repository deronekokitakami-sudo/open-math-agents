import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1
import Mathlib

/-!
Step Erdos677.erdos_677.R5.H4.R1.H3 (slice 16416 <= k, n + k <= m <= n + 4k, k^12 < m + k).

Same argument as for step Erdos677.erdos_677.R5.H4.R1.H2, with 5k in place of 4k.
If M(m,k) = M(n,k), every prime power p^i dividing some n + j (1 <= j <= k) divides some m + j',
hence the positive difference (m + j') - (n + j) < 5k. By Kummer's carry formula
(Mathlib `Nat.factorization_choose'`) every carry of n + k over k at level i gives a multiple of
p^i in (n, n + k], so p^(v_p C) <= 5k for C = choose (n + k) k, and only primes below 5k occur:
C <= (5k)^(5k). Then (n + 1)^k <= k! * C <= (3125 k^6)^k, while n + 1 > k^12 - 5k > 3125 k^6.
Only 16416 <= k, m >= n + k, m <= n + 4k and k^12 < m + k are used.
-/

namespace OMA.Erdos677R5H4R1H3Aux

/-- A prime power dividing the lcm of a nonempty finset of nonzero naturals divides a member. -/
theorem pp_dvd_mem {s : Finset ℕ} (hs : s.Nonempty) (h0 : ∀ a ∈ s, a ≠ 0) {p i : ℕ}
    (hp : p.Prime) (h : p ^ i ∣ s.lcm id) : ∃ a ∈ s, p ^ i ∣ a := by
  have hl : s.lcm id ≠ 0 := by
    intro hz
    rw [Finset.lcm_eq_zero_iff] at hz
    obtain ⟨a, ha, ha0⟩ := hz
    exact h0 a ha ha0
  have hi : i ≤ (s.lcm id).factorization p := (hp.pow_dvd_iff_le_factorization hl).1 h
  rw [Finset.factorization_lcm (f := id) (fun a ha => h0 a ha)] at hi
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup s hs (fun a => (id a).factorization p)
  refine ⟨a, ha, (hp.pow_dvd_iff_le_factorization (h0 a ha)).2 ?_⟩
  rw [heq] at hi
  simpa using hi

end OMA.Erdos677R5H4R1H3Aux

open OMA.Erdos677R5H4R1H3Aux in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R1.H3 := by
  intro m n k hk hmn _ _ _ _ hm3 hbig heq
  -- every prime power dividing an element of (n, n + k] is below 5k
  have hA : ∀ j, 1 ≤ j → j ≤ k → ∀ p i, p.Prime → p ^ i ∣ n + j → p ^ i < 5 * k := by
    intro j hj1 hjk p i hp hd
    have h1 : p ^ i ∣ (Finset.Ioc m (m + k)).lcm id := by
      have h2 : p ^ i ∣ Finset.lcmInterval n k :=
        hd.trans (Finset.dvd_lcm (s := Finset.Ioc n (n + k)) (f := id)
          (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
      rw [← heq] at h2
      exact h2
    obtain ⟨a, ha, hda⟩ := pp_dvd_mem (s := Finset.Ioc m (m + k))
      ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      (by intro a ha; rw [Finset.mem_Ioc] at ha; omega) hp h1
    rw [Finset.mem_Ioc] at ha
    have hsub : p ^ i ∣ a - (n + j) := Nat.dvd_sub hda hd
    have hpos : 0 < a - (n + j) := by omega
    have := Nat.le_of_dvd hpos hsub
    omega
  -- Kummer: the p-part of choose (n + k) k is at most 5k, and only primes below 5k occur
  have hB : ∀ p, p.Prime → p ^ ((n + k).choose k).factorization p ≤ 5 * k ∧
      (((n + k).choose k).factorization p ≠ 0 → p < 5 * k) := by
    intro p hp
    rw [Nat.factorization_choose' (b := Nat.log p (n + k) + 1) hp (Nat.lt_add_one _)]
    have hS : ∀ i ∈ (Finset.Ico 1 (Nat.log p (n + k) + 1)).filter
        (fun i => p ^ i ≤ k % p ^ i + n % p ^ i), 1 ≤ i ∧ p ^ i < 5 * k := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      refine ⟨hi.1.1, ?_⟩
      have hpi : 0 < p ^ i := pow_pos hp.pos i
      have hmod := Nat.mod_lt n hpi
      have hkmod := Nat.mod_le k (p ^ i)
      have hcarry := hi.2
      apply hA (p ^ i - n % p ^ i) (by omega) (by omega) p i hp
      refine ⟨n / p ^ i + 1, ?_⟩
      have hdm := Nat.div_add_mod n (p ^ i)
      have hle : n % p ^ i ≤ p ^ i := hmod.le
      zify [hle] at hdm ⊢
      linear_combination (-1 : ℤ) * hdm
    constructor
    · have hsub : (Finset.Ico 1 (Nat.log p (n + k) + 1)).filter
          (fun i => p ^ i ≤ k % p ^ i + n % p ^ i) ⊆ Finset.Ico 1 (Nat.log p (5 * k) + 1) := by
        intro i hi
        obtain ⟨h1, h2⟩ := hS i hi
        rw [Finset.mem_Ico]
        exact ⟨h1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h2.le)⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      calc p ^ _ ≤ p ^ Nat.log p (5 * k) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ 5 * k := Nat.pow_log_le_self p (by omega)
    · intro hne
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨h1, h2⟩ := hS i hi
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos h1
        _ < 5 * k := h2
  -- hence choose (n + k) k ≤ (5k)^(5k)
  have hC0 : (n + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hCle : (n + k).choose k ≤ (5 * k) ^ (5 * k) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC0]
    rw [Finsupp.prod]
    calc ∏ p ∈ ((n + k).choose k).factorization.support,
          p ^ ((n + k).choose k).factorization p
        ≤ (5 * k) ^ (((n + k).choose k).factorization.support).card := by
          apply Finset.prod_le_pow_card
          intro p hp
          have hpp : p.Prime := by
            rw [Nat.support_factorization] at hp
            exact Nat.prime_of_mem_primeFactors hp
          exact (hB p hpp).1
      _ ≤ (5 * k) ^ (5 * k) := by
          apply Nat.pow_le_pow_right (by omega)
          calc (((n + k).choose k).factorization.support).card
              ≤ (Finset.range (5 * k)).card := by
                apply Finset.card_le_card
                intro p hp
                have hne : ((n + k).choose k).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
                have hpp : p.Prime := by
                  rw [Nat.support_factorization] at hp
                  exact Nat.prime_of_mem_primeFactors hp
                exact Finset.mem_range.mpr ((hB p hpp).2 hne)
            _ = 5 * k := Finset.card_range _
  -- size comparison
  have hD : (n + 1) ^ k ≤ k.factorial * (n + k).choose k := by
    have h1 := Nat.pow_sub_le_descFactorial (n + k) k
    rw [show n + k + 1 - k = n + 1 by omega, Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1
  have hE : k.factorial * (n + k).choose k ≤ (3125 * k ^ 6) ^ k := by
    calc k.factorial * (n + k).choose k ≤ k ^ k * (5 * k) ^ (5 * k) :=
          Nat.mul_le_mul (Nat.factorial_le_pow k) hCle
      _ = (3125 * k ^ 6) ^ k := by
          rw [pow_mul, ← mul_pow]
          ring
  have h5 : 3126 ≤ k ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 6)
  have h4 : 5 * k ≤ k ^ 6 := by
    have h40 : k ^ 6 = k * k ^ 5 := by ring
    have h44 : 5 ≤ k ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 5)
    rw [h40]
    nlinarith
  have h10 : k ^ 12 = k ^ 6 * k ^ 6 := by ring
  have h257 : 3126 * k ^ 6 ≤ k ^ 6 * k ^ 6 := Nat.mul_le_mul_right _ h5
  have hlt : 3125 * k ^ 6 < n + 1 := by
    have : k ^ 12 < n + 5 * k := by omega
    nlinarith
  have := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
  omega

import OMAReductions.R_oeis_a242222_R1
import Mathlib

-- Step oeis-a242222.R1.H2: Moebius inversion counting primitive roots in a finite sample.
-- Classical argument: sum over d | N of mu d [x^(N/d) = 1] is the indicator of order N.

namespace OMA.A242222H2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Classical

lemma sum_moebius_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := by
  have h : (∑ d ∈ m.divisors, (μ d : ℤ)) = if m = 1 then 1 else 0 := by
    have := congrArg (fun F : ArithmeticFunction ℤ => F m) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at this
    rw [this]
    split_ifs with hm
    · subst hm; rfl
    · exact one_apply_ne hm
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum] at h2
  rw [h2]
  split_ifs <;> simp

lemma sum_moebius_div (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ N.divisors, (μ d : ℝ) * (1 / d)) = (N.totient : ℝ) / N := by
  have hinv := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (n.totient : ℝ)) (g := fun n => (n : ℝ))).mp (by
      intro n _
      rw [← Nat.cast_sum, Nat.sum_totient]) N hN
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (μ i : ℝ) * (j : ℝ))] at hinv
  rw [← hinv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    exact_mod_cast this
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_div hdN hd0]
  field_simp

lemma pointwise {M : Type*} [CommMonoid M] (N : ℕ) (hN : 0 < N) (x : M) :
    (∑ d ∈ N.divisors, (μ d : ℝ) * (if x ^ (N / d) = 1 then 1 else 0)) =
      if IsPrimitiveRoot x N then 1 else 0 := by
  by_cases hx : x ^ N = 1
  · set k := orderOf x with hkdef
    have hk : k ∣ N := orderOf_dvd_of_pow_eq_one hx
    have hkpos : 0 < k :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hx⟩)
    have key : ∀ d ∈ N.divisors, (x ^ (N / d) = 1 ↔ d ∣ N / k) := by
      intro d hd
      have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [← orderOf_dvd_iff_pow_eq_one, ← hkdef, Nat.dvd_div_iff_mul_dvd hdN,
        Nat.dvd_div_iff_mul_dvd hk, mul_comm]
    have hsum : (∑ d ∈ N.divisors, (μ d : ℝ) * (if x ^ (N / d) = 1 then 1 else 0)) =
        ∑ d ∈ (N / k).divisors, (μ d : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not N.divisors (fun d => d ∣ N / k)]
      have h1 : N.divisors.filter (fun d => d ∣ N / k) = (N / k).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hN'⟩, h⟩
          exact ⟨h, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hN hk) hkpos)⟩
        · rintro ⟨h, h'⟩
          exact ⟨⟨h.trans (Nat.div_dvd_of_dvd hk), hN.ne'⟩, h⟩
      rw [h1]
      have h2 : (∑ d ∈ N.divisors.filter (fun d => ¬ d ∣ N / k),
          (μ d : ℝ) * (if x ^ (N / d) = 1 then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [if_neg (fun h => hd.2 ((key d hd.1).mp h)), mul_zero]
      rw [h2, add_zero]
      apply Finset.sum_congr
      · rfl
      · intro d hd
        have hd' : d ∈ N.divisors := by
          rw [Nat.mem_divisors]
          rw [Nat.mem_divisors] at hd
          exact ⟨hd.1.trans (Nat.div_dvd_of_dvd hk), hN.ne'⟩
        rw [if_pos ((key d hd').mpr (Nat.dvd_of_mem_divisors hd)), mul_one]
    rw [hsum, sum_moebius_divisors]
    have hiff : N / k = 1 ↔ IsPrimitiveRoot x N := by
      rw [IsPrimitiveRoot.iff_orderOf, ← hkdef]
      constructor
      · intro h
        have := Nat.div_mul_cancel hk
        rw [h, one_mul] at this
        exact this
      · intro h
        rw [h, Nat.div_self hN]
    by_cases hp : IsPrimitiveRoot x N
    · rw [if_pos (hiff.mpr hp), if_pos hp]
    · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
  · have hnp : ¬ IsPrimitiveRoot x N := fun h => hx h.pow_eq_one
    rw [if_neg hnp]
    apply Finset.sum_eq_zero
    intro d hd
    have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
    have : ¬ x ^ (N / d) = 1 := by
      intro h
      apply hx
      rw [← Nat.div_mul_cancel hdN, pow_mul, h, one_pow]
    rw [if_neg this, mul_zero]

theorem main : OMA.R_oeis_a242222_R1.H2 := by
  intro p hp Q f
  simp only
  have hN : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set N := p - 1 with hNdef
  have hcard : ∀ P : ℕ → Prop, [DecidablePred P] →
      (((Q.filter P).card : ℕ) : ℝ) = ∑ q ∈ Q, (if P q then (1 : ℝ) else 0) := by
    intro P _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> simp
  have hsplit : ∀ c : ℝ, (∑ d ∈ N.divisors, (μ d : ℝ) *
      (((Q.filter fun q => f q ^ (N / d) = 1).card : ℝ) - c / d)) =
      (∑ d ∈ N.divisors, (μ d : ℝ) * ((Q.filter fun q => f q ^ (N / d) = 1).card : ℝ)) -
        c * ∑ d ∈ N.divisors, (μ d : ℝ) * (1 / d) := by
    intro c
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsplit, sum_moebius_div N hN]
  have hmain : (∑ d ∈ N.divisors, (μ d : ℝ) *
      ((Q.filter fun q => f q ^ (N / d) = 1).card : ℝ)) =
      ((Q.filter fun q => IsPrimitiveRoot (f q) N).card : ℝ) := by
    simp only [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    convert pointwise N hN (f q) using 4
  rw [hmain]
  ring

end OMA.A242222H2

theorem OMA.solution : OMA.R_oeis_a242222_R1.H2 := OMA.A242222H2.main

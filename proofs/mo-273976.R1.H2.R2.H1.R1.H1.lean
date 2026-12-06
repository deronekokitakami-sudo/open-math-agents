import OMAReductions.R_mo_273976_R1_H2_R2_H1_R1
import Mathlib

-- exp = 2 gives 2^2 - 1 = 3; both primes dividing 3 equal 3, contradicting divisor < factor.

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H1_R1.H1 := by
  intro exp d f _ he hd hf hlt hd3 hf3 _
  subst he
  norm_num at hd3 hf3
  have h1 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).1 hd3
  have h2 := (Nat.prime_dvd_prime_iff_eq hf Nat.prime_three).1 hf3
  omega

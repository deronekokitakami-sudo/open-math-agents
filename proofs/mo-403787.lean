import OMAStatements.S_mo_403787
import Mathlib

/-! Polynomial maps from affine space to SO(2) are constant, over ℂ and ℝ.
Over ℂ: (p + i q)(p - i q) = 1, units of MvPolynomial over a reduced ring are constants
(Mathlib `MvPolynomial.isUnit_iff_eq_C_of_isReduced`). Over ℝ: base change to ℂ. -/

namespace OMA.S_mo_403787.Proof

open MvPolynomial

lemma const_of {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) (h : ∃ c, p = C c) :
    p = C (p.coeff 0) := by
  obtain ⟨c, rfl⟩ := h
  simp

lemma complex_case (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have huv : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    rw [← h]
    linear_combination (-q ^ 2) * hI
  have hu : IsUnit (p + C Complex.I * q) := ⟨⟨_, _, huv, by rw [mul_comm]; exact huv⟩, rfl⟩
  have hv : IsUnit (p - C Complex.I * q) := ⟨⟨_, _, by rw [mul_comm]; exact huv, huv⟩, rfl⟩
  obtain ⟨a, -, ha⟩ := (isUnit_iff_eq_C_of_isReduced).1 hu
  obtain ⟨b, -, hb⟩ := (isUnit_iff_eq_C_of_isReduced).1 hv
  have h2 : (C (2 : ℂ) : MvPolynomial (Fin n) ℂ) * C (1 / 2) = 1 := by
    rw [← map_mul]; norm_num
  have h2I : (C (2 * Complex.I) : MvPolynomial (Fin n) ℂ) * C (1 / (2 * Complex.I)) = 1 := by
    rw [← map_mul, mul_one_div_cancel (by simp), map_one]
  have hC2 : (C (2 : ℂ) : MvPolynomial (Fin n) ℂ) = 2 := map_ofNat C 2
  have hC2I : (C (2 * Complex.I) : MvPolynomial (Fin n) ℂ) = 2 * C Complex.I := by
    rw [map_mul, hC2]
  constructor
  · apply const_of
    refine ⟨(a + b) * (1 / 2), ?_⟩
    rw [map_mul, map_add, ← ha, ← hb]
    linear_combination (-p) * h2 + hC2 * p * C (1 / 2)
  · apply const_of
    refine ⟨(a - b) * (1 / (2 * Complex.I)), ?_⟩
    rw [map_mul, map_sub, ← ha, ← hb]
    linear_combination (-q) * h2I + hC2I * q * C (1 / (2 * Complex.I))

lemma real_case (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  set f : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℂ := map (algebraMap ℝ ℂ) with hf
  have hinj : Function.Injective f := map_injective _ (algebraMap ℝ ℂ).injective
  have h' : f p ^ 2 + f q ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := complex_case n (f p) (f q) h'
  constructor
  · apply hinj
    rw [hp, hf, coeff_map, map_C]
  · apply hinj
    rw [hq, hf, coeff_map, map_C]

end OMA.S_mo_403787.Proof

theorem OMA.solution : type_of% @OMA.S_mo_403787.main :=
  ⟨OMA.S_mo_403787.Proof.complex_case, OMA.S_mo_403787.Proof.real_case⟩

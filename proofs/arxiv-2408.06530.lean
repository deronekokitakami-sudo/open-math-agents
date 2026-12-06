import OMAStatements.S_arxiv_2408_06530
import Mathlib

namespace OMAProof2408

open OMA.S_arxiv_2408_06530

theorem mono_mem {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (a : Fin h → ℕ) :
    (∏ i, g i ^ a i) ∈ Ideal.span (Set.range g) ^ (∑ i, a i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem pow_le_span {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (N : ℕ) :
    Ideal.span (Set.range g) ^ N ≤
      Ideal.span {x | ∃ a : Fin h → ℕ, ∑ i, a i = N ∧ x = ∏ i, g i ^ a i} := by
  induction N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, eq_top_iff, ← Ideal.span_singleton_one]
    apply Ideal.span_mono
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | succ N ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span']
    apply Ideal.span_mono
    rintro z ⟨x, ⟨a, ha, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    refine ⟨a + Pi.single j 1, ?_, ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, ha, Fintype.sum_eq_single j]
      · simp
      · intro i hi; simp [Pi.single_eq_of_ne hi]
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single j]
      · simp
      · intro i hi; simp [Pi.single_eq_of_ne hi]

theorem mono_mem_frob {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (q ℓ : ℕ) (hq : 0 < q)
    (a : Fin h → ℕ) (ha : ℓ * q + h * (q - 1) + 1 ≤ ∑ i, a i) :
    (∏ i, g i ^ a i) ∈ frobeniusPower (Ideal.span (Set.range g) ^ (ℓ + 1)) q := by
  have hdec : ∀ i, a i = q * (a i / q) + a i % q := fun i => (Nat.div_add_mod _ _).symm
  have hsum : ∑ i, a i = q * ∑ i, a i / q + ∑ i, a i % q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hdec i
  have hr : ∑ i, a i % q ≤ h * (q - 1) := by
    calc ∑ i, a i % q ≤ ∑ _i : Fin h, (q - 1) :=
          Finset.sum_le_sum fun i _ => by have := Nat.mod_lt (a i) hq; omega
      _ = h * (q - 1) := by simp
  have hb : ℓ + 1 ≤ ∑ i, a i / q := by
    by_contra hc
    have h1 : q * ∑ i, a i / q ≤ q * ℓ := Nat.mul_le_mul_left _ (by omega)
    have h2 : ℓ * q = q * ℓ := Nat.mul_comm _ _
    omega
  have heq : (∏ i, g i ^ a i) = (∏ i, g i ^ (a i / q)) ^ q * ∏ i, g i ^ (a i % q) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [hdec i]
    rw [pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm q]
  rw [heq]
  apply Ideal.mul_mem_right
  apply Ideal.subset_span
  refine ⟨_, ?_, rfl⟩
  exact Ideal.pow_le_pow_right hb (mono_mem g _)

end OMAProof2408

open OMAProof2408 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < q := pow_pos hp.pos e
  constructor
  · refine (pow_le_span g _).trans ?_
    rw [Ideal.span_le]
    rintro x ⟨a, ha, rfl⟩
    exact mono_mem_frob g q ℓ hq a ha.ge
  · show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro y ⟨x, hx, rfl⟩
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx q

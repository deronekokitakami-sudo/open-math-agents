import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
import Mathlib

/-!
Modular equations modulo two for odd prime dilations of the odd-square series `J`
(Nicolas and Serre, Théorème 3.1). The proof here is elementary and uses no modular forms.
On the Tate curve `y^2 + xy = x^3 + J` in characteristic two, doubling is
`x(2P) = x(P)^2 + J / x(P)^2`. As `2^(p-1) = 1` modulo `p`, the `x`-coordinates of the points
`z^i` of order `p` satisfy a monic equation over `F_2[J]`, and
`J(q^p) = J(q) + ∑ W1(z^i)` over half of the `p`-th roots of unity, where `W1` is the odd part
of `x`. The doubling formula is the product identity `WW * W1 = J`, proved by Liouville's
elementary method (bijections between solutions of `dx + fy = N`).
-/

open Finset

namespace OMA.ModEqTwo

/-- Quadruples `(d,x,f,y)` with `dx+fy=N`, `d`, `f` odd and `x` even. -/
def T (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (N+1) ×ˢ range (N+1) ×ˢ range (N+1) ×ˢ range (N+1)).filter fun w =>
    w.1 * w.2.1 + w.2.2.1 * w.2.2.2 = N ∧ 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.1 ∧ 0 < w.2.2.2 ∧
      w.1 % 2 = 1 ∧ w.2.2.1 % 2 = 1 ∧ w.2.1 % 2 = 0

/-- Quadruples `(j,z,c,s)` with `jz+cs=N` and `j` even. -/
def U (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (N+1) ×ˢ range (N+1) ×ˢ range (N+1) ×ˢ range (N+1)).filter fun w =>
    w.1 * w.2.1 + w.2.2.1 * w.2.2.2 = N ∧ 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.1 ∧ 0 < w.2.2.2 ∧
      w.1 % 2 = 0

lemma bounds {N a b c d : ℕ} (h : a * b + c * d = N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : a < N + 1 ∧ b < N + 1 ∧ c < N + 1 ∧ d < N + 1 := by
  have h1 := Nat.le_mul_of_pos_right a hb
  have h2 := Nat.le_mul_of_pos_left b ha
  have h3 := Nat.le_mul_of_pos_right c hd
  have h4 := Nat.le_mul_of_pos_left d hc
  omega

lemma mem_T {N d x f y : ℕ} : (d, x, f, y) ∈ T N ↔ d * x + f * y = N ∧ 0 < d ∧ 0 < x ∧ 0 < f ∧
    0 < y ∧ d % 2 = 1 ∧ f % 2 = 1 ∧ x % 2 = 0 := by
  simp only [T, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, h1, h2, h3, h4, -⟩
  exact bounds h h1 h2 h3 h4

lemma mem_U {N j z c s : ℕ} : (j, z, c, s) ∈ U N ↔ j * z + c * s = N ∧ 0 < j ∧ 0 < z ∧ 0 < c ∧
    0 < s ∧ j % 2 = 0 := by
  simp only [U, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, h1, h2, h3, h4, -⟩
  exact bounds h h1 h2 h3 h4

lemma odd_of_eq {N a b c d : ℕ} (hN : N % 2 = 1) (h : a * b + c * d = N)
    (hab : a % 2 = 0 ∨ b % 2 = 0) : c % 2 = 1 ∧ d % 2 = 1 := by
  have h1 : (a * b) % 2 = 0 := by
    rcases hab with h | h <;> simp [Nat.mul_mod, h]
  have h2 : (c * d) % 2 = 1 := by omega
  rw [Nat.mul_mod] at h2
  rcases Nat.mod_two_eq_zero_or_one c with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one d with h4 | h4 <;> simp [h3, h4] at h2 ⊢

section
variable {k : Type*} [CommRing k] (e : ℕ → k) {N : ℕ}

lemma sum_T_add (hN : N % 2 = 1) :
    ∑ w ∈ T N, e (w.1 + w.2.2.1) = ∑ w ∈ (U N).filter (fun w => w.2.2.1 < w.1), e w.1 := by
  refine Finset.sum_nbij'
    (fun w => if w.2.1 < w.2.2.2 then (w.1 + w.2.2.1, w.2.1, w.2.2.1, w.2.2.2 - w.2.1)
      else (w.1 + w.2.2.1, w.2.2.2, w.1, w.2.1 - w.2.2.2))
    (fun w => if w.2.1 % 2 = 0 then (w.1 - w.2.2.1, w.2.1, w.2.2.1, w.2.1 + w.2.2.2)
      else (w.2.2.1, w.2.1 + w.2.2.2, w.1 - w.2.2.1, w.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_T] at h
    obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨-, h8⟩ := odd_of_eq hN h (Or.inr h7)
    dsimp only
    split_ifs with hlt
    · rw [mem_filter, mem_U]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega⟩, by dsimp only; omega⟩
      zify [hlt.le] at h ⊢
      linear_combination h
    · rw [mem_filter, mem_U]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega⟩, by dsimp only; omega⟩
      have hle : y ≤ x := by omega
      zify [hle] at h ⊢
      linear_combination h
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    obtain ⟨h7, h8⟩ := odd_of_eq hN h (Or.inl h5)
    dsimp only at h6 ⊢
    split_ifs with hz
    · rw [mem_T]
      refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      zify [h6.le] at h ⊢
      linear_combination h
    · rw [mem_T]
      refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      zify [h6.le] at h ⊢
      linear_combination h
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_T] at h
    obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨-, h8⟩ := odd_of_eq hN h (Or.inr h7)
    dsimp only
    by_cases hlt : x < y
    · rw [if_pos hlt]
      dsimp only
      rw [if_pos h7]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
    · rw [if_neg hlt]
      dsimp only
      rw [if_neg (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    by_cases hlt : z % 2 = 0
    · rw [if_pos hlt]
      dsimp only
      rw [if_pos (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
    · rw [if_neg hlt]
      dsimp only
      rw [if_neg (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  · rintro ⟨d, x, f, y⟩ h
    dsimp only
    split_ifs <;> rfl

lemma sum_T_dist (he : e 0 = 0) (hN : N % 2 = 1) :
    ∑ w ∈ T N, e (Nat.dist w.1 w.2.2.1) =
      ∑ w ∈ (U N).filter (fun w => w.2.1 < w.2.2.2), e w.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (T N) (fun w => w.1 ≠ w.2.2.1)]
  have h0 : ∑ w ∈ (T N).filter (fun w => ¬ w.1 ≠ w.2.2.1), e (Nat.dist w.1 w.2.2.1) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [mem_filter, not_not] at hw
    rw [hw.2, Nat.dist_self, he]
  rw [h0, add_zero]
  refine Finset.sum_nbij'
    (fun w => if w.2.2.1 < w.1 then (w.1 - w.2.2.1, w.2.1, w.2.2.1, w.2.1 + w.2.2.2)
      else (w.2.2.1 - w.1, w.2.2.2, w.1, w.2.1 + w.2.2.2))
    (fun w => if w.2.1 % 2 = 0 then (w.2.2.1 + w.1, w.2.1, w.2.2.1, w.2.2.2 - w.2.1)
      else (w.2.2.1, w.2.2.2 - w.2.1, w.2.2.1 + w.1, w.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_filter, mem_T] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := h
    dsimp only at hne ⊢
    split_ifs with hlt
    · rw [mem_filter, mem_U]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega⟩, by dsimp only; omega⟩
      zify [hlt.le] at h ⊢
      linear_combination h
    · rw [mem_filter, mem_U]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega⟩, by dsimp only; omega⟩
      have hle : d ≤ f := by omega
      zify [hle] at h ⊢
      linear_combination h
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    obtain ⟨h7, h8⟩ := odd_of_eq hN h (Or.inl h5)
    dsimp only at h6 ⊢
    split_ifs with hz
    · rw [mem_filter, mem_T]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by dsimp only; omega⟩
      zify [h6.le] at h ⊢
      linear_combination h
    · rw [mem_filter, mem_T]
      refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by dsimp only; omega⟩
      zify [h6.le] at h ⊢
      linear_combination h
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_filter, mem_T] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := h
    obtain ⟨-, h8⟩ := odd_of_eq hN h (Or.inr h7)
    dsimp only at hne ⊢
    by_cases hlt : f < d
    · rw [if_pos hlt]
      dsimp only
      rw [if_pos h7]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
    · rw [if_neg hlt]
      dsimp only
      rw [if_neg (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    by_cases hlt : z % 2 = 0
    · rw [if_pos hlt]
      dsimp only
      rw [if_pos (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
    · rw [if_neg hlt]
      dsimp only
      rw [if_neg (by omega)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega
  · rintro ⟨d, x, f, y⟩ h
    dsimp only
    split_ifs with hlt
    · congr 1; simp only [Nat.dist]; omega
    · congr 1; simp only [Nat.dist]; omega

lemma sum_U_orbit (hN : N % 2 = 1) :
    ∑ w ∈ (U N).filter (fun w => w.2.2.1 < w.1), e w.1 =
      ∑ w ∈ (U N).filter (fun w => w.2.1 ≤ w.2.2.2), e w.1 := by
  refine Finset.sum_nbij'
    (fun w => (w.1, w.2.1 - (w.2.1 - 1) / w.2.2.2 * w.2.2.2,
      w.2.2.1 + (w.2.1 - 1) / w.2.2.2 * w.1, w.2.2.2))
    (fun w => (w.1, w.2.1 + w.2.2.1 / w.1 * w.2.2.2,
      w.2.2.1 - w.2.2.1 / w.1 * w.1, w.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    have hle := Nat.div_mul_le_self (z - 1) s
    have hlt := Nat.lt_div_mul_add (a := z - 1) h4
    generalize (z - 1) / s = t at *
    rw [mem_filter, mem_U]
    refine ⟨⟨?_, by omega, by omega, by positivity, by omega, by omega⟩, by dsimp only; omega⟩
    have hle' : t * s ≤ z := by omega
    zify [hle'] at h ⊢
    linear_combination h
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    obtain ⟨h7, h8⟩ := odd_of_eq hN h (Or.inl h5)
    dsimp only at h6 ⊢
    have hle := Nat.div_mul_le_self c j
    have hlt := Nat.lt_div_mul_add (a := c) h1
    generalize c / j = t at *
    have hev : t * j % 2 = 0 := by simp [Nat.mul_mod, h5]
    rw [mem_filter, mem_U]
    refine ⟨⟨?_, by omega, by positivity, by omega, by omega, by omega⟩, by dsimp only; omega⟩
    zify [hle] at h ⊢
    linear_combination h
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    have hle := Nat.div_mul_le_self (z - 1) s
    generalize (z - 1) / s = t at *
    have : (c + t * j) / j = t := by
      rw [Nat.add_mul_div_right _ _ h1, Nat.div_eq_of_lt h6, zero_add]
    rw [this]
    simp only [Prod.mk.injEq, and_true, true_and]
    omega
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    have hle := Nat.div_mul_le_self c j
    generalize c / j = t at *
    have : (z + t * s - 1) / s = t := by
      rw [show z + t * s - 1 = (z - 1) + t * s by omega, Nat.add_mul_div_right _ _ h4,
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [this]
    simp only [Prod.mk.injEq, and_true, true_and]
    omega
  · rintro ⟨j, z, c, s⟩ h
    rfl

lemma sum_U_eq (hN : N % 2 = 1) :
    ∑ w ∈ (U N).filter (fun w => w.2.1 = w.2.2.2), e w.1 =
      ∑ D ∈ N.divisors, ∑ j ∈ (range D).filter (fun j => 0 < j ∧ j % 2 = 0), e j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun w => ⟨w.1 + w.2.2.1, w.1⟩)
    (fun x => (x.2, N / x.1, x.1 - x.2, N / x.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    subst h6
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range]
    refine ⟨⟨⟨z, ?_⟩, by omega⟩, by omega, by omega, by omega⟩
    rw [← h]; ring
  · rintro ⟨D, j⟩ h
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at h
    obtain ⟨⟨⟨s, hs⟩, h0⟩, h1, h2, h3⟩ := h
    have hD : 0 < D := by omega
    have : N / D = s := by rw [hs]; exact Nat.mul_div_cancel_left _ hD
    dsimp only
    rw [this, mem_filter, mem_U]
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; omega
      · exact h
    refine ⟨⟨?_, by omega, by omega, by omega, by omega, by omega⟩, rfl⟩
    rw [hs]
    zify [h1.le]
    ring
  · rintro ⟨j, z, c, s⟩ h
    rw [mem_filter, mem_U] at h
    obtain ⟨⟨h, h1, h2, h3, h4, h5⟩, h6⟩ := h
    dsimp only at h6 ⊢
    subst h6
    have : N / (j + c) = z := by
      rw [← h, ← add_mul]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [this]
    simp only [Prod.mk.injEq, and_true, true_and]
    omega
  · rintro ⟨D, j⟩ h
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at h
    dsimp only
    rw [show j + (D - j) = D by omega]
  · rintro ⟨j, z, c, s⟩ h
    rfl

/-- The Liouville identity modulo two. -/
lemma liouville [CharP k 2] (he : e 0 = 0) (hN : N % 2 = 1) :
    ∑ w ∈ T N, (e (w.1 + w.2.2.1) + e (Nat.dist w.1 w.2.2.1)) =
      ∑ D ∈ N.divisors, ∑ j ∈ (range D).filter (fun j => 0 < j ∧ j % 2 = 0), e j := by
  rw [Finset.sum_add_distrib, sum_T_add e hN, sum_T_dist e he hN, sum_U_orbit e hN,
    ← sum_U_eq e hN]
  have h := Finset.sum_filter_add_sum_filter_not ((U N).filter (fun w => w.2.1 ≤ w.2.2.2))
    (fun w => w.2.1 < w.2.2.2) (fun w => e w.1)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have h1 : (U N).filter (fun w => w.2.1 ≤ w.2.2.2 ∧ w.2.1 < w.2.2.2) =
      (U N).filter (fun w => w.2.1 < w.2.2.2) :=
    Finset.filter_congr fun w _ => by omega
  have h2 : (U N).filter (fun w => w.2.1 ≤ w.2.2.2 ∧ ¬ w.2.1 < w.2.2.2) =
      (U N).filter (fun w => w.2.1 = w.2.2.2) :=
    Finset.filter_congr fun w _ => by omega
  rw [h1, h2] at h
  rw [← h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end

/-- The number of divisors is odd exactly for squares. -/
lemma card_divisors_odd {n : ℕ} (hn : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  have h : n.divisors.card % 2 = (n.divisors.filter (fun d => n / d = d)).card % 2 := by
    have := Finset.sum_involution (s := n.divisors.filter (fun d => n / d ≠ d))
      (f := fun _ => (1 : ZMod 2)) (fun d _ => n / d) (fun _ _ => by decide)
      (fun d hd _ => (mem_filter.1 hd).2)
      (fun d hd => by
        rw [mem_filter, Nat.mem_divisors] at hd ⊢
        rw [Nat.div_div_self hd.1.1 hn]
        exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn⟩, hd.2.symm⟩)
      (fun d hd => by
        rw [mem_filter, Nat.mem_divisors] at hd
        exact Nat.div_div_self hd.1.1 hn)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at this
    have h2 := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => n / d = d)
    change _ ∣ (n.divisors.filter (fun d => ¬ n / d = d)).card at this
    omega
  rw [Nat.odd_iff, h, ← Nat.odd_iff]
  constructor
  · intro ho
    obtain ⟨d, hd⟩ := Finset.card_pos.1 ho.pos
    rw [mem_filter, Nat.mem_divisors] at hd
    exact ⟨d, by conv_lhs => rw [← Nat.div_mul_cancel hd.1.1, hd.2]⟩
  · rintro ⟨r, rfl⟩
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hn
      · exact h
    have : (r * r).divisors.filter (fun d => r * r / d = d) = {r} := by
      ext d
      rw [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        have := Nat.div_mul_cancel h1
        rw [h2] at this
        exact (Nat.mul_self_inj.1 this)
      · rintro rfl
        exact ⟨⟨Dvd.intro _ rfl, hn⟩, Nat.mul_div_cancel _ hr⟩
    rw [this]
    simp


section series
variable {k : Type*} [Field k] [CharP k 2]

/-- `v^d + v^(-d)`. -/
noncomputable def ee (v : k) (d : ℕ) : k := v ^ d + v⁻¹ ^ d

omit [CharP k 2] in
lemma ee_mul_add {v : k} (hv : v ≠ 0) (d t : ℕ) :
    ee v d * ee v (d + t) = ee v (d + (d + t)) + ee v t := by
  have h : v ^ d * v⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hv, one_pow]
  simp only [ee, pow_add]
  linear_combination (v ^ t + v⁻¹ ^ t) * h

omit [CharP k 2] in
lemma ee_mul {v : k} (hv : v ≠ 0) (d f : ℕ) :
    ee v d * ee v f = ee v (d + f) + ee v (Nat.dist d f) := by
  rcases Nat.le_total d f with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ee_mul_add hv, show Nat.dist d (d + t) = t by simp only [Nat.dist]; omega]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mul_comm, ee_mul_add hv, show Nat.dist (f + t) f = t by simp only [Nat.dist]; omega,
      add_comm f (f + t)]

lemma ee_zero (v : k) : ee v 0 = 0 := by
  simp only [ee, pow_zero]
  exact CharTwo.add_self_eq_zero 1

lemma sq_ne_one {v : k} (h1 : v ≠ 1) : v ^ 2 ≠ 1 := by
  intro h
  have h2 : (v + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, h, one_pow, CharTwo.add_self_eq_zero]
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  exact h1 (CharTwo.add_eq_zero.1 h3)

lemma ee_one_ne {v : k} (hv : v ≠ 0) (h1 : v ≠ 1) : ee v 1 ≠ 0 := by
  intro h
  simp only [ee, pow_one] at h
  have h2 := CharTwo.add_eq_zero.1 h
  apply sq_ne_one h1
  rw [pow_two]
  nth_rewrite 2 [h2]
  exact mul_inv_cancel₀ hv

lemma ee_sq (u : k) (d : ℕ) : ee u d ^ 2 = ee (u ^ 2) d := by
  simp only [ee, CharTwo.add_sq]
  rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d 2]

lemma ee_odd {v : k} (hv : v ≠ 0) (m : ℕ) :
    ee v (2 * m + 1) = ee v 1 *
      (1 + ∑ j ∈ (range (2 * m + 1)).filter (fun j => 0 < j ∧ j % 2 = 0), ee v j) := by
  induction m with
  | zero => simp [Finset.filter_singleton]
  | succ m ih =>
    have hset : (range (2 * (m + 1) + 1)).filter (fun j => 0 < j ∧ j % 2 = 0) =
        insert (2 * m + 2) ((range (2 * m + 1)).filter (fun j => 0 < j ∧ j % 2 = 0)) := by
      ext a
      simp only [mem_filter, mem_range, mem_insert]
      omega
    have h1 := ee_mul hv 1 (2 * m + 2)
    rw [show Nat.dist 1 (2 * m + 2) = 2 * m + 1 by simp only [Nat.dist]; omega] at h1
    have h2 := CharTwo.add_self_eq_zero (ee v (2 * m + 1))
    rw [hset, Finset.sum_insert (by simp), show 2 * (m + 1) + 1 = 1 + (2 * m + 2) by ring]
    linear_combination -h1 + ih - h2

/-- Sum of `v^d+v^(-d)` over the odd divisors. -/
noncomputable def sg (v : k) (n : ℕ) : k := ∑ d ∈ n.divisors.filter (fun d => d % 2 = 1), ee v d

/-- The `x`-coordinate on the Tate curve. -/
noncomputable def XX (v : k) : PowerSeries k :=
  PowerSeries.mk fun n => if n = 0 then (ee v 1)⁻¹ else sg v n

noncomputable def WW (v : k) : PowerSeries k :=
  PowerSeries.mk fun n => if n = 0 then (ee v 1)⁻¹ else if n % 2 = 0 then sg v n else 0

noncomputable def W1 (v : k) : PowerSeries k :=
  PowerSeries.mk fun n => if n % 2 = 1 then sg v n else 0

variable (k) in
open Classical in
/-- The odd-square series. -/
noncomputable def JJ : PowerSeries k :=
  PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

lemma XX_eq (v : k) : XX v = WW v + W1 v := by
  ext n
  simp only [XX, WW, W1, map_add, PowerSeries.coeff_mk]
  by_cases h0 : n = 0
  · subst h0; simp
  · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h0, h]

lemma sg_double (u : k) {m : ℕ} (hm : m ≠ 0) : sg u m ^ 2 = sg (u ^ 2) (2 * m) := by
  have hset : (2 * m).divisors.filter (fun d => d % 2 = 1) =
      m.divisors.filter (fun d => d % 2 = 1) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h, -⟩, h2⟩
      exact ⟨⟨(Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 (Nat.odd_iff.2 h2))).1 h, hm⟩, h2⟩
    · rintro ⟨⟨h, -⟩, h2⟩
      exact ⟨⟨h.mul_left 2, by omega⟩, h2⟩
  rw [sg, sg, hset, ← frobenius_def, map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [frobenius_def, ee_sq]

lemma XX_sq (u : k) : XX u ^ 2 = WW (u ^ 2) := by
  have h : PowerSeries.map (frobenius k 2) ((XX u).expand 2 (by decide)) = XX u ^ 2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  rw [← h]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand]
  simp only [XX, WW, PowerSeries.coeff_mk]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [frobenius_def, inv_pow, ee_sq]
  · omega
  · omega
  · omega
  · rw [frobenius_def, sg_double u h2, Nat.mul_div_cancel' h1]
  · omega
  · omega
  · omega
  · exact map_zero _

lemma natCast_parity (n : ℕ) : (n : k) = if n % 2 = 1 then 1 else 0 := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, CharTwo.two_eq_zero, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

open Classical in
lemma card_cast {n : ℕ} (hn : n % 2 = 1) :
    (n.divisors.card : k) = if Odd n ∧ IsSquare n then 1 else 0 := by
  rw [natCast_parity]
  have h := card_divisors_odd (n := n) (by omega)
  rw [Nat.odd_iff] at h
  simp only [h, Nat.odd_iff.2 hn, true_and]

lemma sg_odd (v : k) {n : ℕ} (hn : n % 2 = 1) : sg v n = ∑ d ∈ n.divisors, ee v d := by
  rw [sg, Finset.filter_true_of_mem]
  intro d hd
  exact Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hn) (Nat.dvd_of_mem_divisors hd))

lemma gamma_sum {v : k} (hv : v ≠ 0) (h1 : v ≠ 1) {N : ℕ} (hN : N % 2 = 1) :
    (ee v 1)⁻¹ * sg v N = (N.divisors.card : k) +
      ∑ D ∈ N.divisors, ∑ j ∈ (range D).filter (fun j => 0 < j ∧ j % 2 = 0), ee v j := by
  rw [sg_odd v hN, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD2 : D % 2 = 1 :=
    Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hN) (Nat.dvd_of_mem_divisors hD))
  obtain ⟨m, rfl⟩ : ∃ m, D = 2 * m + 1 := ⟨D / 2, by omega⟩
  rw [ee_odd hv m, inv_mul_cancel_left₀ (ee_one_ne hv h1), Nat.cast_one]

lemma conv_sum (v : k) {N : ℕ} (hN : N % 2 = 1) :
    ∑ p ∈ antidiagonal N, (if p.1 % 2 = 0 then sg v p.1 else 0) *
      (if p.2 % 2 = 1 then sg v p.2 else 0) = ∑ w ∈ T N, ee v w.1 * ee v w.2.2.1 := by
  have h1 : ∀ p ∈ antidiagonal N, (if p.1 % 2 = 0 then sg v p.1 else 0) *
      (if p.2 % 2 = 1 then sg v p.2 else 0) =
      if p.1 % 2 = 0 then ∑ q ∈ p.1.divisors.filter (fun d => d % 2 = 1) ×ˢ
        p.2.divisors.filter (fun d => d % 2 = 1), ee v q.1 * ee v q.2 else 0 := by
    rintro ⟨a, b⟩ hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    by_cases ha : a % 2 = 0
    · rw [if_pos ha, if_pos ha, if_pos (by omega), sg, sg, Finset.sum_mul_sum,
        Finset.sum_product]
    · rw [if_neg ha, if_neg ha, zero_mul]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.2.1, x.1.1 / x.2.1, x.2.2, x.1.2 / x.2.2))
    (fun w => ⟨(w.1 * w.2.1, w.2.2.1 * w.2.2.2), (w.1, w.2.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, d, f⟩ h
    simp only [mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_product, Nat.mem_divisors] at h
    obtain ⟨⟨h1, h2⟩, ⟨⟨⟨x, rfl⟩, h3⟩, h4⟩, ⟨⟨y, rfl⟩, h5⟩, h6⟩ := h
    have hd : 0 < d := by omega
    have hf : 0 < f := by omega
    dsimp only
    rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hf, mem_T]
    refine ⟨h1, hd, Nat.pos_of_ne_zero (right_ne_zero_of_mul h3), hf,
      Nat.pos_of_ne_zero (right_ne_zero_of_mul h5), h4, h6, ?_⟩
    rw [Nat.mul_mod, h4] at h2
    omega
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_T] at h
    obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ := h
    simp only [mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_product, Nat.mem_divisors]
    exact ⟨⟨h, by simp [Nat.mul_mod, h7]⟩, ⟨⟨Dvd.intro _ rfl, by positivity⟩, h5⟩,
      ⟨Dvd.intro _ rfl, by positivity⟩, h6⟩
  · rintro ⟨⟨a, b⟩, d, f⟩ h
    simp only [mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_product, Nat.mem_divisors] at h
    dsimp only
    rw [Nat.mul_div_cancel' h.2.1.1.1, Nat.mul_div_cancel' h.2.2.1.1]
  · rintro ⟨d, x, f, y⟩ h
    rw [mem_T] at h
    dsimp only
    rw [Nat.mul_div_cancel_left _ h.2.1, Nat.mul_div_cancel_left _ h.2.2.2.1]
  · rintro ⟨⟨a, b⟩, d, f⟩ h
    rfl

/-- The product of the even and the odd part of `x` is the odd-square series. -/
lemma WW_mul_W1 {v : k} (hv : v ≠ 0) (h1 : v ≠ 1) : WW v * W1 v = JJ k := by
  have hW : WW v = PowerSeries.C (ee v 1)⁻¹ +
      PowerSeries.mk (fun n => if n % 2 = 0 then sg v n else 0) := by
    ext n
    simp only [WW, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    by_cases h : n = 0
    · subst h; simp [sg]
    · simp [h]
  ext N
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    · rw [JJ, PowerSeries.coeff_mk, if_neg]
      rintro ⟨h, -⟩
      rw [Nat.odd_iff] at h
      omega
    · rintro ⟨a, b⟩ h
      rw [HasAntidiagonal.mem_antidiagonal] at h
      simp only [WW, W1, PowerSeries.coeff_mk] at h ⊢
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · rw [if_neg (by omega : ¬ b % 2 = 1), mul_zero]
      · rw [if_neg (by omega : ¬ a = 0), if_neg (by omega), zero_mul]
  · have hT : ∑ w ∈ T N, ee v w.1 * ee v w.2.2.1 =
        ∑ w ∈ T N, (ee v (w.1 + w.2.2.1) + ee v (Nat.dist w.1 w.2.2.1)) :=
      Finset.sum_congr rfl fun w _ => ee_mul hv w.1 w.2.2.1
    rw [hW, add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    simp only [W1, JJ, PowerSeries.coeff_mk]
    rw [conv_sum v hN, if_pos hN, gamma_sum hv h1 hN,
      hT,
      liouville (ee v) (ee_zero v) hN, add_assoc, CharTwo.add_self_eq_zero, add_zero,
      card_cast hN]

lemma doubling {u : k} (hu : u ≠ 0) (h1 : u ≠ 1) :
    XX (u ^ 2) * XX u ^ 2 = XX u ^ 4 + JJ k := by
  rw [← WW_mul_W1 (pow_ne_zero 2 hu) (sq_ne_one h1), XX_eq (u ^ 2),
    show XX u ^ 4 = (XX u ^ 2) ^ 2 by ring, XX_sq]
  ring

end series

section integral

open Polynomial

lemma integral_of_cycle {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    (j : A) (x : ℕ → B) (h : ∀ i, x (i + 1) * x i ^ 2 = x i ^ 4 + algebraMap A B j)
    (n : ℕ) (hn : x (n + 1) = x 0) : IsIntegral A (x 0) := by
  have key : ∀ m : ℕ, ∃ P Q : A[X], P.Monic ∧ Q.natDegree + 2 ≤ P.natDegree ∧
      x (m + 1) * aeval (x 0) Q = aeval (x 0) P := by
    intro m
    induction m with
    | zero =>
      refine ⟨X ^ 4 + C j, X ^ 2, monic_X_pow_add_C j (by decide), ?_, ?_⟩
      · rw [natDegree_X_pow_add_C, natDegree_X_pow]
      · simpa using h 0
    | succ m ih =>
      obtain ⟨P, Q, hP, hd, he⟩ := ih
      have hlt : (C j * Q ^ 4).natDegree < (P ^ 4).natDegree := by
        have h1 := natDegree_C_mul_le j (Q ^ 4)
        have h2 := natDegree_pow_le (p := Q) (n := 4)
        rw [hP.natDegree_pow]
        omega
      refine ⟨P ^ 4 + C j * Q ^ 4, P ^ 2 * Q ^ 2,
        (hP.pow 4).add_of_left (degree_lt_degree hlt), ?_, ?_⟩
      · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hP.natDegree_pow]
        have h1 := natDegree_mul_le (p := P ^ 2) (q := Q ^ 2)
        have h2 := natDegree_pow_le (p := Q) (n := 2)
        rw [hP.natDegree_pow] at h1
        omega
      · simp only [map_mul, map_pow, map_add, aeval_C]
        rw [← he]
        linear_combination (aeval (x 0) Q) ^ 4 * h (m + 1)
  obtain ⟨P, Q, hP, hd, he⟩ := key n
  have hlt : (-(X * Q)).natDegree < P.natDegree := by
    rw [natDegree_neg]
    have h1 := natDegree_mul_le (p := (X : A[X])) (q := Q)
    rw [natDegree_X] at h1
    omega
  refine ⟨P + -(X * Q), hP.add_of_left (degree_lt_degree hlt), ?_⟩
  rw [← aeval_def, map_add, map_neg, map_mul, aeval_X, ← he, hn]
  ring

end integral

section main
variable {k : Type*} [Field k] [CharP k 2]

lemma ne_one_pow {u : k} (h1 : u ≠ 1) (i : ℕ) : u ^ 2 ^ i ≠ 1 := by
  induction i with
  | zero => simpa using h1
  | succ i ih => rw [pow_succ 2 i, pow_mul]; exact sq_ne_one ih

variable {A : Type*} [CommRing A] [Nontrivial A] [Algebra A (PowerSeries k)]

lemma XX_integral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : A)
    (hj : algebraMap A (PowerSeries k) j = JJ k) {u : k} (hu : u ^ p = 1) (h1 : u ≠ 1) :
    IsIntegral A (XX u) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hu
    exact zero_ne_one hu
  have hp3 := hp.two_le
  have hF : 2 ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    rwa [Nat.totient_prime hp] at this
  have hper : u ^ 2 ^ (p - 1) = u := by
    have h := pow_eq_pow_mod (2 ^ (p - 1)) hu
    have h' := pow_eq_pow_mod 1 hu
    rw [h, hF, ← h', pow_one]
  have := integral_of_cycle j (fun i => XX (u ^ 2 ^ i)) (fun i => by
    have := doubling (pow_ne_zero (2 ^ i) hu0) (ne_one_pow h1 i)
    rw [← pow_mul, ← pow_succ] at this
    rw [hj]
    exact this) (p - 2) (by
    rw [show p - 2 + 1 = p - 1 by omega, hper, pow_zero, pow_one])
  simpa using this

lemma W1_integral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : A)
    (hj : algebraMap A (PowerSeries k) j = JJ k) {v : k} (hv : v ^ p = 1) (h1 : v ≠ 1) :
    IsIntegral A (W1 v) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hu2 : (v ^ ((p + 1) / 2)) ^ 2 = v := by
    rw [← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, hv, one_mul]
  have hup : (v ^ ((p + 1) / 2)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hv, one_pow]
  generalize v ^ ((p + 1) / 2) = u at hu2 hup
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact h1 (by rw [← hu2, one_pow])
  have hW : W1 v = XX v - XX u ^ 2 := by
    rw [XX_sq, hu2, XX_eq]; ring
  rw [hW]
  exact (XX_integral hp hp2 j hj hv h1).sub ((XX_integral hp hp2 j hj hup hu1).pow 2)

omit [CharP k 2] in
lemma half_sum {w : k} (hw : w ≠ 0) (h : ℕ) :
    (1 + ∑ i ∈ range h, ee w (i + 1)) * w ^ h = ∑ i ∈ range (2 * h + 1), w ^ i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, show 2 * (h + 1) + 1 = (2 * h + 1 + 1) + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ', pow_zero]
    have h1 : ∑ i ∈ range (2 * h + 1), w ^ (i + 1) = w * ∑ i ∈ range (2 * h + 1), w ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : w⁻¹ ^ (h + 1) * w ^ (h + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
    rw [h1, ← ih]
    simp only [ee]
    linear_combination h2

omit [CharP k 2] in
lemma ee_pow (z : k) (i d : ℕ) : ee (z ^ i) d = ee (z ^ d) i := by
  simp only [ee, ← inv_pow, ← pow_mul, mul_comm]

lemma root_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : k} (hz : IsPrimitiveRoot z p) (d : ℕ) :
    ∑ i ∈ range (p / 2), ee (z ^ (i + 1)) d = if p ∣ d then 0 else 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hz0 : z ≠ 0 := hz.ne_zero hp.ne_zero
  simp only [ee_pow z _ d]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd d).2 h]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ee, inv_one, one_pow]
    exact CharTwo.add_self_eq_zero 1
  · have hw1 : z ^ d ≠ 1 := fun h' => h ((hz.pow_eq_one_iff_dvd d).1 h')
    have hwp : (z ^ d) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hw0 : z ^ d ≠ 0 := pow_ne_zero d hz0
    have h2 := half_sum hw0 (p / 2)
    rw [show 2 * (p / 2) + 1 = p by omega] at h2
    have h3 : (∑ i ∈ range p, (z ^ d) ^ i) * (z ^ d - 1) = 0 := by
      rw [geom_sum_mul, hwp, sub_self]
    rw [(mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hw1)] at h2
    exact (CharTwo.add_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hw0))).symm

lemma expand_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : k} (hz : IsPrimitiveRoot z p) :
    (JJ k).expand p hp.ne_zero = JJ k + ∑ i ∈ range (p / 2), W1 (z ^ (i + 1)) := by
  classical
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  ext n
  rw [PowerSeries.coeff_expand, map_add, map_sum]
  simp only [JJ, W1, PowerSeries.coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hno : ¬ Odd n := by rw [Nat.odd_iff]; omega
    simp only [hno, hn, false_and, if_false, zero_add]
    simp only [zero_ne_one, if_false, Finset.sum_const_zero]
    split_ifs with h1 h2
    · exact absurd (by rw [← Nat.mul_div_cancel' h1]; exact (Nat.odd_iff.2 hodd).mul h2.1) hno
    · rfl
    · rfl
  · simp only [hn, if_true, sg_odd _ hn]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun d _ => root_sum hp hp2 hz d),
      ← card_cast hn, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ d ∈ n.divisors, (((1 : ℕ) : k) + if p ∣ d then 0 else 1) = if p ∣ d then 1 else 0 := by
      intro d _
      split_ifs
      · simp
      · rw [Nat.cast_one, CharTwo.add_self_eq_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h2 h3 h3
    all_goals try
      have hm : (n / p) % 2 = 1 := by
        refine Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hn) (Nat.div_dvd_of_dvd h2))
      have hc : (n.divisors.filter (fun d => p ∣ d)).card = (n / p).divisors.card := by
        symm
        refine Finset.card_nbij' (fun d => p * d) (fun d => d / p) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_coe, Nat.mem_divisors] at hd
          rw [Finset.mem_coe, mem_filter, Nat.mem_divisors]
          exact ⟨⟨by
            conv_rhs => rw [← Nat.mul_div_cancel' h2]
            exact Nat.mul_dvd_mul_left p hd.1, by omega⟩, Dvd.intro _ rfl⟩
        · intro d hd
          rw [Finset.mem_coe, mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_coe, Nat.mem_divisors]
          exact ⟨Nat.div_dvd_div hd.2 hd.1.1, by omega⟩
        · intro d hd
          exact Nat.mul_div_cancel_left _ hp.pos
        · intro d hd
          rw [Finset.mem_coe, mem_filter] at hd
          exact Nat.mul_div_cancel' hd.2
      rw [hc, card_cast hm]
      simp [h3]
    rw [Finset.filter_false_of_mem]
    · simp
    · intro d hd hpd
      exact h2 (hpd.trans (Nat.dvd_of_mem_divisors hd))

theorem expand_integral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : A)
    (hj : algebraMap A (PowerSeries k) j = JJ k) {z : k} (hz : IsPrimitiveRoot z p) :
    IsIntegral A ((JJ k).expand p hp.ne_zero) := by
  rw [expand_eq hp hp2 hz]
  refine IsIntegral.add (hj ▸ isIntegral_algebraMap) (IsIntegral.sum _ fun i hi => ?_)
  rw [mem_range] at hi
  refine W1_integral hp hp2 j hj ?_ ?_
  · rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  · exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)

end main

end OMA.ModEqTwo

open OMA.ModEqTwo in
theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1
  intro J p hp hp2
  let k := AlgebraicClosure (ZMod 2)
  have : CharP k 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k).injective 2
  have : NeZero ((p : ℕ) : k) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff k 2] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  let ι : PowerSeries (ZMod 2) →+* PowerSeries k := PowerSeries.map (algebraMap (ZMod 2) k)
  have hι : Function.Injective ι := by
    intro a b hab
    ext n
    have := congrArg (PowerSeries.coeff n) hab
    simp only [ι, PowerSeries.coeff_map] at this
    exact (algebraMap (ZMod 2) k).injective this
  have hιJ : ι J = JJ k := by
    ext n
    simp only [ι, PowerSeries.coeff_map, J, JJ, PowerSeries.coeff_mk]
    split_ifs <;> simp
  let φ : Polynomial (ZMod 2) →+* PowerSeries k := ι.comp (Polynomial.aeval J).toRingHom
  have hφ : φ Polynomial.X = JJ k := by
    rw [← hιJ]
    simp [φ]
  obtain ⟨P, hP, h⟩ := @expand_integral k _ _ (Polynomial (ZMod 2)) _ _ φ.toAlgebra p hp hp2
    Polynomial.X hφ z hz
  refine ⟨P, hP, hι ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  have hx : ι (J.expand p hp.ne_zero) = (JJ k).expand p hp.ne_zero := by
    rw [← hιJ]
    exact PowerSeries.map_expand _ _ _ _
  rw [hx]
  exact h

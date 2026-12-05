import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R1
import Mathlib

/-! Step H1 of reduction Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H1.R1:
a sifted interval of controlled size with few close pairs.

Proof: sieve every prime up to x except B and except a block S of primes in (R0, n0],
take y = R0 x, and choose the class of m modulo W = prod S by averaging. Survivors are primes
q > x with q + s prime to W, plus few numbers built from S and B. The lower bound uses the
average over s and Chebyshev bounds (Mathlib); the upper bounds in windows use the Selberg sieve
in each residue class mod W. No prime number theorem in progressions is needed.

Reused (credit): the section HilbertDB.BrunTitchmarsh below is copied, cut after
`sifted_count`, from proofs/Erdos694.erdos_694.variants.inf_unique.R1.H1.R1.H2.lean of this
repository (own Selberg sieve there, sieve core adapted from the abstract Selberg sieve of
Steven Enamakel). We use its `card_filter_range_prod`, `sifted_count` and
`totient_mul_log_le_selbergG`. Everything in namespace E968S and the final theorem is new. -/
section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

/-- **Selberg sieve on `r + q j`.** The number of `j < N` with `r + q j` a prime `≥ z` is at most
`N / G_q + z^4` (no coprimality assumption on `r, q` needed). -/
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]
end HilbertDB.BrunTitchmarsh
end

section
open scoped Classical
open Finset Filter

namespace E968S

/-- The density of the reduced classes that avoid one more reduced class. -/
noncomputable def D (S : Finset ℕ) : ℝ := ∏ p ∈ S, (((p : ℝ) - 2) / ((p : ℝ) - 1))

theorem cop_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : (S : Set ℕ).Pairwise Nat.Coprime :=
  fun _ hp _ hq hne => (Nat.coprime_primes (hS _ hp) (hS _ hq)).mpr hne

theorem cnt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hS3 : ∀ p ∈ S, 3 ≤ p) (s : ℕ)
    (hs : ∀ p ∈ S, ¬ p ∣ s) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, ¬ p ∣ r ∧ ¬ p ∣ r + s)).card
      = ∏ p ∈ S, (p - 2) := by
  have key := HilbertDB.BrunTitchmarsh.card_filter_range_prod (fun p r => ¬ p ∣ r ∧ ¬ p ∣ r + s)
    (by
      intro p n
      have e1 : p ∣ n ↔ p ∣ n % p := (Nat.dvd_mod_iff (dvd_refl p)).symm
      have e2 : p ∣ n + s ↔ p ∣ n % p + s := by
        conv_lhs => rw [← Nat.mod_add_div n p, add_right_comm]
        exact Nat.dvd_add_left (dvd_mul_right _ _)
      rw [← e1, ← e2])
    S (fun p hp => (hS p hp).pos) (cop_primes hS)
  refine (Eq.trans ?_ key).trans ?_
  · congr 1; ext r; simp only [mem_filter]
  refine prod_congr rfl fun p hp => ?_
  have hp3 := hS3 p hp
  have hsp : 0 < s % p := Nat.pos_of_ne_zero fun h => hs p hp (Nat.dvd_of_mod_eq_zero h)
  have hsl : s % p < p := Nat.mod_lt _ (by omega)
  have e : (range p).filter (fun r => ¬ p ∣ r ∧ ¬ p ∣ r + s)
      = ((range p).erase 0).erase (p - s % p) := by
    ext r
    simp only [mem_filter, mem_range, mem_erase]
    have e2 : p ∣ r + s ↔ p ∣ r + s % p := by
      conv_lhs => rw [← Nat.mod_add_div s p, ← add_assoc]
      exact Nat.dvd_add_left (dvd_mul_right _ _)
    rw [e2]
    constructor
    · rintro ⟨hr, h1, h2⟩
      refine ⟨fun h => h2 ?_, fun h => h1 (h ▸ dvd_zero p), hr⟩
      rw [h, Nat.sub_add_cancel hsl.le]
    · rintro ⟨h2, h1, hr⟩
      refine ⟨hr, fun h => h1 (Nat.eq_zero_of_dvd_of_lt h hr), fun ⟨k, hk⟩ => h2 ?_⟩
      have hk1 : k = 1 := by
        have : k < 2 := by
          by_contra hcon
          have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
          omega
        have : k ≠ 0 := by rintro rfl; omega
        omega
      subst hk1
      omega
  have e' : ((range p).filter (fun r => ¬ p ∣ r ∧ ¬ p ∣ r + s)).card = p - 2 := by
    rw [e, card_erase_of_mem, card_erase_of_mem, card_range]
    · omega
    · rw [mem_range]; omega
    · rw [mem_erase, mem_range]; omega
  exact (congrArg card (filter_congr_decidable _ _ _)).trans e'

theorem cop_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    Nat.Coprime (∏ p ∈ S, p) r ↔ ∀ p ∈ S, ¬ p ∣ r := by
  rw [Nat.coprime_prod_left_iff]
  exact forall₂_congr fun p hp => (hS p hp).coprime_iff_not_dvd

theorem phi (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS, prod_insert hpS, Nat.totient_mul, ih hS', Nat.totient_prime hp]
    exact Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr fun h => hpS (h ▸ hq)

theorem cntphi (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, ¬ p ∣ r)).card
      = Nat.totient (∏ p ∈ S, p) := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  refine filter_congr fun r _ => ?_
  rw [cop_iff S hS]

theorem D_mul (S : Finset ℕ) (hS3 : ∀ p ∈ S, 3 ≤ p) (hS : ∀ p ∈ S, p.Prime) :
    D S * (Nat.totient (∏ p ∈ S, p) : ℝ) = ((∏ p ∈ S, (p - 2) : ℕ) : ℝ) := by
  rw [phi S hS, D]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have := hS3 p hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast this
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  exact div_mul_cancel₀ _ (by linarith)

theorem D_pos (S : Finset ℕ) (hS3 : ∀ p ∈ S, 3 ≤ p) : 0 < D S := by
  refine prod_pos fun p hp => ?_
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hS3 p hp
  exact div_pos (by linarith) (by linarith)

/-- Some shift keeps at least the average share of `Q`. -/
theorem average (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hS3 : ∀ p ∈ S, 3 ≤ p) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∀ p ∈ S, ¬ p ∣ q) :
    ∃ s < ∏ p ∈ S, p, (∀ p ∈ S, ¬ p ∣ s) ∧
      D S * Q.card ≤ ((Q.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + s)).card : ℝ) := by
  set W := ∏ p ∈ S, p with hW
  have hWpos : 0 < W := prod_pos fun p hp => (hS p hp).pos
  set Un := (range W).filter (fun r => ∀ p ∈ S, ¬ p ∣ r) with hUn
  have hUc : Un.card = Nat.totient W := cntphi S hS
  have hphi : 0 < Nat.totient W := Nat.totient_pos.mpr hWpos
  have hne : Un.Nonempty := card_pos.mp (by omega)
  have hsum : ∑ s ∈ Un, (Q.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + s)).card
      = Q.card * ∏ p ∈ S, (p - 2) := by
    simp only [card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun q hq => ?_
    rw [← cnt S hS hS3 q (hQ q hq), ← card_filter, hUn, filter_filter]
    congr 1
    refine filter_congr fun r _ => ?_
    rw [← forall₂_and]
    exact forall₂_congr fun p _ => by rw [add_comm q r]
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (s := Un)
    (f := fun _ => D S * (Q.card : ℝ))
    (g := fun s => ((Q.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + s)).card : ℝ)) hne (by
      rw [sum_const, nsmul_eq_mul, hUc, ← Nat.cast_sum, hsum, Nat.cast_mul, ← D_mul S hS3 hS]
      exact le_of_eq (by ring))
  rw [hUn, mem_filter, mem_range] at hs
  exact ⟨s, hs.1, hs.2, hle⟩

/-- Primes in one class modulo `W`. -/
theorem fiber_le (W : ℕ) (hW : 0 < W) (u h z r : ℕ) (hz : 2 ≤ z) (hzu : z ≤ u) :
    (((Ioc u (u + h)).filter (fun q => q.Prime ∧ q % W = r)).card : ℝ)
      ≤ ((h / W : ℕ) + 1 : ℝ) / ((Nat.totient W : ℝ) / W * Real.log z) + (z : ℝ) ^ 4 := by
  set F := (Ioc u (u + h)).filter (fun q => q.Prime ∧ q % W = r) with hF
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hphi : 0 < Nat.totient W := Nat.totient_pos.mpr hW
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  rcases F.eq_empty_or_nonempty with he | hne
  · rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  set r' := F.min' hne
  have hr' : r' ∈ F := F.min'_mem hne
  have hr'm := mem_filter.mp hr'
  rw [mem_Ioc] at hr'm
  set B := (range (h / W + 1)).filter (fun j => (r' + W * j).Prime ∧ z ≤ r' + W * j)
  have hsub : F ⊆ B.image (fun j => r' + W * j) := by
    intro q hq
    have hmin : r' ≤ q := F.min'_le q hq
    have hqm := mem_filter.mp hq
    rw [mem_Ioc] at hqm
    have hd : W ∣ q - r' := (Nat.modEq_iff_dvd' hmin).mp (hr'm.2.2.trans hqm.2.2.symm)
    have he : r' + W * ((q - r') / W) = q := by rw [Nat.mul_div_cancel' hd]; omega
    refine mem_image.mpr ⟨(q - r') / W, mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [he]; exact ⟨hqm.2.1, by omega⟩
  have hc : (F.card : ℝ) ≤ B.card := by exact_mod_cast (card_le_card hsub).trans card_image_le
  have hs := HilbertDB.BrunTitchmarsh.sifted_count r' W (h / W + 1) z hW hz
  have hG := HilbertDB.BrunTitchmarsh.totient_mul_log_le_selbergG z W (by omega) (by omega)
  have hpos : 0 < (Nat.totient W : ℝ) / W * Real.log z := by positivity
  have hdiv := div_le_div_of_nonneg_left (a := ((h / W : ℕ) + 1 : ℝ)) (by positivity) hpos hG
  push_cast at hs
  linarith

theorem bt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hS3 : ∀ p ∈ S, 3 ≤ p) (s : ℕ)
    (hs : ∀ p ∈ S, ¬ p ∣ s) (hlt : ∀ p ∈ S, ∀ u : ℕ, True) (u h z : ℕ) (hz : 2 ≤ z) (hzu : z ≤ u)
    (hSu : ∀ p ∈ S, p ≤ u) :
    (((Ioc u (u + h)).filter (fun q => q.Prime ∧ ∀ p ∈ S, ¬ p ∣ q + s)).card : ℝ)
      ≤ D S * (h + ∏ p ∈ S, (p : ℝ)) / Real.log z
        + ((∏ p ∈ S, (p - 2) : ℕ) : ℝ) * (z : ℝ) ^ 4 := by
  set W := ∏ p ∈ S, p with hW
  have hWpos : 0 < W := prod_pos fun p hp => (hS p hp).pos
  have hWR : (0 : ℝ) < W := by exact_mod_cast hWpos
  set F := (Ioc u (u + h)).filter (fun q => q.Prime ∧ ∀ p ∈ S, ¬ p ∣ q + s)
  set cl := (range W).filter (fun r => ∀ p ∈ S, ¬ p ∣ r ∧ ¬ p ∣ r + s)
  have hcl : cl.card = ∏ p ∈ S, (p - 2) := cnt S hS hS3 s hs
  have hmap : ∀ q ∈ F, q % W ∈ cl := by
    intro q hq
    obtain ⟨hI, hq1, hq2⟩ := mem_filter.mp hq
    rw [mem_Ioc] at hI
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hWpos), fun p hp => ?_⟩
    have hpW : p ∣ W := dvd_prod_of_mem (fun i : ℕ => i) hp
    have e : q = q % W + W * (q / W) := (Nat.mod_add_div q W).symm
    have hd : p ∣ W * (q / W) := hpW.mul_right _
    constructor
    · intro hc
      have hpq : p ∣ q := by rw [e]; exact dvd_add hc hd
      have := (Nat.prime_dvd_prime_iff_eq (hS p hp) hq1).mp hpq
      have := hSu p hp
      omega
    · intro hc
      apply hq2 p hp
      rw [e, add_right_comm]
      exact dvd_add hc hd
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hphi : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.mpr hWpos
  set M : ℝ := ((h / W : ℕ) + 1 : ℝ) / ((Nat.totient W : ℝ) / W * Real.log z) + (z : ℝ) ^ 4
  have h1 : (F.card : ℝ) ≤ cl.card * M := by
    rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r _ => ?_
    refine le_trans ?_ (fiber_le W hWpos u h z r hz hzu)
    have : F.filter (fun q => q % W = r) ⊆
        (Ioc u (u + h)).filter (fun q => q.Prime ∧ q % W = r) := by
      intro q hq
      rw [mem_filter] at hq ⊢
      have := mem_filter.mp hq.1
      exact ⟨this.1, this.2.1, hq.2⟩
    exact_mod_cast card_le_card this
  refine h1.trans ?_
  rw [hcl]
  have hdm := D_mul S hS3 hS
  rw [← hW] at hdm
  have hD := D_pos S hS3
  have hfl : ((h / W : ℕ) : ℝ) ≤ h / W := Nat.cast_div_le
  have e2 : D S * (h + ∏ p ∈ S, (p : ℝ)) / Real.log z
      = ((∏ p ∈ S, (p - 2) : ℕ) : ℝ) * ((h / W + 1 : ℝ) / ((Nat.totient W : ℝ) / W * Real.log z)) := by
    rw [← hdm, show (∏ p ∈ S, (p : ℝ)) = (W : ℝ) by rw [hW]; push_cast; rfl]
    field_simp
  rw [e2, mul_add]
  gcongr

/-! ### Growth -/

theorem evA (C : ℝ) : ∀ᶠ x : ℕ in atTop,
    C * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) + C ≤ x := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 5) (by norm_num)).bound
    (show 0 < 1 / (2 * (|C| + 1)) by positivity)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h1
  filter_upwards [h2, eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * |C|⌉₊] with x hx hx1 hxC
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hxR
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity)] at hx
  have hC2 : 2 * |C| ≤ x := (Nat.le_ceil _).trans (by exact_mod_cast hxC)
  have hp : (x : ℝ) ^ (4 / 5 : ℝ) * (x : ℝ) ^ (1 / 5 : ℝ) = x := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hm : (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x ≤ 1 / (2 * (|C| + 1)) * x := by
    calc _ ≤ (x : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * (|C| + 1)) * (x : ℝ) ^ (1 / 5 : ℝ)) := by gcongr
      _ = 1 / (2 * (|C| + 1)) * ((x : ℝ) ^ (4 / 5 : ℝ) * (x : ℝ) ^ (1 / 5 : ℝ)) := by ring
      _ = _ := by rw [hp]
  have hnn : 0 ≤ (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x := by positivity
  have hle := le_abs_self C
  have hA := abs_nonneg C
  have h3 : C * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) ≤ x / 2 := by
    calc _ ≤ (|C| + 1) * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) := by gcongr; linarith
      _ ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * x) := by gcongr
      _ = x / 2 := by field_simp
  linarith

theorem bt_ev (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hS3 : ∀ p ∈ S, 3 ≤ p) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, (∀ p ∈ S, ¬ p ∣ s) → ∀ u h : ℕ, x ≤ u → η * x ≤ h →
      (((Ioc u (u + h)).filter (fun q => q.Prime ∧ ∀ p ∈ S, ¬ p ∣ q + s)).card : ℝ)
        ≤ 6 * D S * h / Real.log x := by
  have hD := D_pos S hS3
  set N : ℝ := ((∏ p ∈ S, (p - 2) : ℕ) : ℝ)
  set W : ℝ := ∏ p ∈ S, (p : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hW : 0 ≤ W := prod_nonneg fun p _ => Nat.cast_nonneg p
  filter_upwards [evA ((5 * D S * W + 16 * N) / (D S * η)), eventually_ge_atTop 2,
    eventually_ge_atTop (S.sup id)] with x hx hx2 hxS s hs u h hu hh
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hxR1 : (1 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hxR1
  set v := (x : ℝ) ^ (1 / 5 : ℝ) with hv
  have hv1 : 1 < v := Real.one_lt_rpow hxR1 (by norm_num)
  have hvx : v ≤ x := by
    conv_rhs => rw [← Real.rpow_one (x : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hxR1.le (by norm_num)
  set z := ⌈v⌉₊ with hz
  have hz2 : 2 ≤ z := Nat.lt_ceil.mpr (by exact_mod_cast hv1)
  have hzx : z ≤ x := Nat.ceil_le.mpr hvx
  have hzle : (z : ℝ) ≤ 2 * v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ v by linarith); linarith
  have hlz : Real.log x / 5 ≤ Real.log z := by
    have h1 : Real.log v = Real.log x / 5 := by rw [hv, Real.log_rpow (by linarith)]; ring
    rw [← h1]
    exact Real.log_le_log (by linarith) (Nat.le_ceil v)
  have hv4 : v ^ 4 = (x : ℝ) ^ (4 / 5 : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hz4 : (z : ℝ) ^ 4 ≤ 16 * (x : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← hv4]
    calc (z : ℝ) ^ 4 ≤ (2 * v) ^ 4 := pow_le_pow_left₀ (by positivity) hzle 4
      _ = _ := by ring
  have key := bt S hS hS3 s hs (fun _ _ _ => trivial) u h z hz2 (hzx.trans hu)
    (fun p hp => (le_sup (f := id) hp).trans (hxS.trans hu))
  refine key.trans ?_
  have hA : D S * (h + W) / Real.log z ≤ D S * (h + W) * 5 / Real.log x := by
    rw [div_le_div_iff₀ (by linarith) hlog]
    have : 0 ≤ D S * (h + W) := by positivity
    nlinarith
  have hB : N * (z : ℝ) ^ 4 ≤ N * (16 * (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) / Real.log x := by
    rw [le_div_iff₀ hlog, mul_assoc]
    gcongr
  have hx' : (5 * D S * W + 16 * N) * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x)
      + (5 * D S * W + 16 * N) ≤ D S * (η * x) := by
    have hpos : 0 < D S * η := by positivity
    have := mul_le_mul_of_nonneg_left hx hpos.le
    calc _ = D S * η * ((5 * D S * W + 16 * N) / (D S * η) * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x)
        + (5 * D S * W + 16 * N) / (D S * η)) := by field_simp
      _ ≤ _ := by linarith
  have hh' : D S * (η * x) ≤ D S * h := by gcongr
  have hfin : D S * (h + W) * 5 + N * (16 * (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) ≤ 6 * D S * h := by
    have t0 : 0 ≤ (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x := by positivity
    have t1 : 0 ≤ 5 * D S * W * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) := by positivity
    nlinarith
  calc _ ≤ D S * (h + W) * 5 / Real.log x
        + N * (16 * (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x) / Real.log x := add_le_add hA hB
    _ ≤ _ := by rw [← add_div]; gcongr

/-! ### Chebyshev bounds -/

theorem cheb (R : ℕ) (hR : 20 ≤ R) : ∀ᶠ x : ℕ in atTop,
    (R : ℝ) * x / (8 * Real.log x) ≤ (Nat.primeCounting (R * x) : ℝ) - Nat.primeCounting x := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [h1, evA 100, eventually_ge_atTop (R + 1), eventually_ge_atTop 3] with x hx hA hxR hx3
  have hx3R : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hRR : (20 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Nat.floor_natCast] at hx
  have hp1 : (1 : ℝ) ≤ (x : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlx : 100 * Real.log x ≤ x := by nlinarith
  have hyx : R * x + 1 ≤ x ^ 2 := by nlinarith
  have hyR : ((R * x : ℕ) : ℝ) + 1 ≤ (x : ℝ) ^ 2 := by exact_mod_cast hyx
  have hy20 : (60 : ℝ) ≤ ((R * x : ℕ) : ℝ) := by push_cast; nlinarith
  have hly1 : Real.log (((R * x : ℕ) : ℝ) + 1) ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith) hyR
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hly : Real.log ((R * x : ℕ) : ℝ) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by linarith)).trans hly1
  have hly0 : 0 < Real.log ((R * x : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge (R * x)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlow : (R : ℝ) * x / (4 * Real.log x) ≤ Nat.primeCounting (R * x) := by
    refine le_trans ?_ hpi
    rw [div_le_div_iff₀ (by positivity) hly0]
    have hyc : ((R * x : ℕ) : ℝ) = R * x := by push_cast; ring
    have hnum : (R : ℝ) * x / 2 ≤ ((R * x : ℕ) : ℝ) * Real.log 2 - Real.log (((R * x : ℕ) : ℝ) + 1) := by
      have hl1' : Real.log ((R : ℝ) * x + 1) ≤ 2 * Real.log x := by
        have := hly1; push_cast at this; exact this
      rw [hyc]
      have hRx : (0 : ℝ) ≤ R * x := by positivity
      have := mul_le_mul_of_nonneg_left hl2.le hRx
      nlinarith
    have hpos : 0 ≤ (R : ℝ) * x := by positivity
    nlinarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hup : (Nat.primeCounting x : ℝ) ≤ 2.4 * x / Real.log x := by
    refine hx.trans ?_
    gcongr
    rw [hl4]; linarith
  have e : (R : ℝ) * x / (4 * Real.log x) - 2.4 * x / Real.log x - R * x / (8 * Real.log x)
      = x * (R / 8 - 2.4) / Real.log x := by field_simp; ring
  have : 0 ≤ x * ((R : ℝ) / 8 - 2.4) / Real.log x := by
    apply div_nonneg _ hlog.le
    apply mul_nonneg (by linarith)
    linarith
  linarith

theorem prod_large (R : ℕ) (hR : 1 ≤ R) : ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, B ≤ x →
    R * x ≤ ((x.primesLE).erase B).prod id := by
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hRR
  filter_upwards [evA (20 + 2 * Real.log R), eventually_ge_atTop 3] with x hA hx3 B hB
  have hx3R : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hp1 : (1 : ℝ) ≤ (x : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hsq : √(x : ℝ) ≤ (x : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hth := Chebyshev.theta_ge x
  have hl1 : Real.log ((x : ℝ) + 1) ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith) (show (x : ℝ) + 1 ≤ (x : ℝ) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hl2 := Real.log_two_gt_d9
  have ht1 : √(x : ℝ) * Real.log x ≤ (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x := by gcongr
  have ht2 : Real.log x ≤ (x : ℝ) ^ (4 / 5 : ℝ) * Real.log x := by nlinarith
  have hbig : Real.log (R * x ^ 2 : ℝ) ≤ Chebyshev.theta x := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hprim : Chebyshev.theta x = Real.log ((x.primesLE).prod id : ℕ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]; rfl
  have hPpos : 0 < (x.primesLE).prod id :=
    prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  rw [hprim, Real.log_le_log_iff (by positivity) (by exact_mod_cast hPpos)] at hbig
  have hbN : R * x ^ 2 ≤ (x.primesLE).prod id := by exact_mod_cast hbig
  have hmul : (x.primesLE).prod id ≤ x * ((x.primesLE).erase B).prod id := by
    by_cases hBm : B ∈ x.primesLE
    · rw [← mul_prod_erase _ _ hBm]
      exact Nat.mul_le_mul_right _ hB
    · rw [erase_eq_of_notMem hBm]
      exact Nat.le_mul_of_pos_left _ (by omega)
  have : x * (R * x) ≤ x * ((x.primesLE).erase B).prod id := by
    calc x * (R * x) = R * x ^ 2 := by ring
      _ ≤ _ := hbN.trans hmul
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-! ### Choice of the last small prime -/

theorem exists_small (R : ℕ) (hR : 2 ≤ R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n, D ((Ioc R n).filter Nat.Prime) ≤ δ := by
  by_contra! hcon
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (∑ i ∈ range (R + 1),
    Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i) + (-Real.log δ)) ?_ ?_
  · intro n; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  intro n
  set f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  have hsub : range n ⊆ range (R + 1) ∪ Ioc R n := by
    intro i hi
    simp only [mem_union, mem_range, mem_Ioc] at hi ⊢
    omega
  have h1 : ∑ i ∈ range n, f i ≤ ∑ i ∈ range (R + 1), f i + ∑ i ∈ Ioc R n, f i := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hf0 i).trans ?_
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf0 i)
  have h2 : ∑ i ∈ Ioc R n, f i = ∑ i ∈ (Ioc R n).filter Nat.Prime, (1 : ℝ) / i := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [hf, Set.indicator_apply]
  have hS3 : ∀ p ∈ (Ioc R n).filter Nat.Prime, 3 ≤ p := fun p hp => by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
  have h3 : D ((Ioc R n).filter Nat.Prime) ≤
      Real.exp (-∑ i ∈ (Ioc R n).filter Nat.Prime, (1 : ℝ) / i) := by
    rw [← sum_neg_distrib, Real.exp_sum, D]
    refine prod_le_prod ?_ ?_
    · intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hS3 p hp
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hS3 p hp
      have hexp := Real.add_one_le_exp (-(1 / (p : ℝ)))
      refine le_trans ?_ hexp
      rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) / p * p = 1 := by field_simp
      nlinarith
  have h4 : Real.log δ ≤ -∑ i ∈ (Ioc R n).filter Nat.Prime, (1 : ℝ) / i :=
    (Real.log_le_iff_le_exp hδ).mpr ((hcon n).le.trans h3)
  linarith

theorem choose_S (R : ℕ) (hR : 2 ≤ R) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n, δ / 2 ≤ D ((Ioc R n).filter Nat.Prime) ∧ D ((Ioc R n).filter Nat.Prime) ≤ δ := by
  have hex := exists_small R hR δ hδ
  set n := Nat.find hex with hn
  refine ⟨n, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp [D]; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlt : δ < D ((Ioc R k).filter Nat.Prime) := by
    have := Nat.find_min hex (m := k) (by omega)
    linarith [not_le.mp this]
  rw [hk]
  by_cases hc : R ≤ k ∧ (k + 1).Prime
  · have e : (Ioc R (k + 1)).filter Nat.Prime = insert (k + 1) ((Ioc R k).filter Nat.Prime) := by
      ext i
      simp only [mem_filter, mem_Ioc, mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases h : i = k + 1
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
        · subst h; exact ⟨⟨by omega, le_rfl⟩, hc.2⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩
    rw [Nat.succ_eq_add_one, e, D, prod_insert (by simp)]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hR.trans hc.1
    have hfac : (1 : ℝ) / 2 ≤ (((k + 1 : ℕ) : ℝ) - 2) / (((k + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    calc δ / 2 = 1 / 2 * δ := by ring
      _ ≤ _ := mul_le_mul hfac hlt.le hδ.le (le_trans (by norm_num) hfac)
  · have e : (Ioc R (k + 1)).filter Nat.Prime = (Ioc R k).filter Nat.Prime := by
      ext i
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        by_contra hcon
        have : i = k + 1 := by omega
        subst this
        exact hc ⟨by omega, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
    rw [Nat.succ_eq_add_one, e]
    linarith

/-! ### Numbers composed of few primes -/

theorem smooth_le (F : Finset ℕ) (Y : ℕ) :
    ((((Ioc 0 Y).filter (fun a => a.primeFactors ⊆ F)).card : ℕ) : ℝ)
      ≤ 2 ^ F.card * (√(Y : ℝ) + 1) := by
  have hsub : (Ioc 0 Y).filter (fun a => a.primeFactors ⊆ F) ⊆
      (F.powerset ×ˢ range (Nat.sqrt Y + 1)).image (fun t : Finset ℕ × ℕ => t.2 ^ 2 * t.1.prod id) := by
    intro a ha
    obtain ⟨haI, haF⟩ := mem_filter.mp ha
    rw [mem_Ioc] at haI
    obtain ⟨l, m, h1, h2⟩ := Nat.sq_mul_squarefree a
    have hl : l ∣ a := Dvd.intro_left _ h1
    refine mem_image.mpr ⟨(l.primeFactors, m), ?_, ?_⟩
    · rw [mem_product, mem_powerset, mem_range, Nat.lt_succ_iff, Nat.le_sqrt']
      refine ⟨(Nat.primeFactors_mono hl (by omega)).trans haF, ?_⟩
      exact (Nat.le_of_dvd haI.1 (Dvd.intro _ h1)).trans haI.2
    · change m ^ 2 * ∏ p ∈ l.primeFactors, p = a
      rw [Nat.prod_primeFactors_of_squarefree h2, h1]
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_product, card_powerset, card_range] at hc
  have hcR : ((((Ioc 0 Y).filter (fun a => a.primeFactors ⊆ F)).card : ℕ) : ℝ)
      ≤ 2 ^ F.card * ((Nat.sqrt Y : ℝ) + 1) := by exact_mod_cast hc
  refine hcR.trans ?_
  gcongr
  exact Real.nat_sqrt_le_real_sqrt

theorem smooth_ev (k R : ℕ) (hR : 1 ≤ R) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x : ℕ in atTop,
    (2 : ℝ) ^ k * (√((R * x : ℕ) : ℝ) + 1) ≤ δ * x / Real.log x := by
  filter_upwards [evA (2 ^ k * (R + 1) / δ), eventually_ge_atTop 3] with x hA hx3
  have hx3R : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hp1 : (1 : ℝ) ≤ (x : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hsq : √(x : ℝ) ≤ (x : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsR : √(R : ℝ) ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : √((R * x : ℕ) : ℝ) + 1 ≤ (R + 1) * (x : ℝ) ^ (4 / 5 : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by linarith)]
    have := mul_le_mul hsR hsq (Real.sqrt_nonneg _) (by linarith)
    linarith
  rw [le_div_iff₀ hlog]
  have hnn : 0 ≤ 2 ^ k * ((R : ℝ) + 1) / δ := by positivity
  calc (2 : ℝ) ^ k * (√((R * x : ℕ) : ℝ) + 1) * Real.log x
      ≤ 2 ^ k * ((R + 1) * (x : ℝ) ^ (4 / 5 : ℝ)) * Real.log x := by gcongr
    _ = δ * (2 ^ k * (R + 1) / δ * ((x : ℝ) ^ (4 / 5 : ℝ) * Real.log x)) := by field_simp
    _ ≤ δ * x := by gcongr; linarith

end E968S
end

section
open Finset Filter

namespace E968S

theorem card_primes_Ioc (x y : ℕ) (h : x ≤ y) :
    ((Ioc x y).filter Nat.Prime).card = Nat.primeCounting y - Nat.primeCounting x := by
  have e : (Ioc x y).filter Nat.Prime = Nat.primesLE y \ Nat.primesLE x := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun h4 => by omega⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨by by_contra hc; exact h4 ⟨by omega, h3⟩, h2⟩, h3⟩
  have hsub : Nat.primesLE x ⊆ Nat.primesLE y := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans h, hp.2⟩
  rw [e, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

end E968S
end

section
open scoped Classical
open Finset Filter

namespace E968S

/-- The pair count is at most the size times the largest window count. -/
theorem pairs_le (T : Finset ℕ) (d M : ℝ)
    (hM : ∀ a ∈ T, ((T.filter (fun q => a < q ∧ (q : ℝ) - a < d)).card : ℝ) ≤ M) :
    ((T.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < d)).card : ℝ) ≤ M * T.card := by
  set Pr := T.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < d)
  have hmaps : ∀ p ∈ Pr, p.1 ∈ T := fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  have hfib : ∀ a ∈ T, (Pr.filter (fun p => p.1 = a)).card ≤ ⌊M⌋₊ := by
    intro a ha
    apply Nat.le_floor
    refine le_trans ?_ (hM a ha)
    have : Pr.filter (fun p => p.1 = a) ⊆
        (T.filter (fun q => a < q ∧ (q : ℝ) - a < d)).image (fun q => (a, q)) := by
      intro p hp
      obtain ⟨hp1, hpa⟩ := mem_filter.mp hp
      obtain ⟨hpo, hlt, hd⟩ := mem_filter.mp hp1
      refine mem_image.mpr ⟨p.2, mem_filter.mpr ⟨(mem_offDiag.mp hpo).2.1, ?_, ?_⟩, ?_⟩
      · rw [← hpa]; exact hlt
      · rw [← hpa]; exact hd
      · rw [← hpa]
    exact_mod_cast (card_le_card this).trans card_image_le
  have h := card_le_mul_card_image_of_maps_to hmaps ⌊M⌋₊ hfib
  rcases T.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · subst he; simp [Pr]
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM a ha)
  calc (Pr.card : ℝ) ≤ ((⌊M⌋₊ * T.card : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ M * T.card := by push_cast; gcongr; exact Nat.floor_le hM0

end E968S
end

section
open scoped Classical
open Finset Filter E968S

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R1.H1 := by
  intro b hb
  refine ⟨1 / 16, 91, by norm_num, by norm_num, ?_⟩
  intro A hA ε hε R hR
  set R0 : ℕ := ⌈max R A⌉₊ + 20 with hR0
  have hceil : max R A ≤ (⌈max R A⌉₊ : ℝ) := Nat.le_ceil _
  have hR0c : (R0 : ℝ) = (⌈max R A⌉₊ : ℝ) + 20 := by rw [hR0]; push_cast; ring
  have hR0R : R ≤ R0 := by have := le_max_left R A; linarith
  have hR0A : A ≤ R0 := by have := le_max_right R A; linarith
  have hR020 : 20 ≤ R0 := by omega
  have hR0r : (20 : ℝ) ≤ R0 := by exact_mod_cast hR020
  set δ : ℝ := A / R0 with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ ≤ 1 := (div_le_one (by linarith)).mpr hR0A
  obtain ⟨n0, hD1, hD2⟩ := choose_S R0 (by omega) δ hδ0 hδ1
  set S := (Ioc R0 n0).filter Nat.Prime with hSdef
  have hSm : ∀ p ∈ S, p.Prime ∧ R0 < p ∧ p ≤ n0 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact ⟨h2, (mem_Ioc.mp h1).1, (mem_Ioc.mp h1).2⟩
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (hSm p hp).1
  have hS3 : ∀ p ∈ S, 3 ≤ p := fun p hp => by have := (hSm p hp).2.1; omega
  set η : ℝ := min ε 1 with hηdef
  have hη : 0 < η := lt_min hε one_pos
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  have hDpos := D_pos S hS3
  have hlogev : ∀ᶠ x : ℕ in atTop, ((n0 + R0 : ℕ) : ℝ) < b * Real.log x :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb).eventually_gt_atTop _
  filter_upwards [bt_ev S hS hS3 η hη, cheb R0 hR020, prod_large R0 (by omega),
    smooth_ev (S.card + 1) R0 (by omega) η hη, eventually_ge_atTop (n0 + R0 + 3),
    eventually_ge_atTop ⌈1 / ε⌉₊, hlogev] with x hbt hch hpl hsm hx hxε hxb
  intro B hB
  intro P w
  have hxR : ((n0 + R0 + 3 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
  push_cast at hxR
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have hx3R : (3 : ℝ) ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hεx : 1 ≤ ε * x := by
    have h1 : 1 / ε ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hxε)
    rw [div_le_iff₀ hε] at h1; linarith
  have hBx : B ≤ x := by
    rcases hB with h | ⟨_, _, h⟩
    · omega
    · exact h
  have hBne : ∀ p, p.Prime → p ≤ n0 + R0 → p ≠ B := by
    rintro p hp hpl rfl
    rcases hB with h | ⟨_, h2, _⟩
    · exact hp.one_lt.ne' h
    · have : ((p : ℕ) : ℝ) ≤ ((n0 + R0 : ℕ) : ℝ) := by exact_mod_cast hpl
      linarith
  set E := x.primesLE.erase B with hE
  have hP : P = E.prod id := rfl
  have hEm : ∀ p ∈ E, p.Prime ∧ p ≤ x := fun p hp => by
    have := Nat.mem_primesLE.mp (mem_of_mem_erase hp); exact ⟨this.2, this.1⟩
  have hSE : S ⊆ E := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hSm p hp
    exact mem_erase.mpr ⟨hBne p h1 (by omega), Nat.mem_primesLE.mpr ⟨by omega, h1⟩⟩
  set W := ∏ p ∈ S, p with hW
  set V := (E \ S).prod id with hV
  have hPWV : P = W * V := by
    rw [hP, ← prod_sdiff hSE, mul_comm]; rfl
  have hWpos : 0 < W := prod_pos fun p hp => (hS p hp).pos
  have hVpos : 0 < V := prod_pos fun p hp => (hEm p (mem_sdiff.mp hp).1).1.pos
  have hcop : Nat.Coprime W V := by
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hqE, hqS⟩ := mem_sdiff.mp hq
    exact (Nat.coprime_primes (hS p hp) (hEm q hqE).1).mpr fun h => hqS (h ▸ hp)
  set Q := (Ioc x (R0 * x)).filter Nat.Prime with hQdef
  have hQ : ∀ q ∈ Q, ∀ p ∈ S, ¬ p ∣ q := by
    intro q hq p hp hd
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    have := (Nat.prime_dvd_prime_iff_eq (hS p hp) h2).mp hd
    have := (hSm p hp).2.2
    have := (mem_Ioc.mp h1).1
    omega
  obtain ⟨s, hsW, hs, havg⟩ := average S hS hS3 Q hQ
  set c := Nat.chineseRemainder hcop s 0 with hc
  have hm1 : (c : ℕ) ≡ s [MOD W] := c.prop.1
  have hm2 : (c : ℕ) ≡ 0 [MOD V] := c.prop.2
  have hcP : (c : ℕ) < P := by
    rw [hPWV]; exact Nat.chineseRemainder_lt_mul hcop s 0 hWpos.ne' hVpos.ne'
  have hdvdS : ∀ p ∈ S, ∀ a : ℕ, p ∣ (c : ℕ) + a ↔ p ∣ a + s := by
    intro p hp a
    have hpW : p ∣ W := dvd_prod_of_mem (fun i : ℕ => i) hp
    have h := (hm1.of_dvd hpW).add_right a
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h, add_comm s a]
  have hdvdV : ∀ p ∈ E \ S, ∀ a : ℕ, p ∣ (c : ℕ) + a ↔ p ∣ a := by
    intro p hp a
    have hpV : p ∣ V := dvd_prod_of_mem id hp
    have h := (hm2.of_dvd hpV).add_right a
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h, zero_add]
  have hcopiff : ∀ a : ℕ, ((c : ℕ) + a).Coprime P ↔ ∀ p ∈ E, ¬ p ∣ (c : ℕ) + a := by
    intro a
    rw [hP, Nat.coprime_prod_right_iff]
    exact forall₂_congr fun p hp => Nat.coprime_comm.trans ((hEm p hp).1.coprime_iff_not_dvd)
  refine ⟨c, R0 * x, hcP, by nlinarith, ?_, ?_, ?_⟩
  · rw [show R0 * x = R0 * x from rfl]; exact hpl B hBx
  · push_cast; exact mul_le_mul_of_nonneg_right hR0R (Nat.cast_nonneg x)
  intro T
  have hTmem : ∀ a, a ∈ T ↔ (x < a ∧ a ≤ R0 * x) ∧ ∀ p ∈ E, ¬ p ∣ (c : ℕ) + a := by
    intro a
    change a ∈ (Ioc x (R0 * x)).filter (fun a => ((c : ℕ) + a).Coprime P) ↔ _
    rw [mem_filter, mem_Ioc, hcopiff]
  have hgoodT : ∀ q ∈ Q, (∀ p ∈ S, ¬ p ∣ q + s) → q ∈ T := by
    intro q hq hgood
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    rw [mem_Ioc] at h1
    rw [hTmem]
    refine ⟨h1, fun p hp hd => ?_⟩
    by_cases hpS : p ∈ S
    · exact hgood p hpS ((hdvdS p hpS q).mp hd)
    · have hd' := (hdvdV p (mem_sdiff.mpr ⟨hp, hpS⟩) q).mp hd
      have := (Nat.prime_dvd_prime_iff_eq (hEm p hp).1 h2).mp hd'
      have := (hEm p hp).2
      omega
  set Sm := (Ioc 0 (R0 * x)).filter (fun a => a.primeFactors ⊆ insert B S) with hSmdef
  have hsplit : ∀ a ∈ T, (a.Prime ∧ ∀ p ∈ S, ¬ p ∣ a + s) ∨ a ∈ Sm := by
    intro a ha
    rw [hTmem] at ha
    obtain ⟨⟨hxa, hay⟩, hcE⟩ := ha
    have hA1 : ∀ p ∈ S, ¬ p ∣ a + s := fun p hp h => hcE p (hSE hp) ((hdvdS p hp a).mpr h)
    have hA2 : ∀ p ∈ E \ S, ¬ p ∣ a := fun p hp h =>
      hcE p (mem_sdiff.mp hp).1 ((hdvdV p hp a).mpr h)
    by_cases hpa : a.Prime
    · exact Or.inl ⟨hpa, hA1⟩
    right
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hay⟩, ?_⟩
    intro q hq
    obtain ⟨hqp, hqa, -⟩ := Nat.mem_primeFactors.mp hq
    by_contra hqn
    rw [mem_insert, not_or] at hqn
    by_cases hqx : q ≤ x
    · exact hA2 q (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hqn.1, Nat.mem_primesLE.mpr ⟨hqx, hqp⟩⟩, hqn.2⟩) hqa
    · obtain ⟨k, hk⟩ := hqa
      have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; exact hpa (hk ▸ hqp)
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hkR : k < R0 := by
        by_contra hcon
        have : q * R0 ≤ q * k := Nat.mul_le_mul_left q (by omega)
        have : x * R0 < q * R0 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        rw [mul_comm R0 x] at hay
        omega
      have hmp := Nat.minFac_prime hk1
      have hml := Nat.minFac_le (Nat.pos_of_ne_zero hk0)
      have hmd : k.minFac ∣ a := hk ▸ (Nat.minFac_dvd k).mul_left q
      refine hA2 k.minFac (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hBne _ hmp (by omega),
        Nat.mem_primesLE.mpr ⟨by omega, hmp⟩⟩, fun h => ?_⟩) hmd
      have := (hSm _ h).2.1
      omega
  set K : ℝ := (x : ℝ) / Real.log x with hK
  have hKpos : 0 < K := div_pos (by linarith) hlog
  have hKw : K * w = 1 := by
    change (x : ℝ) / Real.log x * (Real.log x / x) = 1
    field_simp
  have hwpos : 0 < w := div_pos hlog (by linarith)
  have hSmc : (Sm.card : ℝ) ≤ η * K := by
    have h1 := smooth_le (insert B S) (R0 * x)
    have h2 : (2 : ℝ) ^ (insert B S).card ≤ 2 ^ (S.card + 1) :=
      pow_le_pow_right₀ (by norm_num) (card_insert_le _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ √((R0 * x : ℕ) : ℝ) + 1 by positivity)
    have := hsm
    rw [hK, ← mul_div_assoc]
    exact h1.trans (h3.trans hsm)
  have hwin : ∀ u h : ℕ, x ≤ u → η * x ≤ h →
      ((T.filter (fun q => u < q ∧ q ≤ u + h)).card : ℝ) ≤ 6 * D S * h / Real.log x + η * K := by
    intro u h hu hh
    have hsub : T.filter (fun q => u < q ∧ q ≤ u + h) ⊆
        (Ioc u (u + h)).filter (fun q => q.Prime ∧ ∀ p ∈ S, ¬ p ∣ q + s) ∪ Sm := by
      intro q hq
      obtain ⟨hqT, hq1, hq2⟩ := mem_filter.mp hq
      rcases hsplit q hqT with h1 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq1, hq2⟩, h1⟩)
      · exact mem_union_right _ h1
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc' : ((T.filter (fun q => u < q ∧ q ≤ u + h)).card : ℝ) ≤
        (((Ioc u (u + h)).filter (fun q => q.Prime ∧ ∀ p ∈ S, ¬ p ∣ q + s)).card : ℝ)
          + Sm.card := by exact_mod_cast hc
    have := hbt s hs u h hu hh
    linarith
  -- lower bound
  have hQc : (Q.card : ℝ) = (Nat.primeCounting (R0 * x) : ℝ) - Nat.primeCounting x := by
    rw [hQdef, card_primes_Ioc x (R0 * x) (by nlinarith),
      Nat.cast_sub (Nat.monotone_primeCounting (by nlinarith))]
  have hTlow : D S * Q.card ≤ T.card := by
    refine havg.trans ?_
    exact_mod_cast card_le_card fun q hq => hgoodT q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have hDl : A / (2 * R0) ≤ D S := by
    have : A / (2 * R0) = δ / 2 := by rw [hδ]; field_simp
    linarith
  have hDu : D S * R0 ≤ A := by
    have := mul_le_mul_of_nonneg_right hD2 (show (0 : ℝ) ≤ R0 by linarith)
    rwa [hδ, div_mul_cancel₀ _ (by linarith)] at this
  have hR0K : (R0 : ℝ) * x / (8 * Real.log x) = R0 / 8 * K := by rw [hK]; field_simp
  rw [hR0K, ← hQc] at hch
  have hTge : A / 16 * K ≤ T.card := by
    refine le_trans ?_ hTlow
    calc A / 16 * K = A / (2 * R0) * (R0 / 8 * K) := by field_simp; ring
      _ ≤ D S * Q.card := by gcongr
  -- upper bound
  have hTeq : T.filter (fun q => x < q ∧ q ≤ x + (R0 * x - x)) = T := by
    refine filter_true_of_mem fun q hq => ?_
    have := (hTmem q).mp hq
    omega
  have hTup : (T.card : ℝ) ≤ 7 * A * K := by
    have hh : ((R0 * x - x : ℕ) : ℝ) = R0 * x - x := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    have h1 := hwin x (R0 * x - x) le_rfl (by rw [hh]; nlinarith)
    rw [hTeq, hh] at h1
    have h2 : 6 * D S * ((R0 : ℝ) * x - x) / Real.log x ≤ 6 * A * K := by
      rw [hK, mul_div_assoc', div_le_div_iff_of_pos_right hlog]
      have : D S * ((R0 : ℝ) * x - x) ≤ D S * R0 * x := by nlinarith
      nlinarith
    nlinarith
  -- pairs
  set hh : ℕ := ⌈ε * ((R0 * x : ℕ) : ℝ)⌉₊ with hhdef
  have hy : ((R0 * x : ℕ) : ℝ) = R0 * x := by push_cast; ring
  have hhge : ε * ((R0 * x : ℕ) : ℝ) ≤ hh := Nat.le_ceil _
  have hhle : (hh : ℝ) ≤ 2 * (ε * R0 * x) := by
    have hc1 : (hh : ℝ) < ε * ((R0 * x : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ ε * ((R0 * x : ℕ) : ℝ) by positivity)
    rw [hy] at hc1
    have hc2 : 1 ≤ ε * R0 * x := by
      have : ε * x ≤ ε * R0 * x := by
        have : (x : ℝ) ≤ R0 * x := by nlinarith
        nlinarith
      linarith
    have hc3 : ε * (R0 * x) = ε * R0 * x := by ring
    rw [hc3] at hc1
    linarith
  have hM : ∀ a ∈ T, ((T.filter (fun q => a < q ∧ (q : ℝ) - a < ε * ((R0 * x : ℕ) : ℝ))).card : ℝ)
      ≤ 13 * A * ε * K := by
    intro a ha
    have hxa := ((hTmem a).mp ha).1.1
    have hsub : T.filter (fun q => a < q ∧ (q : ℝ) - a < ε * ((R0 * x : ℕ) : ℝ)) ⊆
        T.filter (fun q => a < q ∧ q ≤ a + hh) := by
      intro q hq
      obtain ⟨hqT, hq1, hq2⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hqT, hq1, ?_⟩
      have : (q : ℝ) ≤ a + hh := by linarith
      exact_mod_cast this
    have h1 := hwin a hh hxa.le (by
      rw [hy] at hhge
      have : η * x ≤ ε * (R0 * x) := by
        have : (x : ℝ) ≤ R0 * x := by nlinarith
        have := mul_le_mul hηε this (by positivity) hε.le
        linarith
      linarith)
    have h2 : 6 * D S * (hh : ℝ) / Real.log x ≤ 12 * A * ε * K := by
      rw [hK, mul_div_assoc', div_le_div_iff_of_pos_right hlog]
      have : D S * hh ≤ D S * (2 * (ε * R0 * x)) := by gcongr
      have : D S * R0 * (ε * x) ≤ A * (ε * x) := by gcongr
      nlinarith
    have h3 : η * K ≤ ε * K := by gcongr
    have hc : ((T.filter (fun q => a < q ∧ (q : ℝ) - a < ε * ((R0 * x : ℕ) : ℝ))).card : ℝ)
        ≤ (T.filter (fun q => a < q ∧ q ≤ a + hh)).card := by exact_mod_cast card_le_card hsub
    have : ε * K ≤ A * ε * K := by
      have : 0 ≤ ε * K := by positivity
      nlinarith
    linarith
  have hpairs := pairs_le T (ε * ((R0 * x : ℕ) : ℝ)) (13 * A * ε * K) hM
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hTge hwpos.le
    calc 1 / 16 * A = A / 16 * (K * w) := by rw [hKw]; ring
      _ ≤ _ := by rw [← mul_assoc]; exact this
  · have := mul_le_mul_of_nonneg_right hTup hwpos.le
    calc (T.card : ℝ) * w ≤ 7 * A * K * w := this
      _ = 7 * A := by rw [mul_assoc, hKw, mul_one]
      _ ≤ 91 * A := by linarith
  · have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hpairs (sq_nonneg w)
    have h2 : 13 * A * ε * K * T.card * w ^ 2 = 13 * A * ε * (K * w) * (T.card * w) := by ring
    have h3 : (T.card : ℝ) * w ≤ 7 * A := by
      have := mul_le_mul_of_nonneg_right hTup hwpos.le
      calc (T.card : ℝ) * w ≤ 7 * A * K * w := this
        _ = 7 * A := by rw [mul_assoc, hKw, mul_one]
    rw [h2, hKw, mul_one] at h1
    have h4 : 13 * A * ε * ((T.card : ℝ) * w) ≤ 13 * A * ε * (7 * A) := by
      gcongr
    exact h1.trans (h4.trans (le_of_eq (by ring)))
end

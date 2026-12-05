import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
# Modularity of the sextic twists y^2 = x^3 + b, b rational (complex multiplication by the Eisenstein integers)

This file reuses our own proof of the sibling statement weakBSD.R1.H3.R1.H2.R2.H2.R4.H1 (integer B,
prime power coefficients); everything up to `ESextic.main` is copied from it with the namespaces renamed.
The namespace `ESexticRat` at the end follows our proof of the quartic case
weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H3: the L-function is multiplicative (Mathlib's
`isMultiplicative_eulerProduct`), so all coefficients agree, and b = p / q is replaced by the integer
p q^5 through the change of variables u = 1 / q.

A direct elementary proof (Hecke, Deuring): the cusp form is the theta series
`f = ∑ η(z) z q^(N z)` over primary Eisenstein integers (`z = 1 mod 3`), with `η` the sextic symbol of `B`.

* `EThSextic`: a theta series `∑ φ(z) z q^(N z)` with `φ` periodic modulo `M` and `φ(p z) = φ(z)` for the
  primes `p = 1 mod 3` not dividing `M` is a cusp form of weight two on `Γ₀(3 M²)`. Poisson summation for the
  hexagonal lattice is reduced to one dimension over sublattices of index two (Mathlib's `jacobiTheta₂`).
* `ESextic`: the ring, its Euclidean division, primary elements, shells; the cubic character of a cube root of
  unity modulo `p`, its Jacobi sum; cubic reciprocity with the primes `q ≠ 3` by Gauss sums in characteristic `q`;
  the supplement for 3 from the symbols of `a` and `a + b` (`π = a + b ω`); the quadratic part by Jacobi symbols;
  point counts; Euler factors at all primes, including `y² + y = x³ + d` at 2 (good reduction when
  `B = 16 c`, `c = 1 mod 4`); assembly.

## Reused material (Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0)

* The plan and many lemmas are adapted from our proof of the sibling step
  WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2 (curves `y² = x³ + A x`, Gaussian integers).
* `BSDLocalModelTransportSextic`, `BSDGlobalModelTransportSextic`: copied (only the namespaces renamed) from the merged proof
  proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (mnewlin, local model proof by
  kaleidoKurt, node identity by paulogeyer, board notes 494668, 487074, 497649).
* The lemmas on primary elements and shells are adapted from the namespace `TunnellGaussian` of the merged proof
  proofs/CongruentNumber.Tunnell_even.R1.H1.lean; the point count follows `TunnellCoates.card_points` there.
* `isMinimal_of_isUnit_disc` is adapted from weakBSD.R3.H2.R2.H2.R1.H1 (minimumnz, strickvl),
  `card_point_map_equiv` from weakBSD.R3.H1.R2.H3.
-/

namespace EThSextic
open Complex

noncomputable def E (v : ℂ) (n : ℤ) : ℂ := cexp (Real.pi * I * n ^ 2 * v)

lemma E_eq (v : ℂ) (n : ℤ) : E v n = jacobiTheta₂_term n 0 v := by
  simp [E, jacobiTheta₂_term]

lemma sE {v : ℂ} (hv : 0 < v.im) : Summable (fun n : ℤ => ‖E v n‖) := by
  simp_rw [E_eq]
  exact ((summable_jacobiTheta₂_term_iff 0 v).mpr hv).norm

lemma snE {v : ℂ} (hv : 0 < v.im) : Summable (fun n : ℤ => ‖(n : ℂ) * E v n‖) := by
  have h := ((summable_jacobiTheta₂'_term_iff 0 v).mpr hv).mul_left ((2 * Real.pi * I)⁻¹)
  refine h.norm.congr fun n => ?_
  rw [E_eq, jacobiTheta₂'_term]
  have : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  congr 1
  field_simp

lemma hs_congr {ι : Type*} {f g : ι → ℂ} {a b : ℂ} (h : HasSum f a) (hf : ∀ x, g x = f x)
    (hab : b = a) : HasSum g b := by
  rw [hab, show g = f from funext hf]; exact h

variable {Q : ℕ} {u : ℂ}

lemma im_dual (hu : 0 < u.im) : 0 < (-1 / u).im := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hu (normSq_pos.mpr fun h => by simp [h] at hu)

lemma expo (hQ : 0 < Q) (hu : 0 < u.im) (t n : ℤ) :
    E (-1 / ((Q : ℂ) ^ 2 * u)) (Q * n + t) =
      cexp (-Real.pi * I * (-(t : ℂ) / Q) ^ 2 / u) *
        jacobiTheta₂_term n ((-(t : ℂ) / Q) / u) (-1 / u) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [E, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma sq_half : ((-I * u) ^ (1 / 2 : ℂ)) ^ 2 = -I * u := by
  rw [← Complex.cpow_nat_mul]; norm_num

lemma half_ne (hu : 0 < u.im) : ((-I * u) ^ (1 / 2 : ℂ)) ≠ 0 := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  intro h
  have := sq_half (u := u)
  rw [h] at this
  simp [hu0] at this

/-- One dimensional Poisson summation on a residue class. -/
lemma q0 (hQ : 0 < Q) (hu : 0 < u.im) (t : ℤ) :
    HasSum (fun m : ℤ => E (-1 / ((Q : ℂ) ^ 2 * u)) (Q * m + t))
      ((-I * u) ^ (1 / 2 : ℂ) * jacobiTheta₂ (-(t : ℂ) / Q) u) := by
  have h := (hasSum_jacobiTheta₂_term ((-(t : ℂ) / Q) / u) (im_dual hu)).mul_left
    (cexp (-Real.pi * I * (-(t : ℂ) / Q) ^ 2 / u))
  refine hs_congr h (fun n => expo hQ hu t n) ?_
  rw [jacobiTheta₂_functional_equation]
  rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel (half_ne hu), one_mul]

lemma q1 (hQ : 0 < Q) (hu : 0 < u.im) (t : ℤ) :
    HasSum (fun m : ℤ => ((Q * m + t : ℤ) : ℂ) * E (-1 / ((Q : ℂ) ^ 2 * u)) (Q * m + t))
      (Q * u * (-I * u) ^ (1 / 2 : ℂ) * ((2 * Real.pi * I)⁻¹ * jacobiTheta₂' (-(t : ℂ) / Q) u)) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hp : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h1 := (hasSum_jacobiTheta₂_term ((-(t : ℂ) / Q) / u) (im_dual hu)).mul_left
    (cexp (-Real.pi * I * (-(t : ℂ) / Q) ^ 2 / u) * t)
  have h2 := (hasSum_jacobiTheta₂'_term ((-(t : ℂ) / Q) / u) (im_dual hu)).mul_left
    (cexp (-Real.pi * I * (-(t : ℂ) / Q) ^ 2 / u) * Q * (2 * Real.pi * I)⁻¹)
  refine hs_congr (h2.add h1) (fun n => ?_) ?_
  · rw [expo hQ hu t n, jacobiTheta₂'_term]
    push_cast
    field_simp
  · rw [jacobiTheta₂'_functional_equation]
    have := half_ne hu
    field_simp
    ring

lemma d0 (hu : 0 < u.im) (t : ℤ) :
    HasSum (fun n : ℤ => cexp (2 * Real.pi * I * ((-(t * n) : ℤ) : ℂ) / Q) * E u n)
      (jacobiTheta₂ (-(t : ℂ) / Q) u) := by
  refine hs_congr (hasSum_jacobiTheta₂_term (-(t : ℂ) / Q) hu) (fun n => ?_) rfl
  rw [E, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma d1 (hu : 0 < u.im) (t : ℤ) :
    HasSum (fun n : ℤ => cexp (2 * Real.pi * I * ((-(t * n) : ℤ) : ℂ) / Q) * (n * E u n))
      ((2 * Real.pi * I)⁻¹ * jacobiTheta₂' (-(t : ℂ) / Q) u) := by
  refine hs_congr ((hasSum_jacobiTheta₂'_term (-(t : ℂ) / Q) hu).mul_left ((2 * Real.pi * I)⁻¹)) (fun n => ?_) rfl
  have hp : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term, E, mul_left_comm, ← Complex.exp_add]
  field_simp
  congr 2; push_cast; ring

/- ### Two dimensions -/

/-- The square root of three. -/
noncomputable def r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

lemma r3_sq : r3 ^ 2 = 3 := by
  rw [r3, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma r3_ne : r3 ≠ 0 := fun h => by have := r3_sq; rw [h] at this; norm_num at this

noncomputable def w (z : ℤ × ℤ) : ℂ := z.1 + z.2 * (-1 / 2 + r3 / 2 * I)
noncomputable def nq (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) ^ 2 - z.1 * z.2 + (z.2 : ℂ) ^ 2
noncomputable def EE (v : ℂ) (z : ℤ × ℤ) : ℂ := w z * cexp (Real.pi * I * nq z * v)

lemma EE_eq (v : ℂ) (z : ℤ × ℤ) :
    EE v z = 1 / 2 * ((((2 * z.1 - z.2 : ℤ) : ℂ) * E (v / 4) (2 * z.1 - z.2)) * E (3 * v / 4) z.2) +
      r3 / 2 * I * (E (v / 4) (2 * z.1 - z.2) * (z.2 * E (3 * v / 4) z.2)) := by
  have : cexp (Real.pi * I * nq z * v) = E (v / 4) (2 * z.1 - z.2) * E (3 * v / 4) z.2 := by
    rw [E, E, ← Complex.exp_add, nq]; congr 1; push_cast; ring
  rw [EE, this, w]; push_cast; ring

lemma inj_uv : Function.Injective (fun z : ℤ × ℤ => (2 * z.1 - z.2, z.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  ext <;> simp only <;> omega

lemma im_smul {v : ℂ} (hv : 0 < v.im) {c : ℝ} (hc : 0 < c) : 0 < (c * v).im := by
  rw [im_ofReal_mul]; positivity

lemma im_q {v : ℂ} (hv : 0 < v.im) : 0 < (v / 4).im := by
  have := im_smul hv (c := 1 / 4) (by norm_num)
  rwa [show (((1 / 4 : ℝ) : ℂ) * v) = v / 4 by push_cast; ring] at this

lemma im_3q {v : ℂ} (hv : 0 < v.im) : 0 < (3 * v / 4).im := by
  have := im_smul hv (c := 3 / 4) (by norm_num)
  rwa [show (((3 / 4 : ℝ) : ℂ) * v) = 3 * v / 4 by push_cast; ring] at this

lemma sEE {v : ℂ} (hv : 0 < v.im) : Summable (fun z : ℤ × ℤ => ‖EE v z‖) := by
  have h1 := ((snE (im_q hv)).mul_norm (sE (im_3q hv))).comp_injective inj_uv
  have h2 := ((sE (im_q hv)).mul_norm (snE (im_3q hv))).comp_injective inj_uv
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((h1.mul_left ‖(1 / 2 : ℂ)‖).add (h2.mul_left ‖r3 / 2 * I‖))
  rw [EE_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (1 / 2 : ℂ), norm_mul (r3 / 2 * I)]
  rfl

lemma hasSum_mul2 {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : ℤ × ℤ => f z.1 * g z.2) (a * b) := by
  refine hf.mul hg ?_
  exact (hf.summable.norm.mul_norm hg.summable.norm).of_norm

variable [NeZero Q]

/-- The dual coefficient function. -/
noncomputable def hat (φ : ZMod Q × ZMod Q → ℂ) (z : ZMod Q × ZMod Q) : ℂ :=
  ∑ t : ZMod Q × ZMod Q, φ t * ZMod.stdAddChar (-(t.2 * z.1 - t.1 * z.2))

abbrev red (Q : ℕ) (z : ℤ × ℤ) : ZMod Q × ZMod Q := (z.1, z.2)

noncomputable def Th (φ : ZMod Q × ZMod Q → ℂ) (v : ℂ) : ℂ :=
  ∑' z : ℤ × ℤ, φ (red Q z) * EE v z

lemma bdd (φ : ZMod Q × ZMod Q → ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖φ t‖ ≤ B :=
  ⟨∑ t, ‖φ t‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun t => Finset.single_le_sum (f := fun t => ‖φ t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)⟩

lemma sTh (φ : ZMod Q × ZMod Q → ℂ) {v : ℂ} (hv : 0 < v.im) :
    Summable (fun z : ℤ × ℤ => ‖φ (red Q z) * EE v z‖) := by
  obtain ⟨B, hB, hφ⟩ := bdd φ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) ((sEE hv).mul_left B)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hφ _) (norm_nonneg _)

lemma hTh (φ : ZMod Q × ZMod Q → ℂ) {v : ℂ} (hv : 0 < v.im) :
    HasSum (fun z : ℤ × ℤ => φ (red Q z) * EE v z) (Th φ v) :=
  (sTh φ hv).of_norm.hasSum

omit [NeZero Q] in
lemma half_mul {s : ℂ} (hs : 0 < s.im) :
    (-I * (3 * s / 4)) ^ (1 / 2 : ℂ) * (-I * (s / 4)) ^ (1 / 2 : ℂ) = r3 * (-I * (s / 4)) := by
  have e : (-I * (3 * s / 4)) = ((3 : ℝ) : ℂ) * (-I * (s / 4)) := by push_cast; ring
  have h3 : (((3 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = r3 := by
    rw [r3, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; norm_num
  have hm : (((3 : ℝ) : ℂ) * (-I * (s / 4))) ^ (1 / 2 : ℂ) =
      ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (-I * (s / 4)) ^ (1 / 2 : ℂ) := by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have h0 : -I * (s / 4) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hs0 (by norm_num))
    have h1 : ((3 : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h1, cpow_def_of_ne_zero (mul_ne_zero h1 h0), ← Complex.exp_add,
      Complex.log_ofReal_mul (by norm_num) h0, Complex.ofReal_log (by norm_num)]
    congr 1; ring
  rw [e, hm, h3, mul_assoc, ← sq, sq_half]

end EThSextic
namespace EThSextic
open Complex

variable {Q : ℕ} [NeZero Q]

/-- The class of `y` modulo `2 Q` fixed: both sides as products of one dimensional sums. -/
lemma poisson_sub {s : ℂ} (hs : 0 < s.im) (a β : ℤ) :
    ∃ D : ℂ, HasSum (fun z : ℤ × ℤ => if (Q : ℤ) ∣ z.1 - a ∧ (2 * Q : ℤ) ∣ z.2 - β then
        EE (-4 / (3 * (Q : ℂ) ^ 2 * s)) z else 0) (-I * r3 * Q * s / 2 * D) ∧
      HasSum (fun z : ℤ × ℤ => cexp (2 * Real.pi * I * ((-((2 * a - β) * z.1 + β * z.2) : ℤ) : ℂ) / (2 * Q : ℕ)) *
        ((3 * s / 8 * z.1 + r3 / 2 * I * (s / 4) * z.2) * (E (3 * s / 4) z.1 * E (s / 4) z.2))) D := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hR : 0 < 2 * Q := by omega
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 := im_3q hs
  have hs2 := im_q hs
  have e1 : (-4 / (3 * (Q : ℂ) ^ 2 * s)) / 4 = -1 / (((2 * Q : ℕ) : ℂ) ^ 2 * (3 * s / 4)) := by
    push_cast; field_simp; norm_num
  have e2 : 3 * (-4 / (3 * (Q : ℂ) ^ 2 * s)) / 4 = -1 / (((2 * Q : ℕ) : ℂ) ^ 2 * (s / 4)) := by
    push_cast; field_simp; try norm_num
  have hl := ((hasSum_mul2 (q1 hR hs1 (2 * a - β)) (q0 hR hs2 β)).mul_left (1 / 2)).add
    ((hasSum_mul2 (q0 hR hs1 (2 * a - β)) (q1 hR hs2 β)).mul_left (r3 / 2 * I))
  have hr := ((hasSum_mul2 (d1 (Q := 2 * Q) hs1 (2 * a - β)) (d0 (Q := 2 * Q) hs2 β)).mul_left (3 * s / 8)).add
    ((hasSum_mul2 (d0 (Q := 2 * Q) hs1 (2 * a - β)) (d1 (Q := 2 * Q) hs2 β)).mul_left (r3 / 2 * I * (s / 4)))
  refine ⟨_, ?_, hs_congr hr (fun z => ?_) rfl⟩
  · let j : ℤ × ℤ → ℤ × ℤ := fun m => (Q * (m.1 + m.2) + a, 2 * Q * m.2 + β)
    have hj : Function.Injective j := by
      rintro ⟨m, k⟩ ⟨m', k'⟩ h
      have hq' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      simp only [j, Prod.mk.injEq, add_left_inj] at h
      have h2 : k = k' := by
        have := h.2
        rw [mul_assoc, mul_assoc] at this
        exact mul_left_cancel₀ hq' (mul_left_cancel₀ two_ne_zero this)
      have h1 := mul_left_cancel₀ hq' h.1
      ext <;> simp only <;> omega
    refine (hj.hasSum_iff ?_).mp ?_
    · rintro ⟨x, y⟩ hx
      rw [if_neg]
      rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
      refine hx ⟨(m - k, k), ?_⟩
      simp only at hm hk
      simp only [j, Prod.mk.injEq]
      constructor
      · linear_combination (-1 : ℤ) * hm
      · linear_combination (-1 : ℤ) * hk
    · refine hs_congr hl (fun m => ?_) ?_
      · simp only [Function.comp_apply, j]
        rw [if_pos ⟨⟨m.1 + m.2, by ring⟩, ⟨m.2, by ring⟩⟩, EE_eq, e1, e2]
        have k1 : (2 * (↑Q * (m.1 + m.2) + a) - (2 * ↑Q * m.2 + β) : ℤ) = ((2 * Q : ℕ) : ℤ) * m.1 + (2 * a - β) := by
          push_cast; ring
        have k2 : (2 * ↑Q * m.2 + β : ℤ) = ((2 * Q : ℕ) : ℤ) * m.2 + β := by push_cast; ring
        rw [k1, k2]
      · have hh := half_mul hs
        set A := (-I * (3 * s / 4)) ^ (1 / 2 : ℂ)
        set B := (-I * (s / 4)) ^ (1 / 2 : ℂ)
        generalize (2 * Real.pi * I : ℂ)⁻¹ * jacobiTheta₂' (-((2 * a - β : ℤ) : ℂ) / ((2 * Q : ℕ) : ℂ)) (3 * s / 4) = T1
        generalize jacobiTheta₂ (-((2 * a - β : ℤ) : ℂ) / ((2 * Q : ℕ) : ℂ)) (3 * s / 4) = T0
        generalize (2 * Real.pi * I : ℂ)⁻¹ * jacobiTheta₂' (-(β : ℂ) / ((2 * Q : ℕ) : ℂ)) (s / 4) = V1
        generalize jacobiTheta₂ (-(β : ℂ) / ((2 * Q : ℕ) : ℂ)) (s / 4) = V0
        push_cast
        linear_combination (-(3 / 4 * Q * s * T1 * V0 + r3 / 4 * I * Q * s * T0 * V1)) * hh
  · have : cexp (2 * Real.pi * I * ((-((2 * a - β) * z.1 + β * z.2) : ℤ) : ℂ) / (2 * Q : ℕ)) =
        cexp (2 * Real.pi * I * ((-((2 * a - β) * z.1) : ℤ) : ℂ) / (2 * Q : ℕ)) *
        cexp (2 * Real.pi * I * ((-(β * z.2) : ℤ) : ℂ) / (2 * Q : ℕ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring

/-- Poisson summation for one residue class. -/
lemma poisson_class {s : ℂ} (hs : 0 < s.im) (t : ZMod Q × ZMod Q) :
    ∃ S : ℂ, HasSum (fun z : ℤ × ℤ => if red Q z = t then EE (-4 / (3 * (Q : ℂ) ^ 2 * s)) z else 0)
        (3 / 4 * Q * s ^ 2 * S) ∧
      HasSum (fun z : ℤ × ℤ => ZMod.stdAddChar (-(t.2 * (z.1 : ZMod Q) - t.1 * (z.2 : ZMod Q))) * EE s z) S := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hqz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective t.1
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective t.2
  obtain ⟨D1, p1, d1⟩ := poisson_sub (Q := Q) hs a b
  obtain ⟨D2, p2, d2⟩ := poisson_sub (Q := Q) hs a (b + Q)
  have hr3 := r3_ne
  refine ⟨(D1 + D2) / (r3 * I * s / 2), hs_congr (p1.add p2) (fun z => ?_) ?_, ?_⟩
  · have hiff : red Q z = t ↔ (Q : ℤ) ∣ z.1 - a ∧ (Q : ℤ) ∣ z.2 - b := by
      rw [red, Prod.ext_iff, ← ha, ← hb]
      simp only
      rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm (a := (z.2 : ZMod Q)), ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hb1 : (2 * Q : ℤ) ∣ z.2 - b → (Q : ℤ) ∣ z.2 - b := fun h => (dvd_mul_left _ _).trans h
    have hb2 : (2 * Q : ℤ) ∣ z.2 - (b + Q) → (Q : ℤ) ∣ z.2 - b := fun h => by
      have := ((dvd_mul_left (Q : ℤ) 2).trans h).add (dvd_refl (Q : ℤ))
      rwa [show z.2 - (b + Q) + Q = z.2 - b by ring] at this
    have hb3 : (Q : ℤ) ∣ z.2 - b → ((2 * Q : ℤ) ∣ z.2 - b ∧ ¬ (2 * Q : ℤ) ∣ z.2 - (b + Q)) ∨
        (¬ (2 * Q : ℤ) ∣ z.2 - b ∧ (2 * Q : ℤ) ∣ z.2 - (b + Q)) := by
      rintro ⟨k, hk⟩
      have hk' : z.2 - (b + Q) = Q * (k - 1) := by linear_combination hk
      rw [hk, hk', mul_comm (2 : ℤ) Q, mul_dvd_mul_iff_left hqz, mul_dvd_mul_iff_left hqz]
      omega
    by_cases h1 : (Q : ℤ) ∣ z.1 - a
    · by_cases h2 : (Q : ℤ) ∣ z.2 - b
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩)]
        rcases hb3 h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h1, h, h']
      · rw [if_neg (fun h => h2 (hiff.mp h).2), if_neg (fun h => h2 (hb1 h.2)), if_neg (fun h => h2 (hb2 h.2)), add_zero]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), add_zero]
  · field_simp
    linear_combination (4 * (D1 + D2) * I ^ 2) * r3_sq + (12 * (D1 + D2)) * I_sq
  · have hd := (d1.add d2).div_const (r3 * I * s / 2)
    let j : ℤ × ℤ → ℤ × ℤ := fun z => (-z.2, 2 * z.1 - z.2)
    have hj : Function.Injective j := by
      rintro ⟨m, k⟩ ⟨m', k'⟩ h
      simp only [j, Prod.mk.injEq] at h
      ext <;> simp only <;> omega
    refine hs_congr ((hj.hasSum_iff ?_).mpr hd) (fun z => ?_) rfl
    · rintro ⟨x, y⟩ hx
      have hodd : ∃ k, x - y = 2 * k + 1 := by
        by_contra hne
        apply hx
        refine ⟨((y - x) / 2, -x), ?_⟩
        have : (x - y) % 2 = 0 := by
          by_contra h
          exact hne ⟨(x - y) / 2, by omega⟩
        simp only [j, Prod.mk.injEq]
        constructor <;> omega
      obtain ⟨k, hk⟩ := hodd
      simp only
      have : cexp (2 * Real.pi * I * ((-((2 * a - (b + Q)) * x + (b + Q) * y) : ℤ) : ℂ) / (2 * Q : ℕ)) =
          -cexp (2 * Real.pi * I * ((-((2 * a - b) * x + b * y) : ℤ) : ℂ) / (2 * Q : ℕ)) := by
        have e : (2 * Real.pi * I * ((-((2 * a - (b + Q)) * x + (b + Q) * y) : ℤ) : ℂ) / (2 * Q : ℕ)) =
            2 * Real.pi * I * ((-((2 * a - b) * x + b * y) : ℤ) : ℂ) / (2 * Q : ℕ) + (Real.pi * I + (k : ℤ) * (2 * Real.pi * I)) := by
          have hk' : (x : ℂ) - y = 2 * k + 1 := by exact_mod_cast hk
          push_cast
          field_simp
          linear_combination (Q : ℂ) * hk'
        rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; ring
      rw [this]; ring
    · have hch : (ZMod.stdAddChar (-(t.2 * (z.1 : ZMod Q) - t.1 * (z.2 : ZMod Q))) : ℂ) =
          cexp (2 * Real.pi * I * ((-(b * z.1 - a * z.2) : ℤ) : ℂ) / Q) := by
        rw [← ZMod.stdAddChar_coe, ← ha, ← hb]; congr 1; push_cast; rfl
      have h1 : cexp (2 * Real.pi * I * ((-((2 * a - b) * -z.2 + b * (2 * z.1 - z.2)) : ℤ) : ℂ) / (2 * Q : ℕ)) =
          cexp (2 * Real.pi * I * ((-(b * z.1 - a * z.2) : ℤ) : ℂ) / Q) := by
        congr 1; push_cast; field_simp; ring
      have h2 : cexp (2 * Real.pi * I * ((-((2 * a - (b + Q)) * -z.2 + (b + Q) * (2 * z.1 - z.2)) : ℤ) : ℂ) / (2 * Q : ℕ)) =
          cexp (2 * Real.pi * I * ((-(b * z.1 - a * z.2) : ℤ) : ℂ) / Q) := by
        have e : (2 * Real.pi * I * ((-((2 * a - (b + Q)) * -z.2 + (b + Q) * (2 * z.1 - z.2)) : ℤ) : ℂ) / (2 * Q : ℕ)) =
            2 * Real.pi * I * ((-(b * z.1 - a * z.2) : ℤ) : ℂ) / Q + ((-z.1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
          push_cast; field_simp; ring
        rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [Function.comp_apply, j]
      rw [hch, h1, h2]
      have hex : E (3 * s / 4) (-z.2) * E (s / 4) (2 * z.1 - z.2) = cexp (Real.pi * I * nq z * s) := by
        rw [E, E, ← Complex.exp_add, nq]; congr 1; push_cast; ring
      have hc : 3 * s / 8 * ((-z.2 : ℤ) : ℂ) + r3 / 2 * I * (s / 4) * ((2 * z.1 - z.2 : ℤ) : ℂ) = r3 * I * s / 4 * w z := by
        rw [w]; push_cast
        linear_combination (-(s * z.2 / 8) * I ^ 2) * r3_sq - (3 * s * z.2 / 8) * I_sq
      rw [hex, EE, hc]
      generalize cexp (2 * Real.pi * I * ((-(b * z.1 - a * z.2) : ℤ) : ℂ) / Q) = P
      generalize cexp (Real.pi * I * nq z * s) = X
      field_simp
      ring

/-- The transformation formula. -/
theorem poisson (φ : ZMod Q × ZMod Q → ℂ) {s : ℂ} (hs : 0 < s.im) :
    Th φ (-4 / (3 * (Q : ℂ) ^ 2 * s)) = 3 / 4 * Q * s ^ 2 * Th (hat φ) s := by
  choose S h1 h2 using fun t : ZMod Q × ZMod Q => poisson_class hs t
  have hl := hasSum_sum (s := Finset.univ) fun t _ => (h1 t).mul_left (φ t)
  have hr := hasSum_sum (s := Finset.univ) fun t _ => (h2 t).mul_left (φ t)
  have e1 : Th φ (-4 / (3 * (Q : ℂ) ^ 2 * s)) = ∑ t, φ t * (3 / 4 * Q * s ^ 2 * S t) := by
    refine (hs_congr hl (fun z => ?_) rfl).tsum_eq
    simp
  have e2 : Th (hat φ) s = ∑ t, φ t * S t := by
    refine (hs_congr hr (fun z => ?_) rfl).tsum_eq
    rw [hat, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

end EThSextic
namespace EThSextic
open Complex Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold

variable {Q : ℕ} [NeZero Q]

lemma nq_ofReal (z : ℤ × ℤ) : nq z = (((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) := by simp [nq]

lemma norm_EE (v : ℂ) (z : ℤ × ℤ) :
    ‖EE v z‖ = ‖w z‖ * Real.exp (-Real.pi * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℝ) * v.im) := by
  rw [EE, norm_mul, Complex.norm_exp, nq_ofReal]
  congr 2
  rw [show (Real.pi * I * (((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℝ) : ℂ) * v : ℂ) =
    ((Real.pi * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * (I * v) by push_cast; ring, Complex.re_ofReal_mul]
  simp

lemma norm_EE_le {y : ℝ} {v : ℂ} (hv : y ≤ v.im) (z : ℤ × ℤ) :
    ‖EE v z‖ ≤ ‖EE (y * I) z‖ * Real.exp (-Real.pi * (v.im - y)) := by
  rw [norm_EE, norm_EE]
  by_cases hz : z = 0
  · simp [hz, w]
  have h1 : (1 : ℝ) ≤ ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℝ) := by
    have : 0 < z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 := by
      by_contra h
      have a := sq_nonneg (2 * z.1 - z.2); have b := sq_nonneg z.2; have c := sq_nonneg z.1
      have d := sq_nonneg (2 * z.2 - z.1)
      exact hz (Prod.ext (pow_eq_zero_iff (two_ne_zero) |>.mp (by nlinarith : z.1 ^ 2 = 0))
        (pow_eq_zero_iff (two_ne_zero) |>.mp (by nlinarith : z.2 ^ 2 = 0)))
    exact_mod_cast this
  rw [mul_assoc ‖w z‖, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  have := Real.pi_pos
  nlinarith [mul_nonneg (mul_nonneg this.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr hv)]

lemma Th_le (φ : ZMod Q × ZMod Q → ℂ) : ∃ B : ℝ, ∀ v : ℂ, 1 ≤ v.im →
    ‖Th φ v‖ ≤ B * Real.exp (-Real.pi * (v.im - 1)) := by
  have hs := sTh φ (v := (1 : ℝ) * I) (by simp)
  refine ⟨∑' z, ‖φ (red Q z) * EE ((1 : ℝ) * I) z‖, fun v hv => ?_⟩
  have hv0 : 0 < v.im := by linarith
  refine (norm_tsum_le_tsum_norm (sTh φ hv0)).trans ?_
  rw [← tsum_mul_right]
  refine (sTh φ hv0).tsum_le_tsum (fun z => ?_) (hs.mul_right _)
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_EE_le hv z) (norm_nonneg _)

lemma Th_tendsto (φ : ZMod Q × ZMod Q → ℂ) {ι : Type*} {l : Filter ι} {g : ι → ℂ}
    (hg : Tendsto (fun i => (g i).im) l atTop) : Tendsto (fun i => Th φ (g i)) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := Th_le φ
  apply squeeze_zero_norm' (a := fun i => B * Real.exp (-Real.pi * ((g i).im - 1)))
  · filter_upwards [hg.eventually_ge_atTop 1] with i hi using hB _ hi
  · rw [show (0 : ℝ) = B * 0 by ring]
    refine Tendsto.const_mul B (Real.tendsto_exp_atBot.comp ?_)
    refine Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) ?_
    exact tendsto_atTop_add_const_right _ (-1) hg

lemma Th_diff (φ : ZMod Q × ZMod Q → ℂ) : DifferentiableOn ℂ (Th φ) {v | 0 < v.im} := by
  intro v hv
  have hv : 0 < v.im := hv
  have hT : 0 < v.im / 2 := by linarith
  have ho : IsOpen {x : ℂ | v.im / 2 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  have hs := sTh φ (v := ((v.im / 2 : ℝ) : ℂ) * I) (by simpa using hT)
  have hd : DifferentiableOn ℂ (Th φ) {x : ℂ | v.im / 2 < x.im} := by
    refine differentiableOn_tsum_of_summable_norm hs (fun z => ?_) ho (fun z x hx => ?_)
    · unfold EE; fun_prop
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_EE_le (le_of_lt hx) z).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      rw [Real.exp_le_one_iff]
      have : v.im / 2 < x.im := hx
      nlinarith [Real.pi_pos]
  exact (hd.differentiableAt (ho.mem_nhds (by simp; linarith))).differentiableWithinAt

/-- The theta series on the upper half plane. -/
noncomputable def fn (φ : ZMod Q × ZMod Q → ℂ) (τ : ℍ) : ℂ := Th φ (2 * (τ : ℂ))

lemma im2 (τ : ℍ) : 0 < (2 * (τ : ℂ)).im := by
  simpa using τ.im_pos

lemma fn_hol (φ : ZMod Q × ZMod Q → ℂ) : MDiff (fn φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have : DifferentiableOn ℂ (fun z : ℂ => Th φ (2 * z)) {z | 0 < z.im} :=
    (Th_diff φ).comp (by fun_prop) (fun z hz => by simpa using hz)
  refine this.congr fun z hz => ?_
  simp [fn, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- The Fourier coefficients. -/
noncomputable def co (φ : ZMod Q × ZMod Q → ℂ) (n : ℕ) : ℂ :=
  ∑' z : ℤ × ℤ, if z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (n : ℤ) then φ (red Q z) * w z else 0

lemma EE_q (τ : ℍ) (z : ℤ × ℤ) :
    EE (2 * (τ : ℂ)) z = w z * Function.Periodic.qParam 1 τ ^ (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2).toNat := by
  have h : 0 ≤ z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 := by nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]
  rw [EE, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 2
  have : (((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2).toNat : ℕ) : ℂ) = (((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2).toNat : ℤ) : ℂ) := (Int.cast_natCast _).symm
  rw [this, Int.toNat_of_nonneg h, nq]
  push_cast
  ring

lemma fn_hasSum (φ : ZMod Q × ZMod Q → ℂ) (τ : ℍ) :
    HasSum (fun n : ℕ => co φ n • Function.Periodic.qParam 1 τ ^ n) (fn φ τ) := by
  have h := hTh φ (im2 τ)
  let g : ℤ × ℤ → ℕ := fun z => (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2).toNat
  have h2 := (Equiv.sigmaFiberEquiv g).hasSum_iff.mpr h
  refine HasSum.sigma h2 fun n => ?_
  have hs : Summable (fun z : {z // g z = n} =>
      φ (red Q z.1) * EE (2 * (τ : ℂ)) z.1) := h.summable.comp_injective Subtype.val_injective
  refine hs_congr hs.hasSum (fun _ => rfl) ?_
  have e : ∀ z : {z // g z = n}, φ (red Q z.1) * EE (2 * (τ : ℂ)) z.1 =
      (φ (red Q z.1) * w z.1) * Function.Periodic.qParam 1 τ ^ n := fun z => by
    rw [EE_q, show (z.1.1 ^ 2 - z.1.1 * z.1.2 + z.1.2 ^ 2).toNat = n from z.2]; ring
  rw [tsum_congr e, tsum_mul_right, smul_eq_mul, co]
  congr 1
  have := tsum_subtype {z | g z = n} (fun z => φ (red Q z) * w z)
  refine Eq.trans ?_ this.symm
  refine tsum_congr fun z => ?_
  rw [Set.indicator_apply]
  have h0 : 0 ≤ z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 := by nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]
  refine if_congr ?_ rfl rfl
  simp only [Set.mem_ofPred_eq, g]
  omega

lemma fn_periodic (φ : ZMod Q × ZMod Q → ℂ) :
    Function.Periodic (fn φ ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz1]
    refine (fn_hasSum φ _).unique ?_
    convert fn_hasSum φ ⟨z, hz⟩ using 4
    simp only [Function.Periodic.qParam]
    rw [show (2 * Real.pi * I * (z + 1) / ((1 : ℝ) : ℂ) : ℂ) = 2 * Real.pi * I * z / ((1 : ℝ) : ℂ) + 2 * Real.pi * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

lemma fn_zero (φ : ZMod Q × ZMod Q → ℂ) : UpperHalfPlane.IsZeroAtImInfty (fn φ) := by
  refine Th_tendsto φ ?_
  have : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
  simpa using this.const_mul_atTop (r := (2 : ℝ)) (by norm_num)

lemma fn_coeff (φ : ZMod Q × ZMod Q → ℂ) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fn φ)).coeff n = co φ n := by
  have hb : UpperHalfPlane.IsBoundedAtImInfty (fn φ) := (fn_zero φ).isBoundedAtImInfty
  have han := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (fn_periodic φ) (fn_hol φ) hb
  have h1 := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han (fn_hasSum φ)
  have h2 := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han
    (fun τ => UpperHalfPlane.hasSum_qExpansion one_pos (fn_periodic φ) (fn_hol φ) hb τ)
  have := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) this
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this.symm

end EThSextic
namespace EThSextic
open Complex Filter Topology

/-- A primitive cube root of unity modulo `p = 1 mod 3`. -/
lemma exists_rho {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) : ∃ ρ : ZMod p, ρ ^ 2 + ρ + 1 = 0 := by
  have hc : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hc]; omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hd
  have h1 : (x : ZMod p) ^ 3 = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have h2 : (x : ZMod p) ≠ 1 := by
    intro h
    have : x = 1 := Units.ext h
    rw [this, orderOf_one] at hx
    omega
  refine ⟨x, ?_⟩
  have : ((x : ZMod p) - 1) * ((x : ZMod p) ^ 2 + x + 1) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)

lemma three_ne {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : (p : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
  have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this
  omega

section Finite
variable {M a : ℕ} [NeZero M] [NeZero a]

abbrev rM (M a : ℕ) : ZMod (M * a) →+* ZMod M := ZMod.castHom (Dvd.intro a rfl) (ZMod M)
abbrev rA (M a : ℕ) : ZMod (M * a) →+* ZMod a := ZMod.castHom (Dvd.intro_left M rfl) (ZMod a)

lemma crt_sum (h : M.Coprime a) (F : ZMod M × ZMod M → ℂ) (G : ZMod a × ZMod a → ℂ) :
    ∑ t : ZMod (M * a) × ZMod (M * a), F (rM M a t.1, rM M a t.2) * G (rA M a t.1, rA M a t.2) =
      (∑ t, F t) * ∑ t, G t := by
  let e := ZMod.chineseRemainder h
  have e1 : ∀ x, (e x).1 = rM M a x := fun x =>
    congrFun (congrArg DFunLike.coe (Subsingleton.elim ((RingHom.fst _ _).comp e.toRingHom) (rM M a))) x
  have e2 : ∀ x, (e x).2 = rA M a x := fun x =>
    congrFun (congrArg DFunLike.coe (Subsingleton.elim ((RingHom.snd _ _).comp e.toRingHom) (rA M a))) x
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)) _ _ ?_
  rintro ⟨x, y⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, e1, e2]

lemma char_split {r s : ℤ} (h : r * a + s * M = 1) (x : ZMod (M * a)) :
    ZMod.stdAddChar x = ZMod.stdAddChar ((r : ZMod M) * rM M a x) *
      ZMod.stdAddChar ((s : ZMod a) * rA M a x) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast (rM M a), map_intCast (rA M a), ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have h' : (r : ℂ) * a + s * M = 1 := by exact_mod_cast h
  congr 1
  push_cast
  field_simp
  linear_combination (-(n : ℂ)) * h'

lemma sum_char (b : ZMod M) : ∑ x : ZMod M, ZMod.stdAddChar (x * b) = if b = 0 then (M : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  split_ifs <;> simp

lemma hat_hat (C : ZMod M × ZMod M → ℂ) (r : ZMod M) (z : ZMod M × ZMod M) :
    ∑ t : ZMod M × ZMod M, hat C t * ZMod.stdAddChar (-(r * (t.2 * z.1 - t.1 * z.2))) =
      (M : ℂ) ^ 2 * C (r * z.1, r * z.2) := by
  have : ∀ y : ZMod M × ZMod M, ∑ t : ZMod M × ZMod M,
      (ZMod.stdAddChar (-(y.2 * t.1 - y.1 * t.2)) * ZMod.stdAddChar (-(r * (t.2 * z.1 - t.1 * z.2))) : ℂ)
        = if y = (r * z.1, r * z.2) then (M : ℂ) ^ 2 else 0 := by
    intro y
    have e : ∀ t : ZMod M × ZMod M,
        (ZMod.stdAddChar (-(y.2 * t.1 - y.1 * t.2)) * ZMod.stdAddChar (-(r * (t.2 * z.1 - t.1 * z.2))) : ℂ) =
        ZMod.stdAddChar (t.1 * (r * z.2 - y.2)) * ZMod.stdAddChar (t.2 * (y.1 - r * z.1)) := by
      intro t
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [Fintype.sum_congr _ _ e, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_char, sub_eq_zero, Prod.ext_iff]
    by_cases h1 : y.1 = r * z.1 <;> by_cases h2 : y.2 = r * z.2 <;> simp [h1, h2, sq, eq_comm]
  simp_rw [hat, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, this]
  simp [mul_comm]

variable [Fact a.Prime]

lemma gauss0 (h3 : a % 3 = 1) {k : ZMod a} (hk : k ≠ 0) :
    ∑ t : ZMod a × ZMod a, (ZMod.stdAddChar (k * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2)) : ℂ) = a := by
  obtain ⟨ρ, hρ⟩ := exists_rho (p := a) h3
  have h30 := three_ne (p := a) h3
  have hρ0 : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  have hd : ρ - ρ ^ 2 ≠ 0 := by
    intro h
    have : (3 : ZMod a) * ρ ^ 3 = 0 := by linear_combination (-(ρ - ρ ^ 2)) * h + ρ ^ 2 * hρ
    rcases mul_eq_zero.mp this with h | h
    · exact h30 h
    · exact hρ0 (pow_eq_zero_iff three_ne_zero |>.mp h)
  let e : ZMod a × ZMod a ≃ ZMod a × ZMod a :=
    { toFun := fun t => (t.1 + t.2 * ρ, t.1 + t.2 * ρ ^ 2)
      invFun := fun t => (t.1 - (t.1 - t.2) / (ρ - ρ ^ 2) * ρ, (t.1 - t.2) / (ρ - ρ ^ 2))
      left_inv := fun t => by
        have : (t.1 + t.2 * ρ - (t.1 + t.2 * ρ ^ 2)) / (ρ - ρ ^ 2) = t.2 := by
          rw [div_eq_iff hd]; ring
        ext
        · simp only [this]; ring
        · simp only [this]
      right_inv := fun t => by
        have : (t.1 - t.2) / (ρ - ρ ^ 2) * (ρ - ρ ^ 2) = t.1 - t.2 := div_mul_cancel₀ _ hd
        ext
        · simp only; ring
        · simp only; linear_combination (-1 : ZMod a) * this }
  have h := Equiv.sum_comp e (fun t : ZMod a × ZMod a => (ZMod.stdAddChar (t.2 * (k * t.1)) : ℂ))
  have e1 : ∀ t : ZMod a × ZMod a, (ZMod.stdAddChar (k * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2)) : ℂ) =
      (fun t : ZMod a × ZMod a => (ZMod.stdAddChar (t.2 * (k * t.1)) : ℂ)) (e t) := by
    intro t
    simp only [e, Equiv.coe_fn_mk]
    congr 1
    linear_combination (-(k * t.1 * t.2) + k * t.2 ^ 2 * (1 - ρ)) * hρ
  rw [Fintype.sum_congr _ _ e1, h, Fintype.sum_prod_type]
  simp_rw [sum_char]
  simp [hk]

lemma gauss1 {c1 b s : ZMod a} (hk : -c1 ≠ 0) (h : 3 * c1 * b + s ^ 2 = 0) (h3 : (3 : ZMod a) ≠ 0) (z : ZMod a × ZMod a) :
    ∑ t : ZMod a × ZMod a, (ZMod.stdAddChar (-c1 * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2) - s * (t.2 * z.1 - t.1 * z.2)) : ℂ) =
      ZMod.stdAddChar (-(b * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2))) *
        ∑ t : ZMod a × ZMod a, ZMod.stdAddChar (-c1 * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2)) := by
  have hc : c1 ≠ 0 := by simpa using hk
  rw [← Equiv.sum_comp (Equiv.addRight (s * (2 * z.2 - z.1) / (3 * c1), s * (z.2 - 2 * z.1) / (3 * c1))), Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun t => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
  have hb : b = -s ^ 2 / (3 * c1) := by
    field_simp
    linear_combination h
  rw [hb]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- The finite computation behind the invariance. -/
lemma key (hcop : M.Coprime a) (h4 : a % 3 = 1) {r s : ℤ} (hrs : r * a + s * M = 1)
    {b c1 d : ℤ} (hdet : a * d - b * (3 * M ^ 2 * c1) = 1) (C : ZMod M × ZMod M → ℂ)
    (z : ZMod (M * a) × ZMod (M * a)) :
    hat (Q := M * a) (fun t => hat C (rM M a t.1, rM M a t.2) *
        ZMod.stdAddChar (-(c1 : ZMod a) * ((rA M a t.1) ^ 2 - rA M a t.1 * rA M a t.2 + (rA M a t.2) ^ 2))) z *
      ZMod.stdAddChar ((b : ZMod a) * ((rA M a z.1) ^ 2 - rA M a z.1 * rA M a z.2 + (rA M a z.2) ^ 2)) =
    (M : ℂ) ^ 2 * a * C ((r : ZMod M) * rM M a z.1, (r : ZMod M) * rM M a z.2) := by
  have hdet' : -(b : ZMod a) * (3 * M ^ 2 * c1) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod a) hdet
    push_cast at this
    simpa using this
  have hrs' : (s : ZMod a) * M = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod a) hrs
    push_cast at this
    simpa using this
  have hc1 : -(c1 : ZMod a) ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    simp [h] at hdet'
  have hM0 : (M : ZMod a) ≠ 0 := by intro h; simp [h] at hrs'
  have h3 : (3 : ZMod a) ≠ 0 := three_ne h4
  have hs : 3 * (c1 : ZMod a) * b + (s : ZMod a) ^ 2 = 0 := by
    have : (M : ZMod a) ^ 2 * (3 * (c1 : ZMod a) * b + (s : ZMod a) ^ 2) = 0 := by
      linear_combination (-1 : ZMod a) * hdet' + (s * M + 1 : ZMod a) * hrs'
    simpa [hM0] using this
  have e : ∀ t : ZMod (M * a) × ZMod (M * a),
      (hat C (rM M a t.1, rM M a t.2) *
        ZMod.stdAddChar (-(c1 : ZMod a) * ((rA M a t.1) ^ 2 - rA M a t.1 * rA M a t.2 + (rA M a t.2) ^ 2))) *
        ZMod.stdAddChar (-(t.2 * z.1 - t.1 * z.2)) =
      (fun t : ZMod M × ZMod M => hat C t * ZMod.stdAddChar (-((r : ZMod M) * (t.2 * rM M a z.1 - t.1 * rM M a z.2))))
        (rM M a t.1, rM M a t.2) *
      (fun t : ZMod a × ZMod a => (ZMod.stdAddChar (-(c1 : ZMod a) * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2) -
        (s : ZMod a) * (t.2 * rA M a z.1 - t.1 * rA M a z.2)) : ℂ)) (rA M a t.1, rA M a t.2) := by
    intro t
    rw [char_split hrs]
    simp only [← AddChar.map_add_eq_mul, map_neg, map_sub, map_mul]
    rw [mul_assoc, mul_left_comm _ (ZMod.stdAddChar (_ : ZMod M)) (ZMod.stdAddChar (_ : ZMod a)), ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    · congr 1; ring
    · ring
  have hsum := crt_sum hcop (fun t : ZMod M × ZMod M => hat C t * ZMod.stdAddChar (-((r : ZMod M) * (t.2 * rM M a z.1 - t.1 * rM M a z.2))))
    (fun t : ZMod a × ZMod a => (ZMod.stdAddChar (-(c1 : ZMod a) * (t.1 ^ 2 - t.1 * t.2 + t.2 ^ 2) -
        (s : ZMod a) * (t.2 * rA M a z.1 - t.1 * rA M a z.2)) : ℂ))
  have hh := hat_hat C (r : ZMod M) (rM M a z.1, rM M a z.2)
  simp only at hh
  have g1 := gauss1 hc1 hs h3 (rA M a z.1, rA M a z.2)
  simp only at g1
  rw [hat, (Fintype.sum_congr _ _ e).trans hsum, hh, g1, gauss0 h4 hc1]
  have k1 : (ZMod.stdAddChar (-((b : ZMod a) * ((rA M a z.1) ^ 2 - rA M a z.1 * rA M a z.2 + (rA M a z.2) ^ 2))) *
      ZMod.stdAddChar ((b : ZMod a) * ((rA M a z.1) ^ 2 - rA M a z.1 * rA M a z.2 + (rA M a z.2) ^ 2)) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := a))]
    congr 1; ring
  linear_combination (M : ℂ) ^ 2 * C ((r : ZMod M) * rM M a z.1, (r : ZMod M) * rM M a z.2) * a * k1

end Finite

end EThSextic
namespace EThSextic
open Complex Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold

section Inv
variable {M : ℕ} [NeZero M]

lemma EE_twist (v : ℂ) (j : ℤ) (n : ℕ) [NeZero n] (z : ℤ × ℤ) :
    EE (v + 2 * j / n) z = ZMod.stdAddChar ((j : ZMod n) * ((z.1 : ZMod n) ^ 2 - (z.1 : ZMod n) * (z.2 : ZMod n) + (z.2 : ZMod n) ^ 2)) * EE v z := by
  have e : ((j : ZMod n) * ((z.1 : ZMod n) ^ 2 - (z.1 : ZMod n) * (z.2 : ZMod n) + (z.2 : ZMod n) ^ 2)) = ((j * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) : ℤ) : ZMod n) := by
    push_cast; ring
  rw [e, ZMod.stdAddChar_coe, EE, EE, mul_left_comm, ← Complex.exp_add]
  congr 2
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [nq]; push_cast; field_simp
  ring

/-- Twisted coefficients. -/
noncomputable def tw (φ : ZMod M × ZMod M → ℂ) (n : ℕ) [NeZero n] (j : ℤ) :
    ZMod (M * n) × ZMod (M * n) → ℂ :=
  fun t => φ (rM M n t.1, rM M n t.2) *
    ZMod.stdAddChar ((j : ZMod n) * ((rA M n t.1) ^ 2 - rA M n t.1 * rA M n t.2 + (rA M n t.2) ^ 2))

lemma Th_twist (φ : ZMod M × ZMod M → ℂ) (v : ℂ) (j : ℤ) (n : ℕ) [NeZero n] :
    Th φ (v + 2 * j / n) = Th (tw φ n j) v := by
  refine tsum_congr fun z => ?_
  rw [EE_twist, tw, red, red]
  simp only [map_intCast]
  ring

lemma inv_prime (a : ℕ) [Fact a.Prime] (h4 : a % 3 = 1) (hcop : M.Coprime a) (C : ZMod M × ZMod M → ℂ)
    (hC : ∀ t : ZMod M × ZMod M, C (a * t.1, a * t.2) = C t) {b c1 d : ℤ}
    (hdet : a * d - b * (3 * M ^ 2 * c1) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    Th C (2 * ((a * τ + b) / (3 * M ^ 2 * c1 * τ + d))) =
      (3 * M ^ 2 * c1 * τ + d) ^ 2 * Th C (2 * τ) := by
  have : NeZero a := ⟨(Fact.out : a.Prime).ne_zero⟩
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have haR : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hdetC : (a : ℂ) * d - b * (3 * M ^ 2 * c1) = 1 := by exact_mod_cast hdet
  have hX : (a : ℂ) * τ + b ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [NeZero.ne a, hτ.ne'] at this
  obtain ⟨r, s, hrs⟩ : IsCoprime (a : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hY : 3 * (M : ℂ) ^ 2 * c1 * τ + d ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have e : (3 * (M : ℂ) ^ 2 * c1 * τ + d).im = 3 * (M : ℝ) ^ 2 * c1 * τ.im := by
      rw [show (3 * (M : ℂ) ^ 2 * c1 * τ + d) = ((3 * (M : ℝ) ^ 2 * c1 : ℝ) : ℂ) * τ + ((d : ℝ) : ℂ) by push_cast; ring,
        add_im, im_ofReal_mul, ofReal_im, add_zero]
    rw [e] at h1
    have hc : (c1 : ℝ) = 0 := by simpa [hMR.ne', hτ.ne'] using h1
    have hc : c1 = 0 := by exact_mod_cast hc
    subst hc
    have hd : d = 0 := by
      have : (d : ℂ) = 0 := by simpa using h
      exact_mod_cast this
    subst hd
    simp at hdet
  set u'' : ℂ := 2 * τ + 2 * b / a with hu''
  have iu'' : 0 < u''.im := by
    have : u'' = 2 * τ + ((2 * b / a : ℝ) : ℂ) := by rw [hu'']; push_cast; ring
    rw [this, add_im, ofReal_im]; simpa using hτ
  have hu''0 : u'' ≠ 0 := fun h => by simp [h] at iu''
  set u' : ℂ := -4 / (3 * ((M * a : ℕ) : ℂ) ^ 2 * u'') with hu'
  have iu' : 0 < u'.im := by
    have : u' = -1 / (((3 / 4 * ((M * a : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * u'') := by
      rw [hu']; push_cast; field_simp
    rw [this]
    refine im_dual ?_
    rw [im_ofReal_mul]
    have : (0 : ℝ) < ((M * a : ℕ) : ℝ) := by push_cast; positivity
    positivity
  set u : ℂ := u' + 2 * ((-c1 : ℤ) : ℂ) / a with hu
  have iu : 0 < u.im := by
    have : u = u' + ((2 * ((-c1 : ℤ) : ℝ) / a : ℝ) : ℂ) := by rw [hu]; push_cast; ring
    rw [this, add_im, ofReal_im]; simpa using iu'
  have hx : 2 * ((a * τ + b) / (3 * M ^ 2 * c1 * τ + d)) = -4 / (3 * (M : ℂ) ^ 2 * u) := by
    have e1 : u'' = 2 * (a * τ + b) / a := by rw [hu'']; field_simp
    have e2 : u = -(2 * (3 * M ^ 2 * c1 * τ + d)) / (3 * M ^ 2 * (a * τ + b)) := by
      rw [hu, hu', e1]; push_cast; field_simp
      linear_combination 4 * hdetC
    rw [e2]; field_simp; norm_num
  rw [hx, poisson C iu, hu, Th_twist (hat C) u' (-c1) a, hu', poisson _ iu'']
  have hk : Th (hat (tw (hat C) a (-c1))) u'' = ((M : ℂ) ^ 2 * a) * Th C (2 * τ) := by
    have e : ∀ z : ℤ × ℤ, hat (tw (hat C) a (-c1)) (red (M * a) z) * EE u'' z =
        (M : ℂ) ^ 2 * a * (C (red M z) * EE (2 * τ) z) := by
      intro z
      have hk := key hcop h4 hrs hdet C (red (M * a) z)
      rw [hu'', EE_twist, ← mul_assoc]
      have hcr : ∀ t : ZMod M × ZMod M, C ((r : ZMod M) * t.1, (r : ZMod M) * t.2) = C t := by
        intro t
        rw [← hC]
        have : (a : ZMod M) * r = 1 := by
          have := congrArg (Int.cast : ℤ → ZMod M) hrs
          push_cast at this
          simp only [ZMod.natCast_self, mul_zero, add_zero] at this
          rw [mul_comm]; exact this
        simp only [← mul_assoc, this, one_mul]
      have e1 : C ((r : ZMod M) * rM M a (z.1 : ZMod (M * a)), (r : ZMod M) * rM M a (z.2 : ZMod (M * a))) = C (red M z) := by
        rw [← hcr (red M z)]
        simp
      simp only [red, e1] at hk
      simp only [map_intCast] at hk
      rw [← mul_assoc, ← hk]
      congr 2
      simp only [hat, tw, red, Int.cast_neg]
    rw [Th, tsum_congr e, tsum_mul_left, Th]
  rw [hk]
  have e1 : u'' = 2 * (a * τ + b) / a := by rw [hu'']; field_simp
  have e2 : u' + 2 * ((-c1 : ℤ) : ℂ) / a = -(2 * (3 * M ^ 2 * c1 * τ + d)) / (3 * M ^ 2 * (a * τ + b)) := by
    rw [hu', e1]; push_cast; field_simp
    linear_combination 4 * hdetC
  rw [← hu', e2, e1]
  push_cast
  generalize Th C (2 * τ) = S
  generalize 3 * (M : ℂ) ^ 2 * c1 * τ + d = Y
  generalize (a : ℂ) * τ + b = X at hX
  field_simp
  try ring

lemma fn_slash_T (φ : ZMod M × ZMod M → ℂ) : fn φ ∣[(2 : ℤ)] ModularGroup.T = fn φ := by
  ext τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have h1 : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  rw [h1, one_zpow, mul_one]
  have := fn_periodic φ (τ : ℂ)
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at this
  rw [← this]
  congr 1
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
  simp [add_comm]

lemma fn_slash_Tz (φ : ZMod M × ZMod M → ℂ) (n : ℤ) : fn φ ∣[(2 : ℤ)] (ModularGroup.T ^ n) = fn φ := by
  have h1 : fn φ ∣[(2 : ℤ)] (ModularGroup.T⁻¹) = fn φ := by
    conv_lhs => rw [← fn_slash_T φ]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  have hp : ∀ g : SL(2, ℤ), fn φ ∣[(2 : ℤ)] g = fn φ → ∀ k : ℕ, fn φ ∣[(2 : ℤ)] (g ^ k) = fn φ := by
    intro g hg k
    induction k with
    | zero => rw [pow_zero, SlashAction.slash_one]
    | succ k ih => rw [pow_succ, SlashAction.slash_mul, ih, hg]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact hp _ (fn_slash_T φ) k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hp _ h1 k

lemma fn_slash_neg (φ : ZMod M × ZMod M → ℂ) (g : SL(2, ℤ)) :
    fn φ ∣[(2 : ℤ)] (-g) = fn φ ∣[(2 : ℤ)] g := by
  ext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul]
  congr 1
  have : UpperHalfPlane.denom ((-g : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ := by
    simp [UpperHalfPlane.denom]; ring
  rw [this, Even.neg_zpow (by decide)]

lemma slash_Tz_mul (φ : ZMod M × ZMod M → ℂ) (n : ℤ) (g : SL(2, ℤ)) :
    fn φ ∣[(2 : ℤ)] (ModularGroup.T ^ n * g) = fn φ ∣[(2 : ℤ)] g := by
  rw [SlashAction.slash_mul, fn_slash_Tz]

lemma slash_c_zero (φ : ZMod M × ZMod M → ℂ) (g : SL(2, ℤ)) (hc : g 1 0 = 0) :
    fn φ ∣[(2 : ℤ)] g = fn φ := by
  rcases ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc with ⟨n, hn⟩
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [g.det_coe, hc, mul_zero, sub_zero] at hd
  have hd2 : (g 1 1 : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ hd.symm) with h | h <;> rw [h] <;> norm_num
  ext τ
  have h1 := congrFun (fn_slash_Tz φ n) τ
  rw [ModularForm.SL_slash_apply] at h1 ⊢
  rw [hn, ← h1, ModularGroup.denom_apply, ModularGroup.denom_apply, hc]
  have e1 : ((ModularGroup.T ^ n : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp [ModularGroup.coe_T_zpow]
  have e2 : ((ModularGroup.T ^ n : SL(2, ℤ)) 1 1 : ℤ) = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [e1, e2]
  have hd2' : ((g 1 1 : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hd2
  simp [zpow_neg, hd2']

end Inv

end EThSextic
namespace EThSextic
open Complex Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold

section Cusp
variable {M : ℕ} [NeZero M]

lemma smul_coe (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℤ) * (τ : ℂ) + (g 0 1 : ℤ)) / ((g 1 0 : ℤ) * (τ : ℂ) + (g 1 1 : ℤ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

lemma det_eq (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [g.det_coe] at hd
  exact hd.symm

lemma slash_zero_inf (φ : ZMod M × ZMod M → ℂ) (g : SL(2, ℤ)) :
    UpperHalfPlane.IsZeroAtImInfty (fn φ ∣[(2 : ℤ)] g) := by
  by_cases hc : g 1 0 = 0
  · rw [slash_c_zero φ g hc]; exact fn_zero φ
  set c : ℤ := g 1 0 with hcdef
  set a : ℤ := g 0 0 with hadef
  set b : ℤ := g 0 1 with hbdef
  set d : ℤ := g 1 1 with hddef
  let n : ℕ := c.natAbs
  have : NeZero n := ⟨Int.natAbs_ne_zero.mpr hc⟩
  have hn : (n : ℤ) = c.sign * c := by
    simp only [n]
    rcases lt_or_gt_of_ne hc with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · rw [Int.sign_eq_one_of_pos h]; omega
  have hs : c.sign * c.sign = 1 := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  let j : ℤ := a * c.sign
  let L : ℂ := 2 * (3 * ((M * n : ℕ) : ℂ) ^ 2)⁻¹
  let ug : ℍ → ℂ := fun τ => c * (c * (τ : ℂ) + d) * L
  have hdet : a * d - b * c = 1 := det_eq g
  have hnC : (n : ℂ) = c.sign * c := by exact_mod_cast hn
  have hsC : (c.sign : ℂ) * c.sign = 1 := by exact_mod_cast hs
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs0 : (c.sign : ℂ) ≠ 0 := fun h => by simp [h] at hsC
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hL : 0 < (2 * (3 * ((M * n : ℕ) : ℝ) ^ 2)⁻¹) := by
    have : (0 : ℝ) < ((M * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M * n))
    positivity
  have him : ∀ τ : ℍ, (ug τ).im = ((c : ℝ) ^ 2 * (2 * (3 * ((M * n : ℕ) : ℝ) ^ 2)⁻¹)) * τ.im := by
    intro τ
    have : ug τ = (((c : ℝ) ^ 2 * (2 * (3 * ((M * n : ℕ) : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) * τ +
        (((c : ℝ) * d * (2 * (3 * ((M * n : ℕ) : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
      simp only [ug, L]; push_cast; ring
    rw [this, add_im, im_ofReal_mul, ofReal_im, add_zero]; rfl
  have hk : 0 < (c : ℝ) ^ 2 * (2 * (3 * ((M * n : ℕ) : ℝ) ^ 2)⁻¹) := by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    positivity
  have hiu : ∀ τ : ℍ, 0 < (ug τ).im := fun τ => by
    rw [him]; exact mul_pos hk τ.im_pos
  have hY : ∀ τ : ℍ, (c : ℂ) * τ + d ≠ 0 := fun τ h => by
    have := hiu τ
    simp [ug, h] at this
  have hmain : ∀ τ : ℍ, (fn φ ∣[(2 : ℤ)] g) τ =
      (3 / 4 * ((M * n : ℕ) : ℂ) * (c : ℂ) ^ 2 * L ^ 2) * Th (hat (tw φ n j)) (ug τ) := by
    intro τ
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply]
    have hx : 2 * ((g • τ : ℍ) : ℂ) = -4 / (3 * ((M * n : ℕ) : ℂ) ^ 2 * ug τ) + 2 * (j : ℂ) / n := by
      rw [smul_coe]
      simp only [ug, L, j]
      rw [← hcdef, ← hadef, ← hbdef, ← hddef]
      have hy := hY τ
      have e : (a : ℂ) * τ + b = (a * ((c : ℂ) * τ + d) - 1) / c := by
        field_simp; linear_combination (-1 : ℂ) * hdetC
      rw [e, hnC]
      push_cast
      rw [hnC]
      generalize (c : ℂ) * τ + d = Y at hy
      field_simp
      ring
    rw [fn, hx, Th_twist, poisson _ (hiu τ), ← hcdef, ← hddef]
    have hy := hY τ
    simp only [ug]
    rw [zpow_neg]
    generalize Th (hat (tw φ n j)) _ = S
    generalize (c : ℂ) * τ + d = Y at hy
    have : Y ^ (2 : ℤ) = Y ^ 2 := by norm_cast
    rw [this]
    field_simp
  have ht : Tendsto (fun τ : ℍ => Th (hat (tw φ n j)) (ug τ)) UpperHalfPlane.atImInfty (𝓝 0) := by
    refine Th_tendsto _ ?_
    simp_rw [him]
    have : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
    exact this.const_mul_atTop hk
  have := ht.const_mul (3 / 4 * ((M * n : ℕ) : ℂ) * (c : ℂ) ^ 2 * L ^ 2)
  rw [mul_zero] at this
  exact this.congr fun τ => (hmain τ).symm

/-- Invariance hypothesis on the coefficients. -/
def Inv (φ : ZMod M × ZMod M → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → M.Coprime p → ∀ t : ZMod M × ZMod M, φ (p * t.1, p * t.2) = φ t

lemma slash_prime (φ : ZMod M × ZMod M → ℂ) (hφ : Inv φ) (g : SL(2, ℤ)) (p : ℕ) (hp : p.Prime)
    (h4 : p % 3 = 1) (ha : g 0 0 = p) (hc : (3 * M ^ 2 : ℤ) ∣ g 1 0) :
    fn φ ∣[(2 : ℤ)] g = fn φ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c1, hc1⟩ := hc
  have hdet := det_eq g
  rw [ha, hc1] at hdet
  have hcop : M.Coprime p := by
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨-(g 0 1 * (3 * M * c1)), g 1 1, by linear_combination hdet⟩
  ext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, fn, smul_coe, ha, hc1]
  have hi := inv_prime p h4 hcop φ (hφ p hp h4 hcop) hdet τ.im_pos
  have hy : 3 * (M : ℂ) ^ 2 * c1 * (τ : ℂ) + (g 1 1 : ℤ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
    rw [ModularGroup.denom_apply, hc1] at this
    push_cast at this
    exact this
  push_cast
  have hi' : Th φ (2 * (((p : ℂ) * τ + (g 0 1 : ℤ)) / (3 * M ^ 2 * c1 * τ + (g 1 1 : ℤ)))) =
    (3 * M ^ 2 * c1 * τ + (g 1 1 : ℤ)) ^ 2 * Th φ (2 * τ) := hi
  rw [hi', fn, zpow_neg]
  have e : ((3 * (M : ℂ) ^ 2 * c1 * τ + (g 1 1 : ℤ)) ^ (2 : ℤ)) = (3 * (M : ℂ) ^ 2 * c1 * τ + (g 1 1 : ℤ)) ^ 2 := by
    norm_cast
  rw [e]
  field_simp

lemma slash_pos (φ : ZMod M × ZMod M → ℂ) (hφ : Inv φ) (g : SL(2, ℤ)) (ha : g 0 0 % 3 = 1)
    (hc : (3 * M ^ 2 : ℤ) ∣ g 1 0) : fn φ ∣[(2 : ℤ)] g = fn φ := by
  by_cases hc0 : g 1 0 = 0
  · exact slash_c_zero φ g hc0
  have hdet := det_eq g
  let n : ℕ := (g 1 0).natAbs
  have : NeZero n := ⟨Int.natAbs_ne_zero.mpr hc0⟩
  have hu : IsUnit ((g 0 0 : ℤ) : ZMod n) := by
    refine IsUnit.of_mul_eq_one ((g 1 1 : ℤ) : ZMod n) ?_
    have h0 : ((g 1 0 : ℤ) : ZMod n) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natAbs_dvd.mpr dvd_rfl
    have := congrArg (Int.cast : ℤ → ZMod n) hdet
    push_cast at this
    rw [h0] at this
    simpa using this
  obtain ⟨p, -, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu 0
  have hd : (n : ℤ) ∣ p - g 0 0 := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; exact hpa.symm
  have hd' : g 1 0 ∣ p - g 0 0 := Int.natAbs_dvd.mp hd
  obtain ⟨k, hk⟩ := hd'
  have h4 : p % 3 = 1 := by
    obtain ⟨m, hm⟩ := hc
    rw [hm] at hk
    have : (p : ℤ) = g 0 0 + 3 * (M ^ 2 * m * k) := by linear_combination hk
    omega
  have e00 : (ModularGroup.T ^ k * g) 0 0 = p := by
    simp [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-1 : ℤ) * hk
  have e10 : (ModularGroup.T ^ k * g) 1 0 = g 1 0 := by
    simp [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← slash_Tz_mul φ k g]
  exact slash_prime φ hφ _ p hp h4 e00 (by rw [e10]; exact hc)

lemma slash_gamma0 (φ : ZMod M × ZMod M → ℂ) (hφ : Inv φ) (g : SL(2, ℤ))
    (hc : (3 * M ^ 2 : ℤ) ∣ g 1 0) : fn φ ∣[(2 : ℤ)] g = fn φ := by
  have hdet := det_eq g
  have hodd : g 0 0 % 3 = 1 ∨ g 0 0 % 3 = 2 := by
    obtain ⟨m, hm⟩ := hc
    rw [hm] at hdet
    have h2 : ¬ (3 : ℤ) ∣ g 0 0 := by
      rintro ⟨t, ht⟩
      rw [ht] at hdet
      have : (3 : ℤ) ∣ 1 := ⟨t * g 1 1 - g 0 1 * (M ^ 2 * m), by linear_combination (-1 : ℤ) * hdet⟩
      omega
    omega
  rcases hodd with h | h
  · exact slash_pos φ hφ g h hc
  · rw [← fn_slash_neg]
    refine slash_pos φ hφ (-g) ?_ ?_
    · simp; omega
    · simpa using hc

/-- The theta series with coefficients `φ` is a cusp form of weight two. -/
theorem cusp_form (φ : ZMod M × ZMod M → ℂ) (hφ : Inv φ) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = co φ n := by
  have : NeZero (3 * M ^ 2) := ⟨mul_ne_zero three_ne_zero (pow_ne_zero _ (NeZero.ne M))⟩
  let f : CuspForm ((CongruenceSubgroup.Gamma0 (3 * M ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    { toFun := fn φ
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hγ' : γ ∈ CongruenceSubgroup.Gamma0 (3 * M ^ 2) := hγ
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ'
        have := slash_gamma0 φ hφ γ (by push_cast at hγ'; exact hγ')
        rw [ModularForm.SL_slash] at this
        exact this
      holo' := fn_hol φ
      zero_at_cusps' := by
        intro c hc
        have hc' : IsCusp c (Matrix.SpecialLinearGroup.mapGL (R := ℤ) (n := Fin 2) ℝ).range :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
        intro γ _
        exact slash_zero_inf φ γ }
  exact ⟨f, fun n => fn_coeff φ n⟩

end Cusp

end EThSextic
namespace ESextic
open scoped QuadraticAlgebra

/- ### The Eisenstein integers -/

/-- The Eisenstein integers `x + y ω`, `ω² = -1 - ω`. -/
abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

lemma norm_sq (z : Eis) : z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma norm_nonneg (z : Eis) : 0 ≤ z.norm := by
  rw [norm_sq]; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma norm_eq_zero {z : Eis} (h : z.norm = 0) : z = 0 := by
  rw [norm_sq] at h
  have h1 : z.re ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (2 * z.re - z.im), sq_nonneg (2 * z.im - z.re)]
  have h2 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (2 * z.re - z.im), sq_nonneg (2 * z.im - z.re)]
  ext
  · exact pow_eq_zero_iff two_ne_zero |>.mp h1
  · exact pow_eq_zero_iff two_ne_zero |>.mp h2

lemma norm_pos {z : Eis} (h : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) (fun e => h (norm_eq_zero e.symm))

lemma norm_mul (z w : Eis) : (z * w).norm = z.norm * w.norm := map_mul _ _ _

lemma mul_star_eq (z : Eis) : z * star z = ((z.norm : ℤ) : Eis) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl

lemma natAbs_norm (z : Eis) : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := Int.natAbs_of_nonneg (norm_nonneg z)

lemma natCast_natAbs (z : Eis) : ((z.norm.natAbs : ℕ) : Eis) = ((z.norm : ℤ) : Eis) := by
  conv_rhs => rw [← natAbs_norm z]
  rw [Int.cast_natCast]

/-- Rounded division. -/
def rd (a n : ℤ) : ℤ := (2 * a + n) / (2 * n)

lemma rd_spec (a : ℤ) {n : ℤ} (hn : 0 < n) : -n ≤ 2 * (a - n * rd a n) ∧ 2 * (a - n * rd a n) ≤ n := by
  have h1 := Int.emod_add_mul_ediv (2 * a + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  unfold rd
  constructor <;> nlinarith

/-- Quotient. -/
def qu (x y : Eis) : Eis := ⟨rd (x * star y).re y.norm, rd (x * star y).im y.norm⟩

lemma rem_lt (x : Eis) {y : Eis} (hy : y ≠ 0) : (x - y * qu x y).norm < y.norm := by
  have hN := norm_pos hy
  have h1 := rd_spec (x * star y).re hN
  have h2 := rd_spec (x * star y).im hN
  have e : (x - y * qu x y) * star y = x * star y - ((y.norm : ℤ) : Eis) * qu x y := by
    rw [← mul_star_eq]; ring
  have e1 : ((x - y * qu x y) * star y).re = (x * star y).re - y.norm * rd (x * star y).re y.norm := by
    rw [e]; simp [qu]
  have e2 : ((x - y * qu x y) * star y).im = (x * star y).im - y.norm * rd (x * star y).im y.norm := by
    rw [e]; simp [qu]
  have e3 : (x - y * qu x y).norm * y.norm = ((x - y * qu x y) * star y).norm := by
    rw [norm_mul, QuadraticAlgebra.norm_star]
  rw [norm_sq ((x - y * qu x y) * star y), e1, e2] at e3
  generalize (x * star y).re - y.norm * rd (x * star y).re y.norm = e' at *
  generalize (x * star y).im - y.norm * rd (x * star y).im y.norm = f at *
  generalize (x - y * qu x y).norm = r at *
  generalize y.norm = N at *
  have he : 4 * e' ^ 2 ≤ N ^ 2 := by nlinarith
  have hf : 4 * f ^ 2 ≤ N ^ 2 := by nlinarith
  have hef : -(4 * e' * f) ≤ N ^ 2 := by nlinarith [sq_nonneg (e' + f)]
  by_contra hr
  push Not at hr
  nlinarith [mul_le_mul_of_nonneg_right hr hN.le, mul_pos hN hN]

/-- Division with remainder. -/
abbrev eucl : EuclideanDomain Eis :=
  { (inferInstance : CommRing Eis), (inferInstance : Nontrivial Eis) with
    quotient := qu
    quotient_zero := fun x => by
      show qu x 0 = 0
      ext <;> simp [qu, rd]
    remainder := fun x y => x - y * qu x y
    quotient_mul_add_remainder_eq := fun x y => by
      show y * qu x y + (x - y * qu x y) = x
      ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : Eis => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by
      show (x - y * qu x y).norm.natAbs < y.norm.natAbs
      have := rem_lt x hy
      have h1 := natAbs_norm (x - y * qu x y)
      have h2 := natAbs_norm y
      omega
    mul_left_not_lt := fun x y hy => by
      show ¬ (x * y).norm.natAbs < x.norm.natAbs
      rw [norm_mul, Int.natAbs_mul, not_lt]
      have : 0 < y.norm.natAbs := Int.natAbs_pos.mpr (norm_pos hy).ne'
      exact Nat.le_mul_of_pos_right _ this }

instance : IsDomain Eis := @EuclideanDomain.instIsDomain Eis eucl

instance : IsPrincipalIdealRing Eis := @EuclideanDomain.to_principal_ideal_domain Eis eucl

/-- The ring homomorphism sending `ω` to a root of `u² + u + 1`. -/
def homOf {A : Type*} [CommRing A] (u : A) (h : u ^ 2 + u + 1 = 0) : Eis →+* A where
  toFun z := z.re + z.im * u
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-(x.im : A) * y.im) * h

lemma homOf_apply {A : Type*} [CommRing A] (u : A) (h : u ^ 2 + u + 1 = 0) (z : Eis) :
    homOf u h z = z.re + z.im * u := rfl

/-- The cube root of unity. -/
def om : Eis := ⟨0, 1⟩

lemma om_rel : om ^ 2 + om + 1 = 0 := by decide

lemma om_cube : om ^ 3 = 1 := by decide

lemma star_om : star om = om ^ 2 := by decide

lemma eq_om (z : Eis) : z = (z.re : Eis) + (z.im : Eis) * om := by
  ext <;> simp [om]

lemma isUnit_of_norm {z : Eis} (h : z.norm = 1) : IsUnit z :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [h]; exact isUnit_one)

lemma norm_of_isUnit {z : Eis} (h : IsUnit z) : z.norm = 1 := by
  have h1 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
  rcases Int.isUnit_iff.mp h1 with h2 | h2
  · exact h2
  · have := norm_nonneg z; omega

lemma norm_of_assoc {z w : Eis} (h : Associated z w) : z.norm = w.norm := by
  obtain ⟨u, rfl⟩ := h
  rw [norm_mul, norm_of_isUnit u.isUnit, mul_one]

/- ### Primary elements -/

def Primary (z : Eis) : Prop := (3 : Eis) ∣ z - 1

lemma three_dvd (z : Eis) : (3 : Eis) ∣ z ↔ (3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.re, by simp⟩, ⟨t.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simp [ha]
    · simp [hb]

lemma primary_iff (z : Eis) : Primary z ↔ z.re % 3 = 1 ∧ z.im % 3 = 0 := by
  unfold Primary
  rw [three_dvd]
  simp
  omega

lemma primary_mul_iff {z w : Eis} (hz : Primary z) : Primary (z * w) ↔ Primary w := by
  have h : (3 : Eis) ∣ (z - 1) * w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z * w - 1 = (z - 1) * w + (w - 1) by ring, dvd_add_right h]

lemma primary_star {z : Eis} (hz : Primary z) : Primary (star z) := by
  rw [primary_iff] at hz ⊢
  simp
  omega

lemma primary_unit_eq_one {u : Eis} (h : Primary u) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  have hn := norm_of_isUnit hu
  rw [norm_sq] at hn
  have hi : 3 * u.im ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have h1 : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
  have h0 : u.im = 0 := by omega
  rw [h0] at hn
  have h2 : (u.re - 1) * (u.re + 1) = 0 := by linear_combination hn
  ext
  · simp only [QuadraticAlgebra.re_one]
    rcases mul_eq_zero.mp h2 with h | h <;> omega
  · simpa using h0

lemma primary_associated_eq {z w : Eis} (hz : Primary z) (hw : Primary w) (h : Associated z w) :
    z = w := by
  obtain ⟨u, rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma norm_mod (z : Eis) : z.norm % 3 = ((z.re + z.im) % 3) ^ 2 % 3 := by
  rw [norm_sq, show z.re ^ 2 - z.re * z.im + z.im ^ 2 = (z.re + z.im) ^ 2 + 3 * (-(z.re * z.im)) by ring,
    Int.add_mul_emod_self_left, sq, sq, Int.mul_emod]

lemma exists_primary_associate (z : Eis) (ho : z.norm % 3 ≠ 0) :
    ∃ w : Eis, Primary w ∧ Associated w z := by
  rw [norm_mod] at ho
  have hne : (z.re + z.im) % 3 ≠ 0 := fun h => ho (by rw [h]; norm_num)
  have ho' : IsUnit om := isUnit_of_norm (by decide)
  have ho2 : IsUnit (om ^ 2) := ho'.pow 2
  have orient (v : Eis) (hv : Associated v z) (hi : v.im % 3 = 0) (hr : v.re % 3 ≠ 0) :
      ∃ w : Eis, Primary w ∧ Associated w z := by
    by_cases hs : v.re % 3 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hs, hi⟩, hv⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · simp; omega
      · refine Associated.trans ?_ hv
        simpa using associated_mul_unit_left v (-1) (isUnit_neg.mpr isUnit_one)
  have e1 : (z * om).im = z.re - z.im ∧ (z * om).re = -z.im := by
    simp [om]; ring
  have e2 : (z * om ^ 2).im = - z.re ∧ (z * om ^ 2).re = z.im - z.re := by
    rw [sq, ← mul_assoc]
    have h1 : (z * om * om).im = (z * om).re - (z * om).im ∧ (z * om * om).re = -(z * om).im := by
      generalize z * om = y
      simp [om]; ring
    rw [h1.1, h1.2, e1.1, e1.2]
    constructor <;> ring
  by_cases h0 : z.im % 3 = 0
  · exact orient z (Associated.refl z) h0 (by omega)
  by_cases h1 : z.re % 3 = 0
  · exact orient (z * om ^ 2) (associated_mul_unit_left z _ ho2) (by rw [e2.1]; omega) (by rw [e2.2]; omega)
  · refine orient (z * om) (associated_mul_unit_left z _ ho') ?_ (by rw [e1.2]; omega)
    rw [e1.1]
    rcases (show z.re % 3 = 1 ∨ z.re % 3 = 2 by omega) with h | h <;>
      rcases (show z.im % 3 = 1 ∨ z.im % 3 = 2 by omega) with h' | h' <;> omega

lemma primary_norm {z : Eis} (h : Primary z) : z.norm % 3 = 1 := by
  rw [norm_mod]
  have := (primary_iff _).mp h
  rw [show (z.re + z.im) % 3 = 1 by omega]; norm_num

lemma coprime_of_norms {z w : Eis} (hc : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have h := hc.isCoprime.map (Int.castRingHom Eis)
  have hz : z ∣ (z.norm.natAbs : Eis) := by
    rw [natCast_natAbs, ← mul_star_eq]
    exact dvd_mul_right _ _
  have hw : w ∣ (w.norm.natAbs : Eis) := by
    rw [natCast_natAbs, ← mul_star_eq]
    exact dvd_mul_right _ _
  apply IsCoprime.of_isCoprime_of_dvd_right _ hw
  apply IsCoprime.of_isCoprime_of_dvd_left _ hz
  simpa using h

lemma norm_dvd_sq {z : Eis} {m : ℕ} (h : z ∣ (m : Eis)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.norm.natAbs, ?_⟩
  have he := congrArg (fun t : Eis => t.norm.natAbs) hw
  simpa [sq, Int.natAbs_mul] using he

lemma scalar_split {a b m n : ℕ} (h : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m := by
  apply Nat.dvd_antisymm
  · apply ((h.pow_left 2).coprime_dvd_left ha).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply ((h.pow_right 2).coprime_dvd_right hb).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _

lemma primary_factor {z : Eis} {m n : ℕ} (hz : Primary z) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : Eis, Primary v ∧ Primary w ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
  have hd : z ∣ (m : Eis)*(n : Eis) := by
    rw [← Nat.cast_mul, ← hn, natCast_natAbs, ← mul_star_eq]
    exact dvd_mul_right _ _
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  simp only [norm_mul, Int.natAbs_mul] at hn
  have hvm := scalar_split hc (norm_dvd_sq hv) (norm_dvd_sq hw) hn
  have hwn := scalar_split hc.symm (norm_dvd_sq hw) (norm_dvd_sq hv)
    (by simpa only [mul_comm] using hn)
  have ho := primary_norm hz
  rw [norm_mul, Int.mul_emod] at ho
  have hvodd : v.norm % 3 ≠ 0 := by
    intro e
    simp [e] at ho
  obtain ⟨t,ht,htv⟩ := exists_primary_associate v hvodd
  have htvn := norm_of_assoc htv
  obtain ⟨u,hu⟩ := htv
  have he : v*w = t*(u*w) := by rw [← hu, mul_assoc]
  have hwu := (primary_mul_iff ht).mp (he ▸ hz)
  have hun := norm_of_isUnit u.isUnit
  refine ⟨t, u*w, ht, hwu, by simpa only [htvn] using hvm, ?_, he⟩
  simpa only [norm_mul, hun, one_mul] using hwn

lemma primary_factor_unique {v w v' w' : Eis} (hv : Primary v) (hv' : Primary v')
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; simp [e] at hv; have := primary_norm hv; simp at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : Eis | Primary z ∧ z.norm.natAbs = n}.Finite := by
  let box := Set.Icc (-(2*(n:ℤ)+2)) (2*(n:ℤ)+2)
  have hf : box.Finite := Set.finite_Icc _ _
  apply ((hf.prod hf).image (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : Eis))).subset
  rintro ⟨a,b⟩ ⟨-, hn⟩
  have h := natAbs_norm (⟨a,b⟩ : Eis)
  rw [hn, norm_sq] at h
  change (n:ℤ) = a^2 - a*b + b^2 at h
  refine ⟨(a,b), ⟨?_,?_⟩,rfl⟩
  · constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg (2*b-a),sq_nonneg a]
  · constructor <;> nlinarith [sq_nonneg (b-1),sq_nonneg (b+1),sq_nonneg b,sq_nonneg a]

noncomputable def shell (n : ℕ) : Finset Eis := (shell_finite n).toFinset

lemma mem_shell {z : Eis} {n : ℕ} : z ∈ shell n ↔ Primary z ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset

lemma norm_product (z : Eis) : z * star z = (z.norm.natAbs : Eis) := by
  rw [natCast_natAbs, ← mul_star_eq]

lemma unit_of_norm_one {z : Eis} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply isUnit_of_norm
  have h' := natAbs_norm z
  simpa [h] using h'.symm

lemma norm_prime {z : Eis} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := norm_of_isUnit hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))

lemma mem_shell_image {r : Eis} {p n : ℕ} (hr : Primary r) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : Eis) :
    z ∈ (shell n).image (r * ·) ↔ z ∈ shell (p*n) ∧ r ∣ z := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw, hwn⟩ := mem_shell.mp hw
    exact ⟨mem_shell.mpr ⟨(primary_mul_iff hr).mpr hw, by simp [Int.natAbs_mul, hrn, hwn]⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨hz, w, rfl⟩
    obtain ⟨hz, hn⟩ := mem_shell.mp hz
    simp only [norm_mul, Int.natAbs_mul, hrn] at hn
    exact Finset.mem_image.mpr ⟨w, mem_shell.mpr ⟨(primary_mul_iff hr).mp hz,
      Nat.eq_of_mul_eq_mul_left hp hn⟩, rfl⟩

lemma norm_dvd_by_prime {p : ℕ} {r z : Eis} (hr : Prime r) (hrp : r ∣ (p : Eis))
    (hz : p ∣ z.norm.natAbs) : r ∣ z ∨ star r ∣ z := by
  have h : r ∣ z * star z := (norm_product z).symm ▸ hrp.trans (Nat.cast_dvd_cast hz)
  rcases hr.dvd_mul.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha⟩ := h
    right
    exact ⟨star a, by simpa [mul_comm] using congrArg star ha⟩

lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : Eis} (hz : z ∈ shell p) :
    shell p = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ shell p := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hwn⟩ := mem_shell.mp hw
    have hwprim := norm_prime hp hwn
    have hzprim := norm_prime hp hn
    have hstprim := norm_prime hp (mem_shell.mp hstar).2
    have H : w ∣ z * star z := by
      rw [mul_star_eq, ← natCast_natAbs, hn, ← hwn,
        natCast_natAbs, ← mul_star_eq]
      exact dvd_mul_right _ _
    rcases hwprim.dvd_or_dvd H with h | h
    · have := primary_associated_eq hwP hzP (hwprim.associated_of_dvd hzprim h)
      simp [this]
    · have := primary_associated_eq hwP (primary_star hzP)
        (hwprim.associated_of_dvd hstprim h)
      simp [this]
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> assumption

lemma distinct_star_of_prime {p : ℕ} (hp : p.Prime) {z : Eis} (hn : z.norm.natAbs = p) :
    z ≠ star z := by
  intro e
  have h := congrArg QuadraticAlgebra.im e
  change z.im = -z.im at h
  have hi : z.im = 0 := by omega
  rw [norm_sq, hi, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Int.natAbs_pow] at hn
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (show (z.re.natAbs ^ 2).Prime by rwa [hn])


/-- Multiplicativity on primary elements. -/
def PM (g : Eis → Eis) : Prop :=
  ∀ v w, Primary v → Primary w → g (v * w) = g v * g w

/-- Weighted sum over a shell (`mass` of the source with weights). -/
noncomputable def mass (g : Eis → Eis) (n : ℕ) : Eis := ∑ z ∈ shell n, g z

variable {g : Eis → Eis}

theorem mass_mul (hg : PM g) {m n : ℕ} (hc : m.Coprime n) : mass g (m*n) = mass g m * mass g n := by
  classical
  unfold mass
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1*p.2)
  · rintro ⟨v,w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨hvp,hvn⟩ := mem_shell.mp hv
    obtain ⟨hwp,hwn⟩ := mem_shell.mp hw
    exact mem_shell.mpr ⟨(primary_mul_iff hvp).mpr hwp, by simp [hvn,hwn,Int.natAbs_mul,mul_comm]⟩
  · rintro ⟨v,w⟩ hvw ⟨v',w'⟩ hvw' he
    simp only [Finset.mem_product,mem_shell] at hvw hvw'
    have h := primary_factor_unique hvw.1.1 hvw'.1.1 (by simpa only [hvw.1.2,hvw.2.2] using hc.symm)
      (hvw.1.2.trans hvw'.1.2.symm) (hvw.2.2.trans hvw'.2.2.symm) he
    exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    obtain ⟨v,w,hv,hw,hvm,hwn,he⟩ := primary_factor hP hc.symm (by simpa only [mul_comm] using hn)
    exact ⟨(v,w),Finset.mem_product.mpr ⟨mem_shell.mpr ⟨hv,hvm⟩,mem_shell.mpr ⟨hw,hwn⟩⟩,he.symm⟩
  · rintro ⟨v, w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    rw [hg v w (mem_shell.mp hv).1 (mem_shell.mp hw).1, mul_comm]

lemma shell_sum_image (hg : PM g) (r : Eis) (hr : r ≠ 0) (hP : Primary r) (n : ℕ) :
    ∑ z ∈ (shell n).image (r * ·), g z = g r * mass g n := by
  rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hr h), mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z hz => hg r z hP (mem_shell.mp hz).1

open Finset in
lemma split_recurrence (hg : PM g) {r : Eis} {p : ℕ} (hp : p.Prime) (hr : r ∈ shell p)
    (hne : r ≠ star r) (k : ℕ) :
    mass g (p^(k+2)) = (g r + g (star r)) * mass g (p^(k+1)) - g r * g (star r) * mass g (p^k) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : Eis) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := (shell (p^(k+1))).image (r * ·)
  let C := (shell (p^(k+1))).image (star r * ·)
  have hmB (z : Eis) : z ∈ B ↔ z ∈ shell (p^(k+2)) ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : Eis) : z ∈ C ↔ z ∈ shell (p^(k+2)) ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = shell (p^(k+2)) := by
    ext z
    rw [mem_union,hmB,hmC]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hnz := (mem_shell.mp hz).2
      rcases norm_dvd_by_prime hprime (fact ▸ dvd_mul_right r (star r)) (z := z)
          (by rw [hnz]; exact dvd_pow_self p (by omega)) with hv | hv
      · exact Or.inl ⟨hz,hv⟩
      · exact Or.inr ⟨hz,hv⟩
  have hpP : Primary (p : Eis) := fact ▸ (primary_mul_iff hP).mpr hPs
  have hInt : B ∩ C = (shell (p^k)).image ((p : Eis) * ·) := by
    have hpn : (p : Eis).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
    ext z
    rw [mem_inter,hmB,hmC,mem_shell_image hpP hpn (pow_pos hp.pos 2), ← pow_add,
        add_comm 2 k]
    constructor
    · rintro ⟨⟨hz, a, rfl⟩, _, h⟩
      obtain ⟨w, rfl⟩ := (hsprime.dvd_mul.mp h).resolve_left hno
      exact ⟨hz, w, by rw [← fact, mul_assoc]⟩
    · rintro ⟨hz, h⟩
      rw [← fact] at h
      exact ⟨⟨hz,(dvd_mul_right _ _).trans h⟩,hz,(dvd_mul_left _ _).trans h⟩
  have eqn := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := g)
  rw [hUnion, hInt, shell_sum_image hg _ (Nat.cast_ne_zero.mpr hp.ne_zero) hpP] at eqn
  change mass g _ + _ = _ + _ at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image hg _ hprime.ne_zero hP, shell_sum_image hg _ hsprime.ne_zero hPs, ← fact,
    hg _ _ hP hPs] at eqn
  linear_combination eqn

lemma primary_neg_inert {p : ℕ} (h3 : p % 3 = 2) : Primary (-(p : Eis)) := by
  rw [primary_iff]
  simp
  omega

lemma inert_dvd {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (z : Eis) (h : p ∣ z.norm.natAbs) :
    (p : Eis) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (p : ℤ) ∣ z.norm := by rw [← natAbs_norm]; exact_mod_cast h
  have h0 : (z.re : ZMod p) ^ 2 - z.re * z.im + (z.im : ZMod p) ^ 2 = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, norm_sq] at hn
    push_cast at hn
    exact hn
  have hb : (z.im : ZMod p) = 0 := by
    by_contra hb
    set t : ZMod p := -(z.re : ZMod p) / z.im with ht
    have h1 : t ^ 2 + t + 1 = 0 := by
      rw [ht]; field_simp; linear_combination h0
    have h2 : t ^ 3 = 1 := by linear_combination (t - 1) * h1
    have h3' : (3 : ZMod p) ≠ 0 := by
      intro h
      have : (p : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
      omega
    have h4 : t ≠ 1 := by
      intro h; rw [h] at h1; apply h3'; linear_combination h1
    have h5 : t ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
    have h6 : orderOf t = 3 := orderOf_eq_prime h2 h4
    have h7 : t ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h5
    have h8 := orderOf_dvd_of_pow_eq_one h7
    rw [h6] at h8
    have := hp.two_le
    omega
  have ha : (z.re : ZMod p) = 0 := by
    rw [hb] at h0
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h0)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨⟨a, b⟩, ?_⟩
  ext
  · simp [ha]
  · simp [hb]

lemma inert_shell {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) : shell p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨_,hn⟩ := mem_shell.mp hz
  obtain ⟨a,ha⟩ := inert_dvd hp h3 z (hn ▸ dvd_rfl)
  have h : p^2 ∣ p := by
    refine ⟨a.norm.natAbs, ?_⟩
    rw [ha] at hn
    simpa [sq, Int.natAbs_mul] using hn.symm
  have := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]

lemma inert_recurrence (hg : PM g) {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (k : ℕ) :
    mass g (p^(k+2)) = g (-(p : Eis)) * mass g (p^k) := by
  classical
  have hP := primary_neg_inert h3
  have hN : (-(p : Eis)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have hi : shell (p^(k+2)) = (shell (p^k)).image ((-(p : Eis)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply inert_dvd hp h3
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  conv_lhs => rw [mass, hi]
  exact shell_sum_image hg _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hP _

lemma mass_one (h1 : g 1 = 1) : mass g 1 = 1 := by
  have : shell 1 = {1} := by
    ext z
    rw [mem_shell, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hn⟩
      exact primary_unit_eq_one h (unit_of_norm_one hn)
    · rintro rfl
      exact ⟨(primary_iff _).mpr (by decide), by simp⟩
  rw [mass, this, Finset.sum_singleton, h1]

end ESextic
namespace ESextic
open scoped QuadraticAlgebra

/- ### Cube roots of unity -/

/-- Zero or a cube root of unity. -/
def Uo (z : Eis) : Prop := z = 0 ∨ z = 1 ∨ z = om ∨ z = om ^ 2

lemma om_four : om ^ 4 = om := by decide

lemma uo_mul {a b : Eis} (ha : Uo a) (hb : Uo b) : Uo (a * b) := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> unfold Uo <;> decide

lemma uo_star {a : Eis} (ha : Uo a) : Uo (star a) := by
  rcases ha with rfl | rfl | rfl | rfl <;> unfold Uo <;> decide

lemma uo_star_mul {a : Eis} (ha : Uo a) (h0 : a ≠ 0) : star a * a = 1 := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  all_goals decide

lemma uo_star_eq {a : Eis} (ha : Uo a) : star a = a ^ 2 := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide

lemma uo_cube {a : Eis} (ha : Uo a) (h0 : a ≠ 0) : a ^ 3 = 1 := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  all_goals decide

lemma uo_pow {a : Eis} (ha : Uo a) (n : ℕ) : Uo (a ^ n) := by
  induction n with
  | zero => right; left; rw [pow_zero]
  | succ n ih => rw [pow_succ]; exact uo_mul ih ha

section Lift
variable {F : Type*} [Field F] (r : Eis →+* F)

lemma r_om : r om ^ 2 + r om + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one r, ← map_add, om_rel, map_zero]

lemma uo_inj (h3 : (3 : F) ≠ 0) {a b : Eis} (ha : Uo a) (hb : Uo b) (h : r a = r b) : a = b := by
  have hi := r_om r
  have t0 : r om ≠ 0 := fun h => by rw [h] at hi; norm_num at hi
  have t1 : r om ≠ 1 := fun h => by rw [h] at hi; exact h3 (by linear_combination hi)
  have t2 : r om ^ 2 ≠ 1 := fun h => by
    have e : r om = -2 := by linear_combination hi - h
    rw [e] at h; exact h3 (by linear_combination h)
  have t3 : r om ^ 2 ≠ 0 := pow_ne_zero _ t0
  have t4 : r om ≠ r om ^ 2 := fun h => by
    have e : r om * (r om - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp e with e | e
    · exact t0 e
    · exact t1 (by linear_combination e)
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp only [map_zero, map_one, map_pow] at h
       first
       | exact one_ne_zero h
       | exact one_ne_zero h.symm
       | exact t0 h
       | exact t0 h.symm
       | exact t1 h
       | exact t1 h.symm
       | exact t2 h
       | exact t2 h.symm
       | exact t3 h
       | exact t3 h.symm
       | exact t4 h
       | exact t4 h.symm)

open Classical in
/-- The cube root of unity (or zero) with a given image. -/
noncomputable def lift (x : F) : Eis :=
  if h : ∃ u, Uo u ∧ r u = x then h.choose else 0

lemma lift_uo (x : F) : Uo (lift r x) := by
  unfold lift
  split_ifs with h
  · exact h.choose_spec.1
  · exact Or.inl rfl

/-- Elements with a lift. -/
def HL (x : F) : Prop := x = 0 ∨ x ^ 3 = 1

lemma hl_mul {x y : F} (hx : HL x) (hy : HL y) : HL (x * y) := by
  rcases hx with rfl | hx
  · left; ring
  rcases hy with rfl | hy
  · left; ring
  · right; rw [mul_pow, hx, hy, one_mul]

lemma r_lift {x : F} (hx : HL x) : r (lift r x) = x := by
  have h : ∃ u, Uo u ∧ r u = x := by
    rcases hx with rfl | hx
    · exact ⟨0, Or.inl rfl, map_zero r⟩
    · have hi := r_om r
      have : (x - 1) * ((x - r om) * (x - r om ^ 2)) = 0 := by
        linear_combination hx + (-(x - 1) * x + (x - 1) * (r om - 1)) * hi
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨1, by simp [Uo], by rw [map_one]; linear_combination -h⟩
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨om, by simp [Uo], by linear_combination -h⟩
      · exact ⟨om ^ 2, by simp [Uo], by rw [map_pow]; linear_combination -h⟩
  rw [lift, dif_pos h]
  exact h.choose_spec.2

lemma lift_eq (h3 : (3 : F) ≠ 0) {x : F} {u : Eis} (hu : Uo u) (h : r u = x) : lift r x = u := by
  have hx : HL x := by
    rw [← h]
    by_cases h0 : u = 0
    · left; rw [h0, map_zero]
    · right; rw [← map_pow, uo_cube hu h0, map_one]
  exact uo_inj r h3 (lift_uo r x) hu ((r_lift r hx).trans h.symm)

lemma lift_mul (h3 : (3 : F) ≠ 0) {x y : F} (hx : HL x) (hy : HL y) : lift r (x * y) = lift r x * lift r y :=
  lift_eq r h3 (uo_mul (lift_uo r x) (lift_uo r y)) (by rw [map_mul, r_lift r hx, r_lift r hy])

lemma lift_one (h3 : (3 : F) ≠ 0) : lift r 1 = 1 := lift_eq r h3 (by simp [Uo]) (map_one r)

lemma lift_zero (h3 : (3 : F) ≠ 0) : lift r 0 = 0 := lift_eq r h3 (by simp [Uo]) (map_zero r)

end Lift

/- ### The cubic character attached to a cube root of unity modulo `p` -/

section Chi
variable {p : ℕ} [Fact p.Prime]

/-- Reduction sending `ω` to `ρ`. -/
abbrev rr (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) : Eis →+* ZMod p := homOf ρ h

lemma rr_apply (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) (z : Eis) : rr ρ h z = z.re + z.im * ρ := rfl

lemma rr_om (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) : rr ρ h om = ρ := by simp [rr_apply, om]

lemma three_k (h3 : p % 3 = 1) : 3 * ((p - 1) / 3) = p - 1 ∧ 0 < (p - 1) / 3 := by
  have := (Fact.out : p.Prime).two_le
  omega

lemma hl_pow (h3 : p % 3 = 1) (x : ZMod p) : HL (x ^ ((p - 1) / 3)) := by
  by_cases hx : x = 0
  · left; rw [hx, zero_pow (three_k h3).2.ne']
  · right
    rw [← pow_mul, mul_comm, (three_k h3).1, ZMod.pow_card_sub_one_eq_one hx]

/-- The cubic character. -/
noncomputable def chi (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) : MulChar (ZMod p) Eis where
  toFun x := lift (rr ρ h) (x ^ ((p - 1) / 3))
  map_one' := by rw [one_pow, lift_one _ (EThSextic.three_ne h3)]
  map_mul' x y := by rw [mul_pow, lift_mul _ (EThSextic.three_ne h3) (hl_pow h3 x) (hl_pow h3 y)]
  map_nonunit' x hx := by
    have : x = 0 := by simpa using hx
    show lift _ _ = 0
    rw [this, zero_pow (three_k h3).2.ne', lift_zero _ (EThSextic.three_ne h3)]

variable (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0)

lemma chi_uo (x : ZMod p) : Uo (chi h3 ρ h x) := lift_uo _ _

lemma r_chi (x : ZMod p) : rr ρ h (chi h3 ρ h x) = x ^ ((p - 1) / 3) := r_lift _ (hl_pow h3 x)

lemma chi_eq {x : ZMod p} {u : Eis} (hu : Uo u) (hr : rr ρ h u = x ^ ((p - 1) / 3)) :
    chi h3 ρ h x = u := lift_eq _ (EThSextic.three_ne h3) hu hr

lemma chi_ne {x : ZMod p} (hx : x ≠ 0) : chi h3 ρ h x ≠ 0 := by
  intro e
  have := r_chi h3 ρ h x
  rw [e, map_zero] at this
  exact pow_ne_zero _ hx this.symm

lemma chi_star_mul {x : ZMod p} (hx : x ≠ 0) : star (chi h3 ρ h x) * chi h3 ρ h x = 1 :=
  uo_star_mul (chi_uo h3 ρ h x) (chi_ne h3 ρ h hx)

lemma conj_h (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) : (ρ ^ 2) ^ 2 + ρ ^ 2 + 1 = 0 := by
  linear_combination (ρ ^ 2 - ρ + 1) * h

lemma rr_conj (z : Eis) : rr (ρ ^ 2) (conj_h ρ h) z = rr ρ h (star z) := by
  rw [rr_apply, rr_apply]
  simp
  linear_combination (z.im : ZMod p) * h

lemma chi_conj (x : ZMod p) : chi h3 (ρ ^ 2) (conj_h ρ h) x = star (chi h3 ρ h x) :=
  chi_eq h3 _ _ (uo_star (chi_uo h3 ρ h x)) (by rw [rr_conj ρ h, star_star, r_chi])

lemma chi_cube : chi h3 ρ h ^ 3 = 1 := by
  refine MulChar.ext fun x => ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply x.isUnit, uo_cube (chi_uo _ _ _ _) (chi_ne h3 ρ h x.ne_zero)]

include h3 in
lemma exists_not_cube : ∃ x : ZMod p, x ≠ 0 ∧ x ^ ((p - 1) / 3) ≠ 1 := by
  by_contra hne
  push Not at hne
  have h1 : ∀ x : (ZMod p)ˣ, x ^ ((p - 1) / 3) = 1 := fun x => by
    ext; rw [Units.val_pow_eq_pow_val, hne _ x.ne_zero, Units.val_one]
  have h2 := Monoid.exponent_dvd_of_forall_pow_eq_one h1
  rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at h2
  have := Nat.le_of_dvd (three_k h3).2 h2
  have := three_k (p := p) h3
  omega

lemma chi_ne_one : chi h3 ρ h ≠ 1 := by
  intro e
  obtain ⟨x, hx, hx1⟩ := exists_not_cube (p := p) h3
  have := r_chi h3 ρ h x
  rw [e, MulChar.one_apply (Ne.isUnit hx), map_one] at this
  exact hx1 this.symm

lemma chi_inv : (chi h3 ρ h)⁻¹ = chi h3 ρ h * chi h3 ρ h := by
  have := chi_cube h3 ρ h
  rw [inv_eq_iff_mul_eq_one, ← this, pow_succ', sq]

lemma chi_sq_ne : chi h3 ρ h * chi h3 ρ h ≠ 1 := by
  rw [← chi_inv]
  simpa using chi_ne_one h3 ρ h

/-- The normalised Jacobi sum. -/
noncomputable def pj : Eis := -jacobiSum (chi h3 ρ h) (chi h3 ρ h)

lemma chi_inv_apply (x : ZMod p) : (chi h3 ρ h)⁻¹ x = star (chi h3 ρ h x) := by
  rw [chi_inv, MulChar.mul_apply, uo_star_eq (chi_uo h3 ρ h x), sq]

lemma star_pj : star (pj h3 ρ h) = pj h3 (ρ ^ 2) (conj_h ρ h) := by
  rw [pj, pj, star_neg, jacobiSum, jacobiSum, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', chi_conj, chi_conj]

lemma toC_rel : (-1 / 2 + EThSextic.r3 / 2 * Complex.I) ^ 2 + (-1 / 2 + EThSextic.r3 / 2 * Complex.I) + 1 = 0 := by
  linear_combination (Complex.I ^ 2 / 4) * EThSextic.r3_sq + (3 / 4 : ℂ) * Complex.I_sq

/-- The complex embedding. -/
noncomputable abbrev toC : Eis →+* ℂ := homOf (-1 / 2 + EThSextic.r3 / 2 * Complex.I) toC_rel

lemma toC_inj : Function.Injective toC := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : toC (z * star z) = 0 := by rw [map_mul, hz, zero_mul]
  rw [mul_star_eq, map_intCast] at h1
  exact norm_eq_zero (by exact_mod_cast h1)

lemma pj_mul_star : pj h3 ρ h * star (pj h3 ρ h) = p := by
  have hinj := toC_inj
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  let c := toC
  have hne : ∀ χ : MulChar (ZMod p) Eis, χ ≠ 1 → χ.ringHomComp c ≠ 1 := fun χ hχ =>
    (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ
  have hn := jacobiSum_mul_jacobiSum_inv (F' := ℂ) hc (hne _ (chi_ne_one h3 ρ h)) (hne _ (chi_ne_one h3 ρ h))
    (by rw [← MulChar.ringHomComp_mul]; exact hne _ (chi_sq_ne h3 ρ h))
  have hinv : ∀ χ : MulChar (ZMod p) Eis, (χ.ringHomComp c)⁻¹ = χ⁻¹.ringHomComp c := fun χ => by
    rw [inv_eq_iff_mul_eq_one, ← MulChar.ringHomComp_mul, mul_inv_cancel]
    refine MulChar.ext fun x => ?_
    rw [MulChar.one_apply x.isUnit, MulChar.ringHomComp_apply, MulChar.one_apply x.isUnit, map_one]
  rw [hinv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
    ← map_mul] at hn
  have e : jacobiSum (chi h3 ρ h) (chi h3 ρ h) * jacobiSum (chi h3 ρ h)⁻¹ (chi h3 ρ h)⁻¹ = (p : Eis) :=
    hinj (by rw [hn, map_natCast])
  rw [← e, pj, star_neg, neg_mul_neg, jacobiSum, jacobiSum, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', chi_inv_apply, chi_inv_apply]

lemma pj_norm : (pj h3 ρ h).norm = p := by
  have := pj_mul_star h3 ρ h
  rw [mul_star_eq] at this
  have := congrArg QuadraticAlgebra.re this
  simpa using this

lemma uo_sub_one {u : Eis} (hu : Uo u) (h0 : u ≠ 0) : (⟨1, -1⟩ : Eis) ∣ u - 1 := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact ⟨0, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨⟨-1, -1⟩, by decide⟩

lemma pj_primary : Primary (pj h3 ρ h) := by
  have hs : ∀ x : ZMod p, (3 : Eis) ∣ (chi h3 ρ h x - 1) * (chi h3 ρ h (1 - x) - 1) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    by_cases hx1 : 1 - x = 0
    · have : x = 1 := by linear_combination -hx1
      simp [this]
    · have h1 := uo_sub_one (chi_uo h3 ρ h x) (chi_ne h3 ρ h hx)
      have h2 := uo_sub_one (chi_uo h3 ρ h (1 - x)) (chi_ne h3 ρ h hx1)
      exact (show (3 : Eis) ∣ ⟨1, -1⟩ * ⟨1, -1⟩ from ⟨-om, by decide⟩).trans (mul_dvd_mul h1 h2)
  have hsum := Finset.dvd_sum (s := Finset.univ) fun x _ => hs x
  have e : ∑ x : ZMod p, (chi h3 ρ h x - 1) * (chi h3 ρ h (1 - x) - 1) =
      jacobiSum (chi h3 ρ h) (chi h3 ρ h) + p := by
    have e1 := MulChar.sum_eq_zero_of_ne_one (chi_ne_one h3 ρ h)
    have e3 : ∑ x : ZMod p, chi h3 ρ h (1 - x) = 0 := by
      rw [← e1]
      exact Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (fun x => chi h3 ρ h x)
    have e4 : ∀ x : ZMod p, (chi h3 ρ h x - 1) * (chi h3 ρ h (1 - x) - 1) =
        chi h3 ρ h x * chi h3 ρ h (1 - x) - chi h3 ρ h x - chi h3 ρ h (1 - x) + 1 := fun x => by ring
    simp_rw [e4, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e3]
    simp [jacobiSum, ZMod.card]
  rw [e] at hsum
  unfold Primary
  have hp3 : (3 : Eis) ∣ (p : Eis) - 1 := by
    refine ⟨((p / 3 : ℕ) : Eis), ?_⟩
    have : p = 3 * (p / 3) + 1 := by omega
    have h' : (p : Eis) = 3 * ((p / 3 : ℕ) : Eis) + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → Eis) this
    rw [h']; ring
  have : pj h3 ρ h - 1 = ((p : Eis) - 1) - (jacobiSum (chi h3 ρ h) (chi h3 ρ h) + p) := by
    rw [pj]; ring
  rw [this]
  exact dvd_sub hp3 hsum

lemma pj_mem : pj h3 ρ h ∈ shell p := mem_shell.mpr ⟨pj_primary h3 ρ h, by rw [pj_norm]; simp⟩

lemma r_pj : rr ρ h (pj h3 ρ h) = 0 := by
  have hk := three_k (p := p) h3
  set k := (p - 1) / 3 with hkdef
  rw [pj, map_neg, neg_eq_zero, jacobiSum, map_sum]
  have e : ∀ x : ZMod p, rr ρ h (chi h3 ρ h x * chi h3 ρ h (1 - x)) =
      ∑ j ∈ Finset.range (k + 1), ((-1) ^ j * ((k).choose j : ZMod p)) * x ^ (k + j) := by
    intro x
    rw [map_mul, r_chi, r_chi, show (1 - x) = -x + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, neg_pow, pow_add]; ring
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
  rw [ZMod.card]
  have := Finset.mem_range.mp hj
  omega

end Chi

end ESextic
namespace ESextic
open scoped QuadraticAlgebra

/- ### The cubic symbol of a prime `q ≠ 3`, by Gauss sums in characteristic `q` -/

section Cub
variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K q] (σ : Eis →+* K)

lemma sig_eq (z : Eis) : σ z = z.re + z.im * σ om := by
  conv_lhs => rw [eq_om z]
  rw [map_add, map_mul, map_intCast, map_intCast]

lemma sig_star (z : Eis) : σ (star z) = z.re + z.im * σ om ^ 2 := by
  have : star z = (z.re : Eis) + (z.im : Eis) * om ^ 2 := by
    conv_lhs => rw [eq_om z]
    rw [star_add, star_mul', star_om, star_intCast, star_intCast]
  rw [this, map_add, map_mul, map_intCast, map_intCast, map_pow]

lemma sig_om_cube : σ om ^ 3 = 1 := by
  rw [← map_pow, om_cube, map_one]

lemma frob (z : Eis) : σ z ^ q = z.re + z.im * σ om ^ q := by
  have : σ z ^ q = frobenius K q (σ z) := rfl
  rw [this, sig_eq, map_add, map_mul, map_intCast, map_intCast]
  rfl

lemma frob1 (hq : q % 3 = 1) (z : Eis) : σ z ^ q = σ z := by
  rw [frob, sig_eq σ z]
  congr 2
  obtain ⟨m, hm⟩ : ∃ m, q = 3 * m + 1 := ⟨q / 3, by omega⟩
  rw [hm, pow_succ, pow_mul, sig_om_cube, one_pow, one_mul]

lemma frob2 (hq : q % 3 = 2) (z : Eis) : σ z ^ q = σ (star z) := by
  rw [frob, sig_star σ z]
  congr 2
  obtain ⟨m, hm⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
  rw [hm, pow_add, pow_mul, sig_om_cube, one_pow, one_mul]

/-- The basic quantity. -/
def YY (z : Eis) : K := σ z ^ 2 * σ (star z)

lemma YY_mul (z w : Eis) : YY σ (z * w) = YY σ z * YY σ w := by
  simp only [YY, map_mul, star_mul']; ring

lemma YY_int (k : ℤ) : YY σ (k : Eis) = (k : K) ^ 3 := by
  simp only [YY, star_intCast, map_intCast]; ring

lemma YY_om : YY σ om = σ om := by
  rw [YY, ← map_pow, ← map_mul]; congr 1

lemma YY_zero {z : Eis} (hz : (q : ℤ) ∣ z.norm) : YY σ z = 0 := by
  have : σ z * σ (star z) = 0 := by
    rw [← map_mul, mul_star_eq, map_intCast]
    exact (CharP.intCast_eq_zero_iff K q _).mpr hz
  rw [YY, show σ z ^ 2 * σ (star z) = σ z * (σ z * σ (star z)) by ring, this, mul_zero]

lemma sig_per {z w : Eis} (h : (q : Eis) ∣ z - w) : σ z = σ w := by
  obtain ⟨t, ht⟩ := h
  have := congrArg σ ht
  rw [map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at this
  exact sub_eq_zero.mp this

lemma star_dvd {z w : Eis} (h : (q : Eis) ∣ z - w) : (q : Eis) ∣ star z - star w := by
  obtain ⟨t, ht⟩ := h
  exact ⟨star t, by rw [← star_sub, ht, star_mul', star_natCast]⟩

lemma int_pow (k : ℤ) : (k : K) ^ q = k := by
  have : (k : K) ^ q = frobenius K q k := rfl
  rw [this, map_intCast]

/-- The symbol in characteristic `q`. -/
noncomputable def XX (z : Eis) : K :=
  if q % 3 = 1 then YY σ z ^ ((q - 1) / 3) else YY σ z ^ ((q + 1) / 3) * (σ z * σ (star z))⁻¹

lemma XX_mul (z w : Eis) : XX (q := q) σ (z * w) = XX (q := q) σ z * XX (q := q) σ w := by
  unfold XX
  split_ifs
  · rw [YY_mul, mul_pow]
  · rw [YY_mul, mul_pow, map_mul, star_mul', map_mul, mul_inv, mul_inv, mul_inv, mul_inv]; ring

omit [CharP K q] in
include q in
lemma q_mod (hq3 : q ≠ 3) : q % 3 = 1 ∨ q % 3 = 2 := by
  have h : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : q.Prime)).mp h).symm
  omega

lemma XX_hl (hq3 : q ≠ 3) (z : Eis) : HL (XX (q := q) σ z) := by
  have hm := q_mod (q := q) hq3
  have h2 := (Fact.out : q.Prime).two_le
  by_cases h0 : YY σ z = 0
  · left
    unfold XX
    split_ifs
    · rw [h0, zero_pow (by omega)]
    · rw [h0, zero_pow (by omega), zero_mul]
  right
  have hz : σ z ≠ 0 := fun h => h0 (by rw [YY, h]; ring)
  have hs : σ (star z) ≠ 0 := fun h => h0 (by rw [YY, h]; ring)
  unfold XX
  split_ifs with hq
  · have e : YY σ z ^ q = YY σ z := by
      rw [YY, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, frob1 σ hq, frob1 σ hq]
    rw [← pow_mul, show (q - 1) / 3 * 3 = q - 1 by omega]
    apply mul_right_cancel₀ h0
    rw [← pow_succ, show q - 1 + 1 = q by omega, e, one_mul]
  · have hq2 : q % 3 = 2 := by omega
    have e : YY σ z ^ q = σ (star z) ^ 2 * σ z := by
      rw [YY, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, frob2 σ hq2, frob2 σ hq2, star_star]
    rw [mul_pow, ← pow_mul, show (q + 1) / 3 * 3 = q + 1 by omega, pow_succ, e, YY]
    field_simp

lemma XX_int (hq3 : q ≠ 3) {k : ℤ} (hk : IsCoprime k q) : XX (q := q) σ (k : Eis) = 1 := by
  have hm := q_mod (q := q) hq3
  have h2 := (Fact.out : q.Prime).two_le
  have hk0 : (k : K) ≠ 0 := by
    intro h
    have hd := (CharP.intCast_eq_zero_iff K q k).mp h
    have := hk.isUnit_of_dvd' hd dvd_rfl
    rw [Int.isUnit_iff] at this
    omega
  have hp := int_pow (q := q) (K := K) k
  unfold XX
  rw [YY_int]
  split_ifs
  · rw [← pow_mul, show 3 * ((q - 1) / 3) = q - 1 by omega]
    apply mul_right_cancel₀ hk0
    rw [← pow_succ, show q - 1 + 1 = q by omega, hp, one_mul]
  · rw [← pow_mul, show 3 * ((q + 1) / 3) = q + 1 by omega, pow_succ, hp, star_intCast, map_intCast]
    field_simp

lemma XX_zero (hq3 : q ≠ 3) {z : Eis} (hz : (q : ℤ) ∣ z.norm) : XX (q := q) σ z = 0 := by
  have hm := q_mod (q := q) hq3
  have h2 := (Fact.out : q.Prime).two_le
  unfold XX
  rw [YY_zero σ hz]
  split_ifs
  · rw [zero_pow (by omega)]
  · rw [zero_pow (by omega), zero_mul]

lemma XX_per {z w : Eis} (h : (q : Eis) ∣ z - w) : XX (q := q) σ z = XX (q := q) σ w := by
  unfold XX YY
  rw [sig_per σ h, sig_per σ (star_dvd h)]

lemma XX_om : XX (q := q) σ om = if q % 3 = 1 then σ (om ^ ((q - 1) / 3)) else σ (om ^ ((q + 1) / 3)) := by
  unfold XX
  rw [YY_om, map_pow, map_pow]
  have : σ om * σ (star om) = 1 := by rw [← map_mul, show om * star om = 1 by decide, map_one]
  rw [this, inv_one, mul_one]

section Gauss
variable {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0)

lemma chi_neg_one : chi h3 ρ h (-1) = 1 := by
  have h1 := uo_cube (chi_uo h3 ρ h (-1)) (chi_ne h3 ρ h (neg_ne_zero.mpr one_ne_zero))
  have h2 : chi h3 ρ h (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, MulChar.map_one]
  calc chi h3 ρ h (-1) = chi h3 ρ h (-1) ^ 2 * chi h3 ρ h (-1) := by rw [h2, one_mul]
    _ = 1 := by rw [← pow_succ]; exact h1

include h3 in
/-- The Gauss sum identity `(-g)^3 = p π` in `K`. -/
lemma gauss_identity (h30 : (3 : K) ≠ 0) {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) :
    (-gaussSum ((chi h3 ρ h).ringHomComp σ) ψ) ^ 3 = YY σ (pj h3 ρ h) ∧
    gaussSum ((chi h3 ρ h).ringHomComp σ) ψ * gaussSum ((chi h3 ρ h).ringHomComp σ)⁻¹ ψ = p := by
  set c := chi h3 ρ h with hc
  set χ := c.ringHomComp σ with hχ
  have hχ1 : χ ≠ 1 := by
    obtain ⟨x, hx⟩ := MulChar.ne_one_iff.mp (chi_ne_one h3 ρ h)
    intro e
    have := DFunLike.congr_fun e (x : ZMod p)
    rw [MulChar.ringHomComp_apply, MulChar.one_apply x.isUnit, ← map_one σ] at this
    exact hx (uo_inj σ h30 (chi_uo _ _ _ _) (by simp [Uo]) this)
  have hχ3 : χ ^ 3 = 1 := by
    rw [hχ, MulChar.ringHomComp_pow, chi_cube, MulChar.ringHomComp_one]
  have hinv : χ⁻¹ = χ * χ := by
    rw [inv_eq_iff_mul_eq_one, ← hχ3, pow_succ', sq]
  have hχ2 : χ * χ ≠ 1 := by rw [← hinv]; simpa using hχ1
  have hm : χ (-1) = 1 := by rw [hχ, MulChar.ringHomComp_apply, hc, chi_neg_one, map_one]
  have hG2 : gaussSum χ ψ * gaussSum χ⁻¹ ψ = p := by
    have e1 := gaussSum_mul_gaussSum_eq_card hχ1 hψ
    have e2 := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
    have e3 : χ⁻¹ (-1) = 1 := by
      rw [MulChar.inv_apply', inv_neg, inv_one, hm]
    rw [← e2, e3, one_mul, e1, ZMod.card]
  refine ⟨?_, hG2⟩
  have hJ := jacobiSum_mul_nontrivial hχ2 ψ
  have hJ' : jacobiSum χ χ = -σ (pj h3 ρ h) := by
    rw [hχ, jacobiSum_ringHomComp, pj, map_neg, neg_neg]
  rw [← hinv, hJ'] at hJ
  have hN : σ (pj h3 ρ h) * σ (star (pj h3 ρ h)) = p := by
    rw [← map_mul, pj_mul_star, map_natCast]
  rw [YY]
  set G := gaussSum χ ψ
  set G2 := gaussSum χ⁻¹ ψ
  calc (-G) ^ 3 = -(G * (G * G)) := by ring
    _ = (G * G2) * σ (pj h3 ρ h) := by rw [← hJ]; ring
    _ = _ := by rw [hG2, ← hN]; ring

include h3 in
lemma XX_pj (hq3 : q ≠ 3) (hpq : p ≠ q) [IsAlgClosed K] :
    XX (q := q) σ (pj h3 ρ h) = if q % 3 = 1 then σ (star (chi h3 ρ h (q : ZMod p)))
      else σ (chi h3 ρ h (q : ZMod p)) := by
  have hm := q_mod (q := q) hq3
  have hq1 := (Fact.out : q.Prime).two_le
  have hpK : (p : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K q]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd).symm
  have h30 : (3 : K) ≠ 0 := by
    intro e
    have : q ∣ 3 := (CharP.cast_eq_zero_iff K q 3).mp (by exact_mod_cast e)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this)
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd)
  have : NeZero (p : K) := ⟨hpK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  let ψ := AddChar.zmodChar p ((IsPrimitiveRoot.iff_def ζ p).mp hζ).left
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  obtain ⟨hg4, hg3⟩ := gauss_identity σ h3 ρ h h30 hψ
  set c := chi h3 ρ h with hc
  set χ := c.ringHomComp σ with hχ
  set G := gaussSum χ ψ with hG
  have hχ3 : χ ^ 3 = 1 := by
    rw [hχ, MulChar.ringHomComp_pow, chi_cube, MulChar.ringHomComp_one]
  have hfr : G ^ q = gaussSum (χ ^ q) (ψ ^ q) := gaussSum_frob q χ ψ
  have hsh : ψ ^ q = ψ.mulShift ((Units.mk0 (q : ZMod p) hq0 : (ZMod p)ˣ) : ZMod p) := by
    rw [Units.val_mk0, AddChar.pow_mulShift]
  have hG0 : G ≠ 0 := fun e => hpK (by rw [← hg3, e, zero_mul])
  have hng : (-G) ^ q = -G ^ q := by
    have : (-G) ^ q = frobenius K q (-G) := rfl
    rw [this, map_neg]; rfl
  have hχq : ∀ x, χ x = σ (c x) := fun x => MulChar.ringHomComp_apply _ _ _
  unfold XX
  split_ifs with hq
  · have e1 : χ ^ q = χ := by
      rw [show q = 3 * (q / 3) + 1 by omega, pow_succ, pow_mul, hχ3, one_pow, one_mul]
    have hsm := gaussSum_mulShift χ ψ (Units.mk0 (q : ZMod p) hq0)
    rw [← hsh] at hsm
    rw [e1] at hfr
    rw [← hfr, Units.val_mk0, hχq] at hsm
    have e2 : σ (c q) * (-G) ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ (neg_ne_zero.mpr hG0)
      rw [mul_assoc, ← pow_succ, show q - 1 + 1 = q by omega, hng, mul_neg, hsm, one_mul]
    rw [show q - 1 = 3 * ((q - 1) / 3) by omega, pow_mul, hg4] at e2
    have e3 : σ (star (c q)) * σ (c q) = 1 := by
      rw [← map_mul, chi_star_mul h3 ρ h hq0, map_one]
    calc _ = (σ (star (c q)) * σ (c q)) * YY σ (pj h3 ρ h) ^ ((q - 1) / 3) := by rw [e3, one_mul]
      _ = σ (star (c q)) * (σ (c q) * YY σ (pj h3 ρ h) ^ ((q - 1) / 3)) := by ring
      _ = _ := by rw [e2, mul_one]
  · have hq2 : q % 3 = 2 := by omega
    have e1 : χ ^ q = χ⁻¹ := by
      rw [eq_comm, inv_eq_iff_mul_eq_one, ← pow_succ', show q + 1 = 3 * ((q + 1) / 3) by omega, pow_mul, hχ3, one_pow]
    have hsm := gaussSum_mulShift χ⁻¹ ψ (Units.mk0 (q : ZMod p) hq0)
    rw [← hsh] at hsm
    rw [e1] at hfr
    rw [← hfr, Units.val_mk0] at hsm
    have e0 : χ (q : ZMod p) * χ⁻¹ (q : ZMod p) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Ne.isUnit hq0)]
    have e2 : (-G) ^ (q + 1) = σ (c (q : ZMod p)) * p := by
      calc (-G) ^ (q + 1) = G ^ q * G := by rw [pow_succ, hng, neg_mul_neg]
        _ = (χ (q : ZMod p) * χ⁻¹ (q : ZMod p)) * G ^ q * G := by rw [e0, one_mul]
        _ = χ (q : ZMod p) * (G * (χ⁻¹ (q : ZMod p) * G ^ q)) := by ring
        _ = χ (q : ZMod p) * p := by rw [hsm, hg3]
        _ = _ := by rw [hχq]
    have hN : σ (pj h3 ρ h) * σ (star (pj h3 ρ h)) = p := by
      rw [← map_mul, pj_mul_star, map_natCast]
    rw [hN, ← hg4, ← pow_mul, show 3 * ((q + 1) / 3) = q + 1 by omega, e2, mul_inv_cancel_right₀ hpK]

end Gauss

end Cub

lemma om_congr {a b : ℕ} (h : a % 3 = b % 3) : om ^ a = om ^ b := by
  rw [← Nat.div_add_mod a 3, ← Nat.div_add_mod b 3, pow_add, pow_add, pow_mul, pow_mul, om_cube, one_pow, one_pow, h]

/-- A cubic symbol `(A / ·)` for `A` prime to 3, on all Eisenstein integers. -/
def GoodS (A : ℤ) : Prop :=
  ¬ (3 : ℤ) ∣ A ∧ ∃ η : Eis → Eis,
    (∀ v w, η (v * w) = η v * η w) ∧
    (∀ z w, (A : Eis) ∣ z - w → η z = η w) ∧
    (∀ k : ℤ, IsCoprime k A → η (k : Eis) = 1) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → ∀ z : Eis, (q : ℤ) ∣ z.norm → η z = 0) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ h3 : p % 3 = 1, ¬ (p : ℤ) ∣ A → ∀ ρ : ZMod p, ∀ h : ρ ^ 2 + ρ + 1 = 0,
      η (pj h3 ρ h) = chi h3 ρ h (A : ZMod p)) ∧
    (∀ n : ℕ, A ^ 2 = 1 + 3 * n → η om = om ^ n) ∧ (∀ z, Uo (η z))

lemma sq_form {A : ℤ} (h : ¬ (3 : ℤ) ∣ A) : ∃ n : ℕ, A ^ 2 = 1 + 3 * n := by
  have h1 : (A ^ 2) % 3 = 1 := by
    rw [sq, Int.mul_emod]
    rcases (show A % 3 = 1 ∨ A % 3 = 2 by omega) with h | h <;> rw [h] <;> norm_num
  have h2 := sq_nonneg A
  exact ⟨((A ^ 2 - 1) / 3).toNat, by omega⟩

lemma GoodS.mul {A B : ℤ} (hA : GoodS A) (hB : GoodS B) : GoodS (A * B) := by
  obtain ⟨hA3, η, h1, h2, h3, h4, h5, h6, h7⟩ := hA
  obtain ⟨hB3, θ, k1, k2, k3, k4, k5, k6, k7⟩ := hB
  refine ⟨fun h => (Int.prime_three.dvd_mul.mp h).elim hA3 hB3, fun z => η z * θ z, ?_, ?_, ?_, ?_, ?_, ?_, fun z => uo_mul (h7 z) (k7 z)⟩
  · intro v w
    simp only
    rw [h1 v w, k1 v w]; ring
  · intro z w hd
    simp only
    push_cast at hd
    rw [h2 z w ((dvd_mul_right _ _).trans hd), k2 z w ((dvd_mul_left _ _).trans hd)]
  · intro k hc
    simp only
    rw [h3 k hc.of_mul_right_left, k3 k hc.of_mul_right_right, one_mul]
  · intro q hq hd z hn
    simp only
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hd with h | h
    · rw [h4 q hq h z hn, zero_mul]
    · rw [k4 q hq h z hn, mul_zero]
  · intro p hp h3' hd ρ h
    simp only
    rw [h5 p hp h3' (fun h => hd (h.mul_right _)) ρ h, k5 p hp h3' (fun h => hd (h.mul_left _)) ρ h]
    push_cast
    rw [map_mul]
  · intro n hn
    obtain ⟨a, ha⟩ := sq_form hA3
    obtain ⟨b, hb⟩ := sq_form hB3
    simp only
    rw [h6 a ha, k6 b hb, ← pow_add]
    apply om_congr
    have : (n : ℤ) = a + b + 3 * (a * b) := by
      have : (A * B) ^ 2 = (1 + 3 * a) * (1 + 3 * b) := by rw [mul_pow, ha, hb]
      rw [this] at hn
      linarith
    have : n = a + b + 3 * (a * b) := by exact_mod_cast this
    omega

lemma goodS_one : GoodS 1 := by
  refine ⟨by norm_num, fun _ => 1, fun _ _ => (one_mul _).symm, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, fun _ => by simp [Uo]⟩
  · intro q hq hd
    have := Int.le_of_dvd one_pos hd
    have := hq.two_le
    omega
  · intro p hp h3 _ ρ h
    simp
  · intro n hn
    have : n = 0 := by omega
    rw [this, pow_zero]

lemma goodS_neg_one : GoodS (-1) := by
  refine ⟨by norm_num, fun _ => 1, fun _ _ => (one_mul _).symm, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, fun _ => by simp [Uo]⟩
  · intro q hq hd
    have := Int.le_of_dvd one_pos ((Int.dvd_neg).mp hd)
    have := hq.two_le
    omega
  · intro p hp h3 _ ρ h
    push_cast
    rw [chi_neg_one]
  · intro n hn
    have : n = 0 := by omega
    rw [this, pow_zero]

lemma goodS_prime (q : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) : GoodS (q : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have h30 : (3 : K) ≠ 0 := by
    intro e
    have : q ∣ 3 := (CharP.cast_eq_zero_iff K q 3).mp (by exact_mod_cast e)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)
  obtain ⟨u, hu⟩ : ∃ u : K, u ^ 2 + u + 1 = 0 := by
    have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree = 2 := by compute_degree!
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) (by rw [hd]; norm_num)
    exact ⟨u, by simpa [Polynomial.IsRoot] using hu⟩
  let σ : Eis →+* K := homOf u hu
  have hm := q_mod (q := q) hq3
  have hdvd : ∀ {l : ℕ}, l.Prime → (l : ℤ) ∣ (q : ℤ) → l = q := by
    intro l hl hd
    exact (Nat.prime_dvd_prime_iff_eq hl hq).mp (by exact_mod_cast hd)
  let η : Eis → Eis := fun z =>
    if q % 3 = 1 then star (lift σ (XX (q := q) σ z)) else lift σ (XX (q := q) σ z)
  refine ⟨by omega, η, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    have := lift_mul σ h30 (XX_hl σ hq3 v) (XX_hl σ hq3 w)
    simp only [η]
    rw [XX_mul, this]
    split_ifs
    · rw [star_mul']
    · rfl
  · intro z w hd
    simp only [η]
    rw [XX_per σ (by exact_mod_cast hd)]
  · intro k hc
    simp only [η]
    rw [XX_int σ hq3 hc, lift_one σ h30, star_one, ite_self]
  · intro l hl hd z hn
    rw [hdvd hl hd] at hn
    simp only [η]
    rw [XX_zero σ hq3 hn, lift_zero σ h30, star_zero, ite_self]
  · intro p hp h3 hd ρ h
    have hpq : p ≠ q := by
      rintro rfl
      exact hd dvd_rfl
    simp only [η]
    rw [XX_pj σ h3 ρ h hq3 hpq]
    split_ifs with hq4
    · rw [lift_eq σ h30 (uo_star (chi_uo _ _ _ _)) rfl, star_star]; push_cast; rfl
    · rw [lift_eq σ h30 (chi_uo _ _ _ _) rfl]; push_cast; rfl
  · intro n hn
    simp only [η]
    rw [XX_om]
    have huo : ∀ n, Uo (om ^ n) := fun n => uo_pow (by simp [Uo]) n
    split_ifs with hq4
    · rw [lift_eq σ h30 (huo _) rfl, star_pow, star_om, ← pow_mul]
      apply om_congr
      obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m + 1 := ⟨q / 3, by omega⟩
      have : (n : ℤ) = 2 * m + 3 * (m * m) := by push_cast at hn; linarith
      have : n = 2 * m + 3 * (m * m) := by exact_mod_cast this
      omega
    · rw [lift_eq σ h30 (huo _) rfl]
      apply om_congr
      obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
      have : (n : ℤ) = 1 + 4 * m + 3 * (m * m) := by push_cast at hn; linarith
      have : n = 1 + 4 * m + 3 * (m * m) := by exact_mod_cast this
      omega
  · intro z
    simp only [η]
    split_ifs
    · exact uo_star (lift_uo _ _)
    · exact lift_uo _ _

theorem goodS (A : ℤ) (hA : ¬ (3 : ℤ) ∣ A) : GoodS A := by
  have key : ∀ A : ℤ, ¬ (3 : ℤ) ∣ A → GoodS A := by
    intro A
    refine UniqueFactorizationMonoid.induction_on_prime A (fun h => absurd (dvd_zero _) h) ?_ ?_
    · intro x hx _
      rcases Int.isUnit_iff.mp hx with rfl | rfl
      · exact goodS_one
      · exact goodS_neg_one
    · intro a l ha hl ih h0
      refine GoodS.mul ?_ (ih fun h => h0 (h.mul_left _))
      have hprime := Int.prime_iff_natAbs_prime.mp hl
      have hpos : GoodS (l.natAbs : ℤ) := by
        refine goodS_prime _ hprime fun h => h0 (Dvd.dvd.mul_right ?_ _)
        rw [← Int.dvd_natAbs, h]; norm_num
      rcases Int.natAbs_eq l with e | e
      · rw [e]; exact hpos
      · rw [e, neg_eq_neg_one_mul]; exact goodS_neg_one.mul hpos
  exact key A hA

/- ### The supplement for 3 and the general cubic symbol -/

/-- A cubic symbol `(A / ·)` on primary elements, periodic in its lower argument. -/
def Good (A : ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ η : Eis → Eis,
    PM η ∧
    (∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w) ∧
    (∀ k : ℤ, k % 3 = 1 → IsCoprime k A → η (k : Eis) = 1) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → ∀ z, Primary z → (q : ℤ) ∣ z.norm → η z = 0) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ h3 : p % 3 = 1, ¬ (p : ℤ) ∣ A → ∀ ρ : ZMod p, ∀ h : ρ ^ 2 + ρ + 1 = 0,
      η (pj h3 ρ h) = chi h3 ρ h (A : ZMod p))

lemma Good.mul {A B : ℤ} (hA : Good A) (hB : Good B) : Good (A * B) := by
  obtain ⟨m, hm, η, h1, h2, h3, h4, h5⟩ := hA
  obtain ⟨n, hn, θ, k1, k2, k3, k4, k5⟩ := hB
  refine ⟨m * n, Nat.mul_pos hm hn, fun z => η z * θ z, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hv hw
    simp only
    rw [h1 v w hv hw, k1 v w hv hw]; ring
  · intro z w hz hw hd
    simp only
    push_cast at hd
    rw [h2 z w hz hw ((dvd_mul_right _ _).trans hd), k2 z w hz hw ((dvd_mul_left _ _).trans hd)]
  · intro k hk hc
    simp only
    rw [h3 k hk hc.of_mul_right_left, k3 k hk hc.of_mul_right_right, one_mul]
  · intro q hq hd z hz hn
    simp only
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hd with h | h
    · rw [h4 q hq h z hz hn, zero_mul]
    · rw [k4 q hq h z hz hn, mul_zero]
  · intro p hp h3' hd ρ h
    simp only
    rw [h5 p hp h3' (fun h => hd (h.mul_right _)) ρ h, k5 p hp h3' (fun h => hd (h.mul_left _)) ρ h]
    push_cast
    rw [map_mul]

lemma GoodS.good {A : ℤ} (h : GoodS A) : Good A := by
  obtain ⟨hA3, η, h1, h2, h3, h4, h5, -⟩ := h
  have hA0 : A ≠ 0 := by rintro rfl; exact hA3 (dvd_zero _)
  refine ⟨A.natAbs, Int.natAbs_pos.mpr hA0, η, fun v w _ _ => h1 v w, fun z w _ _ hd => h2 z w ?_,
    fun k _ hc => h3 k hc, fun q hq hd z _ hn => h4 q hq hd z hn, h5⟩
  refine dvd_trans ?_ hd
  have h : A ∣ ((A.natAbs : ℕ) : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
  have := map_dvd (Int.castRingHom Eis) h
  simpa using this

/-- The unit `ω`. -/
def omu : Eisˣ := ⟨om, om ^ 2, by decide, by decide⟩

lemma omu_three : omu ^ (3 : ℤ) = 1 := by
  ext <;> decide

lemma omu_congr {a b : ℤ} (h : a % 3 = b % 3) : omu ^ a = omu ^ b := by
  obtain ⟨k, hk⟩ : ∃ k, a = b + 3 * k := ⟨(a - b) / 3, by omega⟩
  rw [hk, zpow_add, zpow_mul, omu_three, one_zpow, mul_one]

lemma om_omu (n : ℕ) : om ^ n = ((omu ^ (n : ℤ) : Eisˣ) : Eis) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl

section Supp
variable {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0)

lemma supp_three : chi h3 ρ h (3 : ZMod p) = ((omu ^ ((pj h3 ρ h).im / 3) : Eisˣ) : Eis) := by
  have hp : p.Prime := Fact.out
  have hP := (primary_iff _).mp (pj_primary h3 ρ h)
  have hn := pj_norm h3 ρ h
  have hr := r_pj h3 ρ h
  rw [rr_apply] at hr
  rw [norm_sq] at hn
  set π := pj h3 ρ h with hπ
  obtain ⟨n, hb⟩ : ∃ n, π.im = 3 * n := ⟨π.im / 3, by omega⟩
  obtain ⟨m, ha⟩ : ∃ m, π.re = 1 + 3 * m := ⟨π.re / 3, by omega⟩
  obtain ⟨a, haa⟩ : ∃ a, a = π.re := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = π.im := ⟨_, rfl⟩
  rw [← haa, ← hbb] at hn hr
  rw [← haa] at ha
  rw [← hbb] at hb
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hg
    have h1 : (l : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_left ..)
    have h2 : (l : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_right ..)
    have h3' : ((l ^ 2 : ℕ) : ℤ) ∣ p := by
      rw [← hn]; push_cast
      refine dvd_add (dvd_sub (pow_dvd_pow_of_dvd h1 2) ?_) (pow_dvd_pow_of_dvd h2 2)
      rw [sq]; exact mul_dvd_mul h1 h2
    have h4' : l ^ 2 ∣ p := by exact_mod_cast h3'
    have hlp : l ∣ p := (dvd_pow_self l two_ne_zero).trans h4'
    have hlp' := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
    rw [hlp'] at h4'
    have := Nat.le_of_dvd hp.pos h4'
    nlinarith [hp.two_le]
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hd
    have h1 : (p : ℤ) ∣ b ^ 2 := by
      have : b ^ 2 = p - a * (a - b) := by rw [← hn]; ring
      rw [this]; exact dvd_sub dvd_rfl (hd.mul_right _)
    exact hpi.not_isUnit (hcop.isUnit_of_dvd' hd (hpi.dvd_of_dvd_pow h1))
  have hps : ¬ (p : ℤ) ∣ a + b := by
    intro hd
    have h1 : (p : ℤ) ∣ 3 * a ^ 2 := by
      have : 3 * a ^ 2 = p + (a + b) * (2 * a - b) := by rw [← hn]; ring
      rw [this]; exact dvd_add dvd_rfl (hd.mul_right _)
    rcases hpi.dvd_mul.mp h1 with h1 | h1
    · have : p ∣ 3 := by exact_mod_cast h1
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
      omega
    · exact hpa (hpi.dvd_of_dvd_pow h1)
  have ha3 : ¬ (3 : ℤ) ∣ a := by omega
  have hs3 : ¬ (3 : ℤ) ∣ a + b := by omega
  have eπ : π = (a : Eis) + (b : Eis) * om := by rw [haa, hbb]; exact eq_om π
  -- the symbol of `a`
  obtain ⟨na, hna⟩ := sq_form ha3
  obtain ⟨ns, hns⟩ := sq_form hs3
  have hca : chi h3 ρ h (a : ZMod p) = om ^ na := by
    obtain ⟨-, η, e1, e2, e3, -, e5, e6, -⟩ := goodS a ha3
    rw [← e5 p inferInstance h3 hpa ρ h, ← hπ, e2 π ((b : Eis) * om) ⟨1, by rw [eπ]; ring⟩, e1, e3 b hcop.symm,
      one_mul, e6 na hna]
  have hcs : chi h3 ρ h ((a + b : ℤ) : ZMod p) = om ^ (2 * ns) := by
    obtain ⟨-, η, e1, e2, e3, -, e5, e6, e7⟩ := goodS (a + b) hs3
    have c1 : IsCoprime a (a + b) := by
      obtain ⟨x, y, hxy⟩ := hcop
      exact ⟨x - y, y, by linear_combination hxy⟩
    have c2 : IsCoprime (-3 : ℤ) (a + b) := by
      rw [IsCoprime.neg_left_iff]
      exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr hs3
    rw [← e5 p inferInstance h3 hps ρ h, ← hπ, e2 π ((a : Eis) * (1 - om)) ⟨om, by rw [eπ]; push_cast; ring⟩, e1, e3 a c1,
      one_mul]
    have hsq : η (1 - om) ^ 2 = om ^ ns := by
      rw [sq, ← e1, show (1 - om) * (1 - om) = ((-3 : ℤ) : Eis) * om by decide, e1, e3 _ c2, one_mul, e6 ns hns]
    have hcube : η (1 - om) ^ 3 = 1 := by
      refine uo_cube (e7 _) fun h0 => ?_
      rw [h0, zero_pow two_ne_zero, om_omu] at hsq
      exact (omu ^ (ns : ℤ)).ne_zero hsq.symm
    calc η (1 - om) = η (1 - om) ^ 3 * η (1 - om) := by rw [hcube, one_mul]
      _ = (η (1 - om) ^ 2) ^ 2 := by ring
      _ = om ^ (2 * ns) := by rw [hsq, ← pow_mul, mul_comm]
  have hcr : chi h3 ρ h ρ = om ^ ((p - 1) / 3) := by
    apply chi_eq
    · exact uo_pow (by simp [Uo]) _
    · rw [map_pow, rr_om]
  have hρ3 : ρ ^ 3 = 1 := by linear_combination (ρ - 1) * h
  have hbF : (b : ZMod p) = -a * ρ ^ 2 := by linear_combination ρ ^ 2 * hr - b * hρ3
  have hsF : ((a + b : ℤ) : ZMod p) ^ 2 = -1 * 3 * (a * ρ) ^ 2 := by
    push_cast
    rw [hbF]
    linear_combination (a : ZMod p) ^ 2 * (ρ ^ 2 - ρ + 1) * h
  have hmain : om ^ (4 * ns) = chi h3 ρ h 3 * om ^ (2 * na + 2 * ((p - 1) / 3)) := by
    have := congrArg (chi h3 ρ h) hsF
    rw [map_pow, hcs, map_mul, map_mul, chi_neg_one, one_mul, map_pow, map_mul, hca, hcr] at this
    rw [show 4 * ns = 2 * ns * 2 by ring, pow_mul, this, pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm na, mul_comm ((p - 1) / 3)]
  have hfin : chi h3 ρ h 3 = om ^ (4 * ns + na + (p - 1) / 3) := by
    rw [pow_add, pow_add, hmain]
    have : om ^ (2 * na + 2 * ((p - 1) / 3)) * om ^ na * om ^ ((p - 1) / 3) = 1 := by
      rw [← pow_add, ← pow_add, show 2 * na + 2 * ((p - 1) / 3) + na + (p - 1) / 3 = 3 * (na + (p - 1) / 3) by ring,
        pow_mul, om_cube, one_pow]
    linear_combination (-chi h3 ρ h 3) * this
  rw [hfin, om_omu]
  congr 1
  apply omu_congr
  rw [← hbb, hb, Int.mul_ediv_cancel_left _ three_ne_zero]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (((p - 1) / 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hk3 : 3 * k = p - 1 := by rw [hk]; have := three_k (p := p) h3; have := hp.two_le; omega
  push_cast
  push_cast at hk
  rw [← hk]
  rw [ha] at hna
  rw [ha, hb] at hns hn
  have e1 : (na : ℤ) = 2 * m + 3 * (m * m) := by linarith
  have e2 : (ns : ℤ) = 2 * (m + n) + 3 * ((m + n) * (m + n)) := by linarith
  have e3 : k = 2 * m - n + 3 * (m * m + n * n - m * n) := by linarith
  omega

end Supp

lemma good_three : Good 3 := by
  refine ⟨9, by norm_num, fun z => ((omu ^ (z.im / 3) : Eisˣ) : Eis), ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hv hw
    simp only
    rw [← Units.val_mul, ← zpow_add]
    congr 1
    apply omu_congr
    have hv' := (primary_iff v).mp hv
    have hw' := (primary_iff w).mp hw
    obtain ⟨b, hb⟩ : ∃ b, v.im = 3 * b := ⟨v.im / 3, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', w.im = 3 * b' := ⟨w.im / 3, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, v.re = 1 + 3 * j := ⟨v.re / 3, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j', w.re = 1 + 3 * j' := ⟨w.re / 3, by omega⟩
    have e : (v * w).im = 3 * (b + b' + 3 * (j * b' + j' * b - b * b')) := by
      rw [QuadraticAlgebra.im_mul, hb, hb', hj, hj']; ring
    rw [e, hb, hb', Int.mul_ediv_cancel_left _ three_ne_zero, Int.mul_ediv_cancel_left _ three_ne_zero,
      Int.mul_ediv_cancel_left _ three_ne_zero]
    omega
  · rintro z w _ _ ⟨t, ht⟩
    have hi : z.im - w.im = 9 * t.im := by
      have := congrArg QuadraticAlgebra.im ht
      simpa using this
    simp only
    congr 1
    apply omu_congr
    omega
  · intro k _ _
    simp
  · intro q hq hd z hz hn
    exfalso
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast hd)
    have := primary_norm hz
    rw [hq3] at hn
    push_cast at hn
    omega
  · intro p hp h3 _ ρ h
    have := supp_three h3 ρ h
    push_cast
    exact this.symm

/-- The cubic symbol of any nonzero integer. -/
theorem good (A : ℤ) (hA : A ≠ 0) : Good A := by
  have hfin : FiniteMultiplicity (3 : ℤ) A := Int.finiteMultiplicity_iff.mpr ⟨by norm_num, hA⟩
  obtain ⟨n, hn, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have key : ∀ e : ℕ, Good ((3 : ℤ) ^ e * n) := by
    intro e
    induction e with
    | zero => rw [pow_zero, one_mul]; exact (goodS n hnd).good
    | succ e ih => rw [pow_succ', mul_assoc]; exact good_three.mul ih
  rw [hn]
  exact key _

end ESextic
namespace ESextic
open scoped QuadraticAlgebra

/- ### The sextic symbol -/

/-- The coefficient function of the curve `y² = x³ + B`, with bad primes the divisors of `D` (and 3). -/
def Sx (B D : ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ η : Eis → Eis,
    PM η ∧
    (∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w) ∧
    (∀ k : ℤ, k % 3 = 1 → IsCoprime k D → η (k : Eis) = 1) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ D → ∀ z, Primary z → (q : ℤ) ∣ z.norm → η z = 0) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ h3 : p % 3 = 1, ¬ (p : ℤ) ∣ D → ∀ ρ : ZMod p, ∀ h : ρ ^ 2 + ρ + 1 = 0,
      η (pj h3 ρ h) = (quadraticChar (ZMod p) (B : ZMod p) : Eis) * chi h3 ρ h (4 * (B : ZMod p)))

lemma norm_congr {m : ℕ} {z w : Eis} (h : (m : Eis) ∣ z - w) : (m : ℤ) ∣ z.norm - w.norm := by
  obtain ⟨t, ht⟩ := h
  have h1 : z.re - w.re = m * t.re := by simpa using congrArg QuadraticAlgebra.re ht
  have h2 : z.im - w.im = m * t.im := by simpa using congrArg QuadraticAlgebra.im ht
  rw [norm_sq, norm_sq]
  refine ⟨t.re * (z.re + w.re) - t.re * z.im - t.im * w.re + t.im * (z.im + w.im), ?_⟩
  linear_combination (z.re + w.re - z.im) * h1 + (z.im + w.im - w.re) * h2

lemma sx_general (B : ℤ) (hB : B ≠ 0) : Sx B (2 * B) := by
  classical
  obtain ⟨m, hm, θ, k1, k2, k3, k4, k5⟩ := good (4 * B) (mul_ne_zero (by norm_num) hB)
  let η : Eis → Eis := fun z => θ z * ((if z.norm.natAbs % 2 = 1 then jacobiSym B z.norm.natAbs else 0 : ℤ) : Eis)
  refine ⟨m * (4 * B.natAbs), Nat.mul_pos hm (Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hB)), η, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hv hw
    simp only [η]
    rw [k1 v w hv hw, norm_mul, Int.natAbs_mul]
    have hv0 : NeZero v.norm.natAbs := ⟨by have := primary_norm hv; omega⟩
    have hw0 : NeZero w.norm.natAbs := ⟨by have := primary_norm hw; omega⟩
    by_cases h1 : v.norm.natAbs % 2 = 1
    · by_cases h2 : w.norm.natAbs % 2 = 1
      · rw [if_pos h1, if_pos h2, if_pos (by rw [Nat.mul_mod, h1, h2]), jacobiSym.mul_right]
        push_cast; ring
      · rw [if_neg h2, if_neg (by rw [Nat.mul_mod, show w.norm.natAbs % 2 = 0 by omega]; norm_num)]
        push_cast; ring
    · rw [if_neg h1, if_neg (by rw [Nat.mul_mod, show v.norm.natAbs % 2 = 0 by omega]; norm_num)]
      push_cast; ring
  · intro z w hz hw hd
    simp only [η]
    rw [Nat.cast_mul] at hd
    rw [k2 z w hz hw ((dvd_mul_right _ _).trans hd)]
    congr 2
    have h1 := norm_congr ((dvd_mul_left _ _).trans hd)
    have h2 : z.norm.natAbs % (4 * B.natAbs) = w.norm.natAbs % (4 * B.natAbs) := by
      rw [← natAbs_norm z, ← natAbs_norm w] at h1
      exact ((Nat.modEq_iff_dvd.mpr h1).symm)
    have h3 : z.norm.natAbs % 2 = w.norm.natAbs % 2 := by
      have := congrArg (· % 2) h2
      simpa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * B.natAbs from ⟨2 * B.natAbs, by ring⟩)] using this
    rw [h3]
    split_ifs with h4
    · rw [jacobiSym.mod_right B (Nat.odd_iff.mpr h4), jacobiSym.mod_right B (Nat.odd_iff.mpr (h3.trans h4)), h2]
    · rfl
  · intro k hk hc
    have hc2 : IsCoprime k 2 := hc.of_mul_right_left
    have hcB : IsCoprime k B := hc.of_mul_right_right
    have hodd : k % 2 = 1 := by
      have := (Prime.coprime_iff_not_dvd Int.prime_two).mp hc2.symm
      omega
    simp only [η]
    rw [k3 k hk (IsCoprime.mul_right (by rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact hc2.pow_right) hcB), one_mul,
      QuadraticAlgebra.norm_intCast, Int.cast_id, Int.natAbs_pow]
    have h1 : k.natAbs % 2 = 1 := by omega
    rw [if_pos (by rw [Nat.pow_mod, h1]), jacobiSym.pow_right, jacobiSym.sq_one]
    · norm_num
    · rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
      exact Int.isCoprime_iff_gcd_eq_one.mp hcB
  · intro q hq hd z hz hn
    simp only [η]
    rw [k4 q hq (hd.trans ⟨2, by ring⟩) z hz hn, zero_mul]
  · intro p hp h3 hd ρ h
    have hp' : p.Prime := hp.out
    have hd2 : ¬ (p : ℤ) ∣ 2 := fun h => hd (h.mul_right _)
    have hodd : p % 2 = 1 := by
      rcases hp'.eq_two_or_odd with h | h
      · rw [h] at h3; norm_num at h3
      · exact h
    have hpi := Nat.prime_iff_prime_int.mp hp'
    simp only [η]
    rw [k5 p hp h3 ?_ ρ h, pj_norm, Int.natAbs_natCast, if_pos hodd, ← jacobiSym.legendreSym.to_jacobiSym]
    · push_cast
      rw [mul_comm]; rfl
    · intro h4
      rw [show 4 * B = 2 * (2 * B) by ring] at h4
      exact (hpi.dvd_mul.mp h4).elim hd2 hd

lemma recip {c : ℤ} (hc : c % 4 = 1) {p : ℕ} (hp : p % 2 = 1) : jacobiSym (p : ℤ) c.natAbs = jacobiSym c p := by
  have hodd : Odd p := Nat.odd_iff.mpr hp
  rcases Int.natAbs_eq c with e | e
  · have h1 : c.natAbs % 4 = 1 := by omega
    conv_rhs => rw [e]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four h1 hodd).symm
  · have h1 : c.natAbs % 4 = 3 := by omega
    conv_rhs => rw [e, jacobiSym.neg _ hodd]
    rcases Nat.odd_mod_four_iff.mp hp with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))]
    · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four h h1]
      ring

lemma sx_good2 (c : ℤ) (hc : c % 4 = 1) : Sx (16 * c) c := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  obtain ⟨m, hm, θ, k1, k2, k3, k4, k5⟩ := good c hc0
  let η : Eis → Eis := fun z => θ z * ((jacobiSym z.norm c.natAbs : ℤ) : Eis)
  refine ⟨m * c.natAbs, Nat.mul_pos hm (Int.natAbs_pos.mpr hc0), η, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hv hw
    simp only [η]
    rw [k1 v w hv hw, norm_mul, jacobiSym.mul_left]
    push_cast; ring
  · intro z w hz hw hd
    simp only [η]
    rw [Nat.cast_mul] at hd
    rw [k2 z w hz hw ((dvd_mul_right _ _).trans hd)]
    congr 2
    exact jacobiSym.mod_left' (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr (norm_congr ((dvd_mul_left _ _).trans hd))))
  · intro k hk hco
    simp only [η]
    rw [k3 k hk hco, one_mul, QuadraticAlgebra.norm_intCast, jacobiSym.sq_one']
    · norm_num
    · rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Int.isCoprime_iff_gcd_eq_one.mp hco
  · intro q hq hd z hz hn
    simp only [η]
    rw [k4 q hq hd z hz hn, zero_mul]
  · intro p hp h3 hd ρ h
    have hp' : p.Prime := hp.out
    have hodd : p % 2 = 1 := by
      rcases hp'.eq_two_or_odd with h | h
      · rw [h] at h3; norm_num at h3
      · exact h
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp this
      omega
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    simp only [η]
    rw [k5 p hp h3 hd ρ h, pj_norm, recip hc hodd, ← jacobiSym.legendreSym.to_jacobiSym]
    have e1 : quadraticChar (ZMod p) ((16 * c : ℤ) : ZMod p) = legendreSym p c := by
      rw [legendreSym]
      push_cast
      rw [show (16 : ZMod p) = 4 ^ 2 by norm_num, map_mul, quadraticChar_sq_one' h4, one_mul]
    have e2 : chi h3 ρ h (4 * ((16 * c : ℤ) : ZMod p)) = chi h3 ρ h (c : ZMod p) := by
      push_cast
      rw [show (4 : ZMod p) * (16 * c) = 4 ^ 3 * c by ring, map_mul, map_pow,
        uo_cube (chi_uo _ _ _ _) (chi_ne h3 ρ h h4), one_mul]
    rw [e1, e2, mul_comm]

/- ### Point counts -/

section Count
open WeierstrassCurve

/-- The curve `y² = x³ + b`. -/
def Eb {R : Type*} [CommRing R] (b : R) : WeierstrassCurve R := ⟨0, 0, 0, 0, b⟩

lemma Eb_disc {R : Type*} [CommRing R] (b : R) : (Eb b).Δ = -432 * b ^ 2 := by
  simp [Eb, Δ, b₂, b₄, b₆, b₈]
  ring

variable {p : ℕ} [Fact p.Prime]

lemma two_ne' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

lemma three_ne' (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : (p : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this)

lemma card_Eb (hp2 : p ≠ 2) (hp3 : p ≠ 3) {b : ZMod p} (hb : b ≠ 0) :
    (Nat.card (Eb b).toAffine.Point : ℤ) = p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := two_ne' (p := p) hp2
  have h3 := three_ne' (p := p) hp3
  have : (Eb b).IsElliptic := by
    constructor
    rw [Eb_disc, isUnit_iff_ne_zero, show (-432 : ZMod p) = -(2 ^ 4 * 3 ^ 3) by norm_num]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))) (pow_ne_zero _ hb)
  have heq : ∀ x y : ZMod p, (Eb b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + b := by
    intro x y
    simp [Affine.equation_iff, Eb]
  have eqv := (Eb b).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : ZMod p × ZMod p => heq xy.1 xy.2)).optionCongr)
  have e1 : Nat.card (Eb b).toAffine.Point =
      (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + b)).card + 1 := by
    calc
      _ = Nat.card (Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + b}) := Nat.card_congr eqv
      _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e2 : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + b)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + b)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have e3 : ∀ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + b)).card : ℤ) =
      quadraticChar (ZMod p) (x ^ 3 + b) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hF (x ^ 3 + b)
    rw [← h]
    congr 2
    ext y; simp
  rw [e1, e2]
  push_cast
  rw [Finset.sum_congr rfl fun x _ => e3 x, Finset.sum_add_distrib]
  simp [ZMod.card]
  ring

lemma trace2 (hp2 : p ≠ 2) (h3 : p % 3 = 2) {b : ZMod p} (hb : b ≠ 0) :
    (p : ℤ) + 1 - Nat.card (Eb b).toAffine.Point = 0 := by
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h3
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [card_Eb hp2 hp3 hb]
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    apply Function.LeftInverse.injective (g := fun x : ZMod p => x ^ ((2 * p - 1) / 3))
    intro x
    have := (Fact.out : p.Prime).two_le
    simp only
    rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = (p - 1) + p by omega, pow_add, ZMod.pow_card, ← pow_succ,
      show p - 1 + 1 = p by omega, ZMod.pow_card]
  have hbij := Finite.injective_iff_bijective.mp hinj
  have e1 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b) = ∑ t : ZMod p, quadraticChar (ZMod p) (t + b) :=
    hbij.sum_comp (fun t => quadraticChar (ZMod p) (t + b))
  have e2 : ∑ t : ZMod p, quadraticChar (ZMod p) (t + b) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp (Equiv.addRight b) (fun t => quadraticChar (ZMod p) t)
  rw [e1, e2]; ring

lemma exists_cube_root (h3 : p % 3 = 1) {t : ZMod p} (ht : t ≠ 0) (hk : t ^ ((p - 1) / 3) = 1) : ∃ y, y ^ 3 = t := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hm := three_k (p := p) h3
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 t ht))
  have hj : g ^ j = Units.mk0 t ht := hj
  have h1 : g ^ (j * ((p - 1) / 3)) = 1 := by
    rw [pow_mul, hj]; ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hk, Units.val_one]
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [ho] at h2
  have h2' : 3 * ((p - 1) / 3) ∣ j * ((p - 1) / 3) := by rwa [hm.1]
  have h4 := Nat.dvd_of_mul_dvd_mul_right hm.2 h2'
  obtain ⟨i, rfl⟩ := h4
  refine ⟨((g ^ i : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hj, Units.val_mk0]

lemma cube_count [DecidableEq (ZMod p)] (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) (t : ZMod p) :
    (((Finset.univ.filter (fun x : ZMod p => x ^ 3 = t)).card : ℕ) : Eis) =
      1 + chi h3 ρ h t + chi h3 ρ h t ^ 2 := by
  by_cases ht : t = 0
  · have : Finset.univ.filter (fun x : ZMod p => x ^ 3 = t) = {0} := by
      ext x; simp [ht]
    rw [this, ht, MulChar.map_zero]; simp
  have hρ3 : ρ ^ 3 = 1 := by linear_combination (ρ - 1) * h
  have h30 := EThSextic.three_ne (p := p) h3
  have hρ1 : ρ ≠ 1 := by intro e; rw [e] at h; apply h30; linear_combination h
  have hρ0 : ρ ≠ 0 := by intro e; rw [e] at h; norm_num at h
  by_cases hk : t ^ ((p - 1) / 3) = 1
  · have hc : chi h3 ρ h t = 1 := chi_eq h3 ρ h (by simp [Uo]) (by rw [map_one, hk])
    obtain ⟨y, hy⟩ := exists_cube_root h3 ht hk
    have hy0 : y ≠ 0 := by rintro rfl; apply ht; rw [← hy]; ring
    have hset : Finset.univ.filter (fun x : ZMod p => x ^ 3 = t) = {y, ρ * y, ρ ^ 2 * y} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have : (x - y) * ((x - ρ * y) * (x - ρ ^ 2 * y)) = 0 := by
          linear_combination hx - hy + (-(x - y) * x * y + (x - y) * (ρ - 1) * y ^ 2) * h
        rcases mul_eq_zero.mp this with e | e
        · left; linear_combination e
        rcases mul_eq_zero.mp e with e | e
        · right; left; linear_combination e
        · right; right; linear_combination e
      · rintro (rfl | rfl | rfl)
        · exact hy
        · rw [mul_pow, hρ3, hy, one_mul]
        · rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, hρ3, hy]; ring
    have d1 : y ≠ ρ * y := by
      intro e
      have : (ρ - 1) * y = 0 := by linear_combination -e
      rcases mul_eq_zero.mp this with e | e
      · exact hρ1 (by linear_combination e)
      · exact hy0 e
    have d2 : ρ * y ≠ ρ ^ 2 * y := by
      intro e
      apply d1
      apply mul_left_cancel₀ hρ0
      linear_combination e
    have d3 : y ≠ ρ ^ 2 * y := by
      intro e
      apply d2
      linear_combination ρ * e + y * hρ3 + e
    rw [hset, Finset.card_insert_of_notMem (by simp [d1, d3]), Finset.card_pair d2, hc]
    norm_num
  · have hc1 : chi h3 ρ h t ≠ 1 := by
      intro e
      have := r_chi h3 ρ h t
      rw [e, map_one] at this
      exact hk this.symm
    have hemp : Finset.univ.filter (fun x : ZMod p => x ^ 3 = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hk
      have hx0 : x ≠ 0 := by rintro rfl; apply ht; rw [← hx]; ring
      rw [← hx, ← pow_mul, (three_k h3).1, ZMod.pow_card_sub_one_eq_one hx0]
    rw [hemp, Finset.card_empty]
    rcases chi_uo h3 ρ h t with e | e | e | e
    · exact absurd e (chi_ne h3 ρ h ht)
    · exact absurd e hc1
    · rw [e]; decide
    · rw [e]; decide

lemma sum_fiber (g : ZMod p → ZMod p) (f : ZMod p → Eis) (n : ZMod p → Eis) [DecidableEq (ZMod p)]
    (hn : ∀ t, (((Finset.univ.filter (fun x : ZMod p => g x = t)).card : ℕ) : Eis) = n t) :
    ∑ x : ZMod p, f (g x) = ∑ t : ZMod p, n t * f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => g x = y), f (g x) =
      ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => g x = y), f y :=
    Finset.sum_congr rfl (fun x hx => congrArg f (Finset.mem_filter.mp hx).2)
  rw [he, Finset.sum_const, nsmul_eq_mul, hn]

/-- The Jacobi sum through the quadratic character. -/
lemma jac_quad (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) :
    ∑ s : ZMod p, chi h3 ρ h s * (quadraticChar (ZMod p) (1 - 4 * s) : Eis) = -pj h3 ρ h := by
  classical
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := two_ne' (p := p) hp2
  rw [pj, neg_neg, jacobiSum]
  have e1 : ∀ x : ZMod p, chi h3 ρ h x * chi h3 ρ h (1 - x) = (fun t => chi h3 ρ h t) (x * (1 - x)) := fun x => by
    simp only [map_mul]
  have hn : ∀ t : ZMod p, (((Finset.univ.filter (fun x : ZMod p => x * (1 - x) = t)).card : ℕ) : Eis) =
      1 + (quadraticChar (ZMod p) (1 - 4 * t) : Eis) := by
    intro t
    have hq := quadraticChar_card_sqrts hF (1 - 4 * t)
    have hc : (Finset.univ.filter (fun x : ZMod p => x * (1 - x) = t)).card =
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = 1 - 4 * t)).card := by
      apply Finset.card_bij (fun x _ => 1 - 2 * x)
      · intro x hx
        have := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← this]; ring
      · intro x _ y _ hxy
        apply mul_left_cancel₀ h2
        linear_combination -hxy
      · intro y hy
        have hy := (Finset.mem_filter.mp hy).2
        refine ⟨(1 - y) / 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h4 : (2 : ZMod p) * 2 ≠ 0 := mul_ne_zero h2 h2
          apply mul_left_cancel₀ h4
          field_simp
          linear_combination -hy
        · field_simp; ring
    have hs : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = 1 - 4 * t)) = {y : ZMod p | y ^ 2 = 1 - 4 * t}.toFinset := by
      ext y; simp
    rw [hc, hs]
    have := congrArg (Int.cast : ℤ → Eis) hq
    push_cast at this
    rw [add_comm]
    exact this
  rw [Finset.sum_congr rfl fun x _ => e1 x, sum_fiber _ _ _ hn]
  have e2 := MulChar.sum_eq_zero_of_ne_one (chi_ne_one h3 ρ h)
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib, e2, zero_add]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma trace1 (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0) {b : ZMod p} (hb : b ≠ 0) :
    (((p : ℤ) + 1 - Nat.card (Eb b).toAffine.Point : ℤ) : Eis) =
      (quadraticChar (ZMod p) b : Eis) * chi h3 ρ h (4 * b) * pj h3 ρ h +
        (quadraticChar (ZMod p) b : Eis) * star (chi h3 ρ h (4 * b)) * star (pj h3 ρ h) := by
  classical
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h3
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := two_ne' (p := p) hp2
  have h4b : -4 * b ≠ 0 := by
    rw [show (-4 : ZMod p) = -(2 * 2) by norm_num]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 h2)) hb
  rw [card_Eb hp2 hp3 hb]
  set c := chi h3 ρ h with hc
  set φ := quadraticChar (ZMod p) with hφ
  have e0 := sum_fiber (fun x : ZMod p => x ^ 3) (fun t => ((φ (t + b) : ℤ) : Eis)) _ (cube_count h3 ρ h)
  have hS1 : ∑ t : ZMod p, c t * ((φ (t + b) : ℤ) : Eis) = -((φ b : ℤ) : Eis) * c (4 * b) * pj h3 ρ h := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-4 * b) h4b)]
    have e : ∀ s : ZMod p, c (Equiv.mulLeft₀ (-4 * b) h4b s) * ((φ (Equiv.mulLeft₀ (-4 * b) h4b s + b) : ℤ) : Eis) =
        ((φ b : ℤ) : Eis) * c (4 * b) * (c s * (φ (1 - 4 * s) : Eis)) := by
      intro s
      show c (-4 * b * s) * ((φ (-4 * b * s + b) : ℤ) : Eis) = _
      rw [show -4 * b * s + b = b * (1 - 4 * s) by ring, show -4 * b * s = (-1) * (4 * b) * s by ring, map_mul φ,
        map_mul c ((-1) * (4 * b)) s, map_mul c (-1) (4 * b), show c (-1) = 1 from chi_neg_one h3 ρ h]
      push_cast; ring
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, jac_quad h3 ρ h]
    ring
  have hS2 : ∑ t : ZMod p, c t ^ 2 * ((φ (t + b) : ℤ) : Eis) = -((φ b : ℤ) : Eis) * star (c (4 * b)) * star (pj h3 ρ h) := by
    have := congrArg star hS1
    rw [star_sum] at this
    rw [star_mul', star_mul', star_neg, star_intCast] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul', star_intCast, uo_star_eq (chi_uo h3 ρ h t)]
  have hS0 : ∑ t : ZMod p, ((φ (t + b) : ℤ) : Eis) = 0 := by
    have : ∑ t : ZMod p, φ (t + b) = 0 := by
      rw [← quadraticChar_sum_zero hF]
      exact Equiv.sum_comp (Equiv.addRight b) (fun t => φ t)
    exact_mod_cast congrArg (Int.cast : ℤ → Eis) this
  push_cast
  rw [e0]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hS0]
  rw [hS1, hS2]
  ring

end Count

end ESextic
namespace BSDLocalModelTransportSextic

open WeierstrassCurve Polynomial

section Points
variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r) (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0 (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

theorem point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial appearing in the registered split multiplicative test. -/
theorem node_formula (A : Type*) [CommRing A] :
    ∃ Q : WeierstrassCurve A → A[X], ∀ W, Q W =
      C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) :=
  ⟨_, fun _ ↦ rfl⟩

theorem nodePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    ((node_formula _).choose W).map φ = (node_formula _).choose (W.map φ) := by
  simp [(node_formula _).choose_spec, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- Integral polynomial identity for the split-node test, with no inverses of
2, 3, or the discriminant. The only denominator is a power of the unit scale. -/
theorem nodePolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (node_formula _).choose (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * ((node_formula _).choose W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, (node_formula _).choose_spec, (node_formula _).choose_spec, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

theorem nodePolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    ((node_formula _).choose (V • W)).Splits ↔ ((node_formula _).choose W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : ((node_formula _).choose U).Splits) :
      ((node_formula _).choose (C' • U)).Splits := by
    rw [nodePolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end Polynomial

section Fiber
variable {F : Type*} [Field F]

open scoped Classical in
/-- The Euler polynomial read directly from a special fiber. -/
theorem fiber_formula (A : Type*) [Field A] :
    ∃ P : WeierstrassCurve A → ℤ[X], ∀ W, P W =
      let q : ℤ := Nat.card A
      let a : ℤ := q + 1 - Nat.card W.toAffine.Point
      if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
      else if W.c₄ ≠ 0 ∧ ((node_formula A).choose W).Splits then 1 - X
      else if W.c₄ ≠ 0 then 1 + X else 1 :=
  ⟨_, fun _ ↦ rfl⟩

theorem fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (fiber_formula _).choose (V • W) = (fiber_formula _).choose W := by
  classical
  simp [(fiber_formula _).choose_spec, variableChange_Δ, variableChange_c₄, nodePolynomial_splits_iff,
    point_card_change W V]


end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
theorem r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- Silverman VII.1.3(b) follows over any integrally closed domain: a change
between integral models whose scale lifts to a unit is itself integral. -/
theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- This formula unfolds the registered local polynomial on its actual chosen
minimal model, including the split/nonsplit and additive branches. -/
theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = (fiber_formula _).choose ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U), ← integralModel_Δ_eq R U,
      ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ ((node_formula _).choose D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec] at hs
      exact hs
  rw [(fiber_formula _).choose_spec]
  unfold localPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

/-- An integral variable change descends to the special fibers of minimal models. -/
theorem reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- Equality of the registered local polynomials when an integral unit-scale
change joins their chosen minimal representatives. -/
theorem localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The registered local polynomial at a DVR is invariant under arbitrary
changes of variables over its fraction field. -/
theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local


end BSDLocalModelTransportSextic


namespace BSDGlobalModelTransportSextic
open WeierstrassCurve

lemma localEulerFactor_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localEulerFactor R = W.localEulerFactor R := by
  simp only [localEulerFactor, localPowerSeries,
    BSDLocalModelTransportSextic.localPolynomial_change R W C]

lemma LFunction_change {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  apply congrArg ArithmeticFunction.eulerProduct
  funext p
  let : (W.baseChange (p.adicCompletion K)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change ((C • W).map (algebraMap K (p.adicCompletion K))).localEulerFactor
    (p.adicCompletionIntegers K) = _
  rw [← map_variableChange]
  exact localEulerFactor_change (p.adicCompletionIntegers K)
    (W.baseChange (p.adicCompletion K)) (C.map (algebraMap K (p.adicCompletion K)))

end BSDGlobalModelTransportSextic

namespace ESextic

/- ### Local factors -/

section DVR
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain WithZero

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The good polynomial. -/
noncomputable def gp (a q : ℤ) : Polynomial ℤ :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2

/-- The unit discriminant model is minimal (after minimumnz, weakBSD.R3.H2.R2.H2.R1.H1). -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀⁄K) := by
  have hint : IsIntegral R (W₀⁄K) := ⟨⟨W₀, rfl⟩⟩
  have hval : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W₀⁄K).Δ = 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (IsLocalRing.notMem_maximalIdeal.mpr hΔ)
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀⁄K) := by
    rw [one_smul]; exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀⁄K)) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨hint1, fun D _ _ => ?_⟩⟩
  show valuation_Δ_aux R (D • W₀⁄K) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₀⁄K)
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀⁄K)).2

theorem localPolynomial_good (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) [(W₀⁄K).IsElliptic] :
    (W₀⁄K).localPolynomial R = gp ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      (Nat.card (W₀.map (IsLocalRing.residue R)).toAffine.Point : ℤ)) (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by
  have hm := isMinimal_of_isUnit_disc R (K := K) W₀ hΔ
  rw [BSDLocalModelTransportSextic.localPolynomial_eq_fiber]
  obtain ⟨C', hC'⟩ := BSDLocalModelTransportSextic.minimal_change_lifts R
    (U := W₀⁄K) (W := (W₀⁄K).minimal R) ((W₀⁄K).exists_isMinimal R).choose rfl
  have hr := BSDLocalModelTransportSextic.reduction_change R (U := W₀⁄K) (V := (W₀⁄K).minimal R) C'
    (by rw [hC']; rfl)
  have hred : (W₀⁄K).reduction R = W₀.map (IsLocalRing.residue R) := by
    have hIM : integralModel R (W₀⁄K) = W₀ := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact baseChange_integralModel_eq R (W₀⁄K)
    unfold reduction
    rw [hIM]
  rw [hr, BSDLocalModelTransportSextic.fiberPolynomial_change,
    (BSDLocalModelTransportSextic.fiber_formula _).choose_spec, hred, if_pos, gp]
  rw [WeierstrassCurve.map_Δ, ne_eq, IsLocalRing.residue_eq_zero_iff]
  exact IsLocalRing.notMem_maximalIdeal.mpr hΔ

variable {R}

lemma Eb_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (b : A) : (Eb b).map f = Eb (f b) := by
  ext <;> simp [Eb]

/-- No good reduction at 2 for `c = 3 mod 4`: the final contradiction in the ring. -/
lemma two_contra (hm : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (h20 : (2 : R) ≠ 0)
    (hres : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ∨ x - 1 ∈ IsLocalRing.maximalIdeal R)
    (h27 : IsUnit (27 : R)) (I : WeierstrassCurve R) (ε : Rˣ) (j : R)
    (hc4 : I.c₄ = 0) (hc6 : I.c₆ = -216 * (3 + 4 * j) * (ε : R) ^ 6) : False := by
  have hmem : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ (2 : R) ∣ x := fun x => by
    rw [hm, Ideal.mem_span_singleton]
  have hunit : ∀ x : R, IsUnit x → ¬ (2 : R) ∣ x := fun x hx h =>
    (IsLocalRing.notMem_maximalIdeal.mpr hx) ((hmem x).mpr h)
  have hI4 : I.c₄ = I.a₁ ^ 4 + 8 * (I.a₁ ^ 2 * I.a₂ + 2 * I.a₂ ^ 2 - 6 * I.a₄ - 3 * I.a₁ * I.a₃) := by
    simp only [c₄, b₂, b₄]; ring
  have ha1 : (2 : R) ∣ I.a₁ := by
    rw [← hmem]
    refine Ideal.IsPrime.mem_of_pow_mem inferInstance 4 ?_
    rw [hmem]
    refine ⟨-(4 * (I.a₁ ^ 2 * I.a₂ + 2 * I.a₂ ^ 2 - 6 * I.a₄ - 3 * I.a₁ * I.a₃)), ?_⟩
    linear_combination hc4 - hI4
  obtain ⟨s, hs⟩ := ha1
  set β := s ^ 2 + I.a₂ with hβ
  set γ := I.a₄ + s * I.a₃ with hγ
  have e4 : I.c₄ = 2 ^ 4 * (β ^ 2 - 3 * γ) := by
    simp only [c₄, b₂, b₄, hs, hβ, hγ]; ring
  have e5 : β ^ 2 = 3 * γ := by
    rw [hc4] at e4
    have := (mul_eq_zero.mp e4.symm).resolve_left (pow_ne_zero _ h20)
    linear_combination this
  have e6 : I.c₆ = 2 ^ 3 * (4 * β ^ 3 - 27 * (I.a₃ ^ 2 + 4 * I.a₆)) := by
    have : I.c₆ = -64 * β ^ 3 + 288 * β * γ - 216 * (I.a₃ ^ 2 + 4 * I.a₆) := by
      simp only [c₆, b₂, b₄, b₆, hs, hβ, hγ]; ring
    rw [this]; linear_combination (-96 * β) * e5
  have e7 : 4 * β ^ 3 - 27 * (I.a₃ ^ 2 + 4 * I.a₆) + 27 * (3 + 4 * j) * (ε : R) ^ 6 = 0 := by
    have : (2 : R) ^ 3 * (4 * β ^ 3 - 27 * (I.a₃ ^ 2 + 4 * I.a₆) + 27 * (3 + 4 * j) * (ε : R) ^ 6) = 0 := by
      linear_combination hc6 - e6
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h20)
  have hε : ¬ (2 : R) ∣ (ε : R) ^ 3 := hunit _ (ε.isUnit.pow 3)
  obtain ⟨y, hy⟩ : (2 : R) ∣ (ε : R) ^ 3 - 1 := by
    rw [← hmem]; exact (hres _).resolve_left (fun h => hε ((hmem _).mp h))
  by_cases h3 : (2 : R) ∣ I.a₃
  · obtain ⟨x, hx⟩ := h3
    apply hunit _ (h27.mul (ε.isUnit.pow 6))
    refine ⟨-(2 * β ^ 3 - 27 * (2 * x ^ 2 + 2 * I.a₆) + 27 * (1 + 2 * j) * (ε : R) ^ 6), ?_⟩
    rw [hx] at e7
    linear_combination (1 : R) * e7
  · obtain ⟨x, hx⟩ : (2 : R) ∣ I.a₃ - 1 := by
      rw [← hmem]; exact (hres _).resolve_left (fun h => h3 ((hmem _).mp h))
    apply hunit _ h27
    have hx' : I.a₃ = 1 + 2 * x := by linear_combination hx
    have hy' : (ε : R) ^ 6 = (1 + 2 * y) ^ 2 := by
      rw [show (ε : R) ^ 6 = ((ε : R) ^ 3) ^ 2 by ring, show (ε : R) ^ 3 = 1 + 2 * y by linear_combination hy]
    rw [hx', hy'] at e7
    refine ⟨-(β ^ 3 - 27 * (x + x ^ 2) - 27 * I.a₆ + 27 * j * (1 + 2 * y) ^ 2 + 27 * 3 * (y + y ^ 2)), ?_⟩
    have h8 : (2 : R) * (27 - 2 * (-(β ^ 3 - 27 * (x + x ^ 2) - 27 * I.a₆ + 27 * j * (1 + 2 * y) ^ 2 + 27 * 3 * (y + y ^ 2)))) = 0 := by
      linear_combination e7
    have := (mul_eq_zero.mp h8).resolve_left h20
    linear_combination this

variable (R)
/-- Bad places: the local factor is trivial. `l` generates the maximal ideal, `b = l ^ e * n`. -/
lemma bad_poly (l : ℕ) (hl : l.Prime) (hm : IsLocalRing.maximalIdeal R = Ideal.span {(l : R)}) (hl0 : (l : R) ≠ 0)
    (b : R) (hu : ∀ n : ℤ, IsCoprime n (l : ℤ) → IsUnit (n : R))
    (hres : l = 2 → ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ∨ x - 1 ∈ IsLocalRing.maximalIdeal R)
    (e : ℕ) (he5 : e ≤ 5) (n : ℤ) (hn : IsCoprime n (l : ℤ)) (hbe : b = l ^ e * n)
    (hb : (l ≠ 2 ∧ l ≠ 3 ∧ 1 ≤ e) ∨ l = 3 ∨ (l = 2 ∧ (e = 4 → n % 4 = 3))) :
    (Eb (algebraMap R K b)).localPolynomial R = 1 := by
  set v := HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) with hv
  have hvl : v (algebraMap R K (l : R)) = exp (-1 : ℤ) := by
    rw [hv, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hl0 hm
  have hvu : ∀ x : R, IsUnit x → v (algebraMap R K x) = 1 := fun x hx =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (IsLocalRing.notMem_maximalIdeal.mpr hx)
  set W := (Eb (algebraMap R K b)).minimal R with hW
  set D := ((Eb (algebraMap R K b)).exists_isMinimal R).choose with hD
  have hWD : W = D • Eb (algebraMap R K b) := rfl
  set u : K := ((D.u⁻¹ : Kˣ) : K) with hudef
  have hu0 : u ≠ 0 := Units.ne_zero _
  have hc4 : W.c₄ = 0 := by
    have e : (Eb (algebraMap R K b)).c₄ = 0 := by
      simp [Eb, c₄, b₂, b₄]
    rw [hWD, variableChange_c₄, e, mul_zero]
  have hc6 : W.c₆ = u ^ 6 * (-864 * algebraMap R K b) := by
    have e : (Eb (algebraMap R K b)).c₆ = -864 * algebraMap R K b := by
      simp [Eb, c₆, b₂, b₄, b₆]; ring
    rw [hWD, variableChange_c₆, e]
  have hΔ : W.Δ = u ^ 12 * (-432 * algebraMap R K b ^ 2) := by
    rw [hWD, variableChange_Δ, Eb_disc]
  have hnm : ¬ W.HasMultiplicativeReduction R := by
    intro h
    have h2 : v W.c₄ = 1 := h.multiplicativeReduction
    rw [hc4, map_zero] at h2
    exact zero_ne_one h2
  have hng : ¬ W.HasGoodReduction R := by
    intro h
    have h3 : v W.Δ = 1 := h.goodReduction
    obtain ⟨m, hm'⟩ : ∃ m : ℤ, v u = exp m := ⟨log (v u), (exp_log (by simpa using hu0)).symm⟩
    -- valuation of the constant
    have hconst : ∀ (f : ℕ) (k : ℤ), IsCoprime k (l : ℤ) → (-432 : ℤ) = l ^ f * k → 12 * m - f - 2 * e = 0 := by
      intro f k hk hfk
      have e1 : (-432 : K) = algebraMap R K (l : R) ^ f * algebraMap R K (k : R) := by
        rw [map_natCast, map_intCast]
        exact_mod_cast congrArg (Int.cast : ℤ → K) hfk
      rw [hΔ, e1, hbe, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, map_mul, map_pow, map_mul, map_pow,
        hvl, hvu _ (hu k hk), hvu _ (hu n hn), hm', mul_one, mul_one, ← exp_nsmul, ← exp_nsmul, ← exp_nsmul,
        ← exp_nsmul, ← exp_add, ← exp_add, ← exp_zero, exp_inj] at h3
      simp at h3
      linarith
    rcases hb with ⟨h2, h3', he1⟩ | h3' | ⟨h2, he4⟩
    · have hco : IsCoprime (-432 : ℤ) (l : ℤ) := by
        have c2 : IsCoprime (2 : ℤ) l := by
          exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_two hl).mpr (Ne.symm h2))
        have c3 : IsCoprime (3 : ℤ) l := by
          exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_three hl).mpr (Ne.symm h3'))
        rw [show (-432 : ℤ) = -(2 ^ 4 * 3 ^ 3) by norm_num]
        exact (IsCoprime.mul_left c2.pow_left c3.pow_left).neg_left
      have := hconst 0 (-432) hco (by norm_num)
      push_cast at this
      omega
    · have := hconst 3 (-16) (by rw [h3']; exact ⟨-1, -5, by norm_num⟩) (by rw [h3']; norm_num)
      push_cast at this
      omega
    · have h4 := hconst 4 (-27) (by rw [h2]; exact ⟨-1, -13, by norm_num⟩) (by rw [h2]; norm_num)
      push_cast at h4
      have he : e = 4 := by omega
      have hm1 : m = 1 := by omega
      have hn4 := he4 he
      -- the unit `2 u`
      have hlu : algebraMap R K (l : R) * u ≠ 0 := mul_ne_zero (by
        intro h0
        rw [h0, map_zero] at hvl
        exact exp_ne_zero hvl.symm) hu0
      obtain ⟨ε, hε⟩ := BSDLocalModelTransportSextic.unit_lifts R (Units.mk0 _ hlu) (by
        show v (algebraMap R K (l : R) * u) = 1
        rw [map_mul, hvl, hm', hm1, ← exp_add, neg_add_cancel, exp_zero])
      have hε' : algebraMap R K (ε : R) = algebraMap R K (l : R) * u := congrArg Units.val hε
      have hinj := IsFractionRing.injective R K
      have hl2 : (l : R) = 2 := by rw [h2]; norm_num
      refine two_contra (R := R) (by rw [hm, hl2]) (by rw [← hl2]; exact hl0) (hres h2)
        (by have := hu 27 (by rw [h2]; exact ⟨1, -13, by norm_num⟩); simpa using this) (integralModel R W) ε ((n / 4 : ℤ) : R) ?_ ?_
      · apply hinj
        rw [integralModel_c₄_eq, hc4, map_zero]
      · apply hinj
        have hn' : (n : R) = 3 + 4 * ((n / 4 : ℤ) : R) := by
          have : n = 3 + 4 * (n / 4) := by omega
          exact_mod_cast congrArg (Int.cast : ℤ → R) this
        rw [← hn', integralModel_c₆_eq, hc6, hbe, he]
        simp only [map_mul, map_pow, map_neg, map_ofNat, hε', hl2]
        ring
  have hns : ¬ W.HasSplitMultiplicativeReduction R := fun h => hnm h.toHasMultiplicativeReduction
  unfold localPolynomial
  simp only [← hW]
  rw [if_neg hng, if_neg hns, if_neg hnm]

end DVR

lemma zmod_two (y : ZMod 2) : y = 0 ∨ y = 1 := by
  revert y; decide

end ESextic
namespace ESextic

/- ### The L-function at prime powers -/

section Place
open WeierstrassCurve IsDedekindDomain NumberField

/-- Point counts transport along ring equivalences (as in weakBSD.R3.H1.R2.H3). -/
lemma card_point_map_equiv {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            simpa using (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by rintro (_ | _) <;> simp }

section Ring
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ) [Fact p.Prime] (e : R ≃+* ℤ_[p])

include e

lemma max_span : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} := by
  ext x
  rw [Ideal.mem_span_singleton, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← MulEquiv.isUnit_map e,
    ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have : (p : ℤ_[p]) = e (p : R) := by rw [map_natCast]
  rw [this]
  exact map_dvd_iff e

lemma unit_of_coprime (n : ℤ) (hn : IsCoprime n (p : ℤ)) : IsUnit (n : R) := by
  rw [← IsLocalRing.notMem_maximalIdeal, max_span R p e, Ideal.mem_span_singleton]
  rintro ⟨t, ht⟩
  obtain ⟨a, b, hab⟩ := hn
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [max_span R p e]; exact Ideal.mem_span_singleton_self _
  have h1 : (1 : R) = p * (a * t + b) := by
    have := congrArg (Int.cast : ℤ → R) hab
    push_cast at this
    rw [← this, ht]; ring
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [h1]; exact Ideal.mul_mem_right _ _ hp
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) this

lemma card_res : Nat.card (IsLocalRing.ResidueField R) = p := by
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField).toEquiv, Nat.card_zmod]

lemma p_ne : (p : R) ≠ 0 := by
  intro h
  have := congrArg e h
  rw [map_natCast, map_zero] at this
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this

lemma poly_good (hp2 : p ≠ 2) (hp3 : p ≠ 3) (B : ℤ) (hB : IsCoprime B (p : ℤ)) :
    (Eb (B : K)).localPolynomial R =
      gp ((p : ℤ) + 1 - Nat.card (Eb (B : ZMod p)).toAffine.Point) p := by
  have hb : (Eb (B : R))⁄K = Eb (B : K) := by
    show (Eb (B : R)).map _ = _
    rw [Eb_map, map_intCast]
  have hΔ : IsUnit (Eb (B : R)).Δ := by
    rw [Eb_disc]
    have : (-432 * (B : R) ^ 2) = ((-432 * B ^ 2 : ℤ) : R) := by push_cast; rfl
    rw [this]
    apply unit_of_coprime R p e
    have c2 : IsCoprime (2 : ℤ) p := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hp2))
    have c3 : IsCoprime (3 : ℤ) p := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_three Fact.out).mpr (Ne.symm hp3))
    rw [show (-432 : ℤ) = -(2 ^ 4 * 3 ^ 3) by norm_num]
    exact IsCoprime.mul_left (IsCoprime.mul_left c2.pow_left c3.pow_left).neg_left hB.pow_left
  have : ((Eb (B : R))⁄K).IsElliptic := by
    constructor
    show IsUnit ((Eb (B : R)).map _).Δ
    rw [map_Δ]
    exact hΔ.map _
  have h := localPolynomial_good R (K := K) (Eb (B : R)) hΔ
  rw [hb, card_res R p e] at h
  rw [h]
  have hc := card_point_map_equiv ((IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField)
    ((Eb (B : R)).map (IsLocalRing.residue R))
  rw [hc, Eb_map, Eb_map]
  congr 5
  simp

lemma res_two (x : R) (hp2 : p = 2) : x ∈ IsLocalRing.maximalIdeal R ∨ x - 1 ∈ IsLocalRing.maximalIdeal R := by
  subst hp2
  let f : IsLocalRing.ResidueField R ≃+* ZMod 2 := (IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField
  rcases zmod_two (f (IsLocalRing.residue R x)) with h | h
  · left
    rw [← IsLocalRing.residue_eq_zero_iff]
    exact (map_eq_zero_iff f f.injective).mp h
  · right
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    exact f.injective (by rw [h, map_one])

lemma poly_bad (B : ℤ) (hB0 : B ≠ 0) (h6 : ¬ ((p : ℤ) ^ 6 ∣ B))
    (hd : (p ≠ 2 ∧ (p : ℤ) ∣ 3 * B) ∨ (p = 2 ∧ ¬ ∃ c : ℤ, B = 16 * c ∧ c % 4 = 1)) :
    (Eb (B : K)).localPolynomial R = 1 := by
  have hpp : p.Prime := Fact.out
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hfin : FiniteMultiplicity (p : ℤ) B := Int.finiteMultiplicity_iff.mpr
    ⟨by simpa using hpp.ne_one, hB0⟩
  obtain ⟨n, hn, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨f, hf⟩ : ∃ f, f = multiplicity (p : ℤ) B := ⟨_, rfl⟩
  rw [← hf] at hn
  have hf5 : f ≤ 5 := by
    by_contra h0
    exact h6 ((pow_dvd_pow (p : ℤ) (by omega)).trans ⟨n, hn⟩)
  have hnc : IsCoprime n (p : ℤ) := ((Prime.coprime_iff_not_dvd hpi).mpr hnd).symm
  have h := bad_poly R (K := K) p hpp (max_span R p e) (p_ne R p e) (B : R)
    (unit_of_coprime R p e) (fun h2 x => res_two R p e x h2) f hf5 n hnc
    (by conv_lhs => rw [hn]
        push_cast; rfl) ?_
  · rwa [map_intCast] at h
  rcases hd with ⟨hp2, hd⟩ | ⟨hp2, hd⟩
  · by_cases hp3 : p = 3
    · right; left; exact hp3
    · left
      refine ⟨hp2, hp3, ?_⟩
      have hpB : (p : ℤ) ∣ B := by
        rcases hpi.dvd_mul.mp hd with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (by exact_mod_cast h)) hp3
        · exact h
      by_contra h0
      have h0 : f = 0 := by omega
      rw [h0, pow_zero, one_mul] at hn
      exact hnd (hn ▸ hpB)
  · right; right
    refine ⟨hp2, fun hf4 => ?_⟩
    rw [hp2] at hnd
    rw [hf4, hp2] at hn
    by_contra h3
    exact hd ⟨n, by rw [hn]; norm_num, by push_cast at hnd; omega⟩

/-- The curve `y² + y = x³ + d`. -/
def Wd {A : Type*} [CommRing A] (d : A) : WeierstrassCurve A := ⟨0, 0, 1, 0, d⟩

omit e [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Field K] [Fact p.Prime] in
lemma Wd_disc {A : Type*} [CommRing A] (d : A) : (Wd d).Δ = -27 * (1 + 4 * d) ^ 2 := by
  simp [Wd, Δ, b₂, b₄, b₆, b₈]

omit e [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Field K] [Fact p.Prime] in
lemma Wd_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (d : A) : (Wd d).map f = Wd (f d) := by
  ext <;> simp [Wd]

omit e [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [Field K] [Fact p.Prime] in
lemma card_Wd (d : ZMod 2) : Nat.card (Wd d).toAffine.Point = 3 := by
  have : (Wd d).IsElliptic := by
    constructor
    rw [Wd_disc, isUnit_iff_ne_zero]
    revert d; decide
  have heq : ∀ x y : ZMod 2, (Wd d).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + d := by
    intro x y
    simp [Affine.equation_iff, Wd]
  have eqv := (Wd d).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : ZMod 2 × ZMod 2 => heq xy.1 xy.2)).optionCongr)
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
  clear eqv heq this
  revert d; decide

lemma poly_good2 [CharZero K] (hp2 : p = 2) (d : ℤ) :
    (Eb ((16 * (4 * d + 1) : ℤ) : K)).localPolynomial R = gp 0 2 := by
  subst hp2
  have hb : (Wd (d : R))⁄K = Wd (d : K) := by
    show (Wd (d : R)).map _ = _
    rw [Wd_map, map_intCast]
  have hΔ : IsUnit (Wd (d : R)).Δ := by
    rw [Wd_disc]
    have : (-27 * (1 + 4 * (d : R)) ^ 2) = ((-27 * (1 + 4 * d) ^ 2 : ℤ) : R) := by push_cast; rfl
    rw [this]
    apply unit_of_coprime R 2 e
    have c1 : IsCoprime (-27 : ℤ) ((2 : ℕ) : ℤ) := ⟨1, 14, by norm_num⟩
    have c2 : IsCoprime (1 + 4 * d : ℤ) ((2 : ℕ) : ℤ) := ⟨1, -2 * d, by push_cast; ring⟩
    exact IsCoprime.mul_left c1 c2.pow_left
  have : ((Wd (d : R))⁄K).IsElliptic := by
    constructor
    show IsUnit ((Wd (d : R)).map _).Δ
    rw [map_Δ]
    exact hΔ.map _
  have h := localPolynomial_good R (K := K) (Wd (d : R)) hΔ
  rw [card_res R 2 e] at h
  have hc := card_point_map_equiv ((IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField)
    ((Wd (d : R)).map (IsLocalRing.residue R))
  rw [hc, Wd_map, Wd_map, card_Wd] at h
  have hE : (Eb ((16 * (4 * d + 1) : ℤ) : K)).IsElliptic := by
    constructor
    rw [Eb_disc, isUnit_iff_ne_zero]
    have h0 : ((16 * (4 * d + 1) : ℤ) : K) ≠ 0 := by
      exact_mod_cast (show (16 * (4 * d + 1) : ℤ) ≠ 0 by omega)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  let J : VariableChange K := ⟨Units.mk0 (2 : K) h20, 0, 0, 4⟩
  have hJ : J • Eb ((16 * (4 * d + 1) : ℤ) : K) = (Wd (d : R))⁄K := by
    rw [hb]
    ext
    · simp [J, Eb, Wd, variableChange_a₁]
    · simp [J, Eb, Wd, variableChange_a₂]
    · simp [J, Eb, Wd, variableChange_a₃]; norm_num
    · simp [J, Eb, Wd, variableChange_a₄]
    · simp [J, Eb, Wd, variableChange_a₆]; field_simp; ring
  rw [← BSDLocalModelTransportSextic.localPolynomial_change R _ J, hJ, h]
  norm_num

end Ring

/-- The coefficients `1 / poly`. -/
noncomputable def ic (P : Polynomial ℤ) (k : ℕ) : ℤ := (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k

lemma ic_one {k : ℕ} (hk : 1 ≤ k) : ic 1 k = 0 := by
  have h := PowerSeries.mul_invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 (by simp)
  rw [Polynomial.coe_one, one_mul] at h
  rw [ic, Polynomial.coe_one, h, PowerSeries.coeff_one, if_neg (by omega)]

lemma ic_gp (a q : ℤ) : ic (gp a q) 0 = 1 ∧ ic (gp a q) 1 = a ∧
    ∀ k, ic (gp a q) (k + 2) = a * ic (gp a q) (k + 1) - q * ic (gp a q) k := by
  have h := PowerSeries.mul_invOfUnit ((gp a q : Polynomial ℤ) : PowerSeries ℤ) 1 (by simp [gp])
  set F := PowerSeries.invOfUnit ((gp a q : Polynomial ℤ) : PowerSeries ℤ) 1 with hF
  have h' : F - PowerSeries.C a * (PowerSeries.X * F) + PowerSeries.C q * (PowerSeries.X ^ 2 * F) = 1 := by
    rw [← h, gp]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
    ring
  have hc : ∀ k, F.coeff k - a * (PowerSeries.X * F).coeff k + q * (PowerSeries.X ^ 2 * F).coeff k =
      (1 : PowerSeries ℤ).coeff k := by
    intro k
    rw [← h', map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have e0 : F.coeff 0 = 1 := by
    have := hc 0
    simpa [PowerSeries.coeff_X_pow_mul'] using this
  have e1 : F.coeff 1 = a := by
    have := hc 1
    rw [show (1 : ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul, e0, PowerSeries.coeff_X_pow_mul', if_neg (by norm_num),
      PowerSeries.coeff_one, if_neg (by norm_num)] at this
    linarith
  refine ⟨e0, e1, fun k => ?_⟩
  have := hc (k + 2)
  rw [PowerSeries.coeff_X_pow_mul, show k + 2 = (k + 1) + 1 by rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_one, if_neg (by omega)] at this
  show F.coeff (k + 2) = a * F.coeff (k + 1) - q * F.coeff k
  linarith

/-- Trivial at powers of `P`. -/
def Zp (P : ℕ) (G : ArithmeticFunction ℤ) : Prop := G 1 = 1 ∧ ∀ i, 1 ≤ i → G (P ^ i) = 0

lemma mul_Zp {P : ℕ} (hP : P.Prime) (F G : ArithmeticFunction ℤ) (hG : Zp P G) (k : ℕ) :
    (F * G) (P ^ k) = F (P ^ k) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (P ^ k, 1)]
  · simp [hG.1]
  · rintro ⟨x, y⟩ hxy hne
    rw [Nat.mem_divisorsAntidiagonal] at hxy
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hP).mp (Dvd.intro_left x hxy.1)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exfalso; apply hne
      have := hxy.1
      simp only [pow_zero, mul_one] at this ⊢
      rw [this]
    · simp only
      rw [hG.2 j hj0, mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero _ hP.ne_zero⟩) h

lemma Zp_mul {P : ℕ} (hP : P.Prime) {F G : ArithmeticFunction ℤ} (hF : Zp P F) (hG : Zp P G) : Zp P (F * G) := by
  refine ⟨by simp [hF.1, hG.1], fun i hi => ?_⟩
  rw [mul_Zp hP _ _ hG]; exact hF.2 i hi

lemma Zp_prod {P : ℕ} (hP : P.Prime) {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h : ∀ i ∈ s, Zp P (f i)) : Zp P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [Finset.prod_empty, ArithmeticFunction.one_apply, if_neg]
    have := Nat.one_lt_pow (by omega : i ≠ 0) hP.one_lt
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Zp_mul hP (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma const_one {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (W : WeierstrassCurve K) : (W.localPowerSeries R).constantCoeff = 1 := by
  simp [WeierstrassCurve.localPowerSeries]

abbrev Pl := HeightOneSpectrum (𝓞 ℚ)

/-- The rational prime below a place. -/
noncomputable def pv (v : Pl) : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes)

lemma pv_prime (v : Pl) : (pv v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2

instance pvFact (v : Pl) : Fact (pv v).Prime := ⟨pv_prime v⟩

lemma pv_inj {v w : Pl} (h : pv v = pv w) : v = w :=
  Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

noncomputable def ev (v : Pl) : v.adicCompletionIntegers ℚ ≃+* ℤ_[pv v] :=
  (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv

lemma card_pl (v : Pl) : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = pv v :=
  card_res _ _ (ev v)

theorem LFunction_pow (E : WeierstrassCurve ℚ) (v : Pl) (k : ℕ) :
    E.LFunction (pv v ^ k) =
      ic ((E⁄(v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)) k := by
  classical
  let q : Pl → ℕ := fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hq : ∀ v, q v = pv v := card_pl
  let f : Pl → PowerSeries ℤ := fun v => (E⁄(v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := by
    refine ⟨fun n => ?_⟩
    refine Set.Finite.of_finite_image (f := q) ((Set.finite_Iic n).subset ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩; exact hv
    · intro a _ b _ hab
      exact pv_inj (by rw [← hq, ← hq]; exact hab)
  have hlim := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f (fun v => const_one _) (pv v ^ k)
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hlim
  have h := hs0 (insert v s0) (Finset.subset_insert _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v s0), mul_Zp (pv_prime v)] at h
  · have e1 : E.LFunction (pv v ^ k) = ArithmeticFunction.ofPowerSeries (q v) (f v) (pv v ^ k) := h.symm
    rw [e1, hq v, ArithmeticFunction.ofPowerSeries_apply_pow (pv_prime v).one_lt]
    rfl
  · refine Zp_prod (pv_prime v) _ _ fun w hw => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have h1 : 1 < q w := by rw [hq]; exact (pv_prime w).one_lt
    refine ⟨by rw [ArithmeticFunction.ofPowerSeries_apply_one]; exact const_one _, fun i hi => ?_⟩
    rw [ArithmeticFunction.ofPowerSeries_apply h1, Function.extend_apply']
    · rfl
    · rintro ⟨j, hj⟩
      have hj' : pv w ^ j = pv v ^ i := by rw [← hq w]; exact hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have := Nat.one_lt_pow (by omega : i ≠ 0) (pv_prime v).one_lt
        rw [← hj', pow_zero] at this; omega
      · have hd : pv w ∣ pv v := (pv_prime w).dvd_of_dvd_pow (hj' ▸ dvd_pow_self _ (by omega))
        exact hwv (pv_inj ((Nat.prime_dvd_prime_iff_eq (pv_prime w) (pv_prime v)).mp hd))

lemma exists_pl (P : ℕ) (hP : P.Prime) : ∃ v : Pl, pv v = P :=
  ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨P, hP⟩, 
    congrArg Subtype.val (Equiv.apply_symm_apply Rat.HeightOneSpectrum.primesEquiv (⟨P, hP⟩ : Nat.Primes))⟩

lemma Eb_base (B : ℤ) (v : Pl) : (Eb (B : ℚ))⁄(v.adicCompletion ℚ) = Eb (B : v.adicCompletion ℚ) := by
  show (Eb (B : ℚ)).map _ = _
  rw [Eb_map, map_intCast]

theorem L_good (B : ℤ) (P : ℕ) [hP : Fact P.Prime] (hp2 : P ≠ 2) (hp3 : P ≠ 3) (hB : IsCoprime B (P : ℤ)) (k : ℕ) :
    (Eb (B : ℚ)).LFunction (P ^ k) = ic (gp ((P : ℤ) + 1 - Nat.card (Eb (B : ZMod P)).toAffine.Point) P) k := by
  obtain ⟨v, rfl⟩ := exists_pl P hP.out
  rw [LFunction_pow, Eb_base, poly_good (v.adicCompletionIntegers ℚ) (pv v) (ev v) hp2 hp3 B hB]

theorem L_good2 (d : ℤ) (k : ℕ) :
    (Eb ((16 * (4 * d + 1) : ℤ) : ℚ)).LFunction (2 ^ k) = ic (gp 0 2) k := by
  obtain ⟨v, hv⟩ := exists_pl 2 Nat.prime_two
  have : CharZero (v.adicCompletion ℚ) := algebraRat.charZero _
  have h := LFunction_pow (Eb ((16 * (4 * d + 1) : ℤ) : ℚ)) v k
  rw [Eb_base, poly_good2 (v.adicCompletionIntegers ℚ) (pv v) (ev v) hv d, hv] at h
  exact h

theorem L_bad (B : ℤ) (hB0 : B ≠ 0) (P : ℕ) [hP : Fact P.Prime] (h6 : ¬ ((P : ℤ) ^ 6 ∣ B))
    (hd : (P ≠ 2 ∧ (P : ℤ) ∣ 3 * B) ∨ (P = 2 ∧ ¬ ∃ c : ℤ, B = 16 * c ∧ c % 4 = 1))
    {k : ℕ} (hk : 1 ≤ k) : (Eb (B : ℚ)).LFunction (P ^ k) = 0 := by
  obtain ⟨v, rfl⟩ := exists_pl P hP.out
  rw [LFunction_pow, Eb_base, poly_bad (v.adicCompletionIntegers ℚ) (pv v) (ev v) B hB0 h6 hd, ic_one hk]

lemma L_twist (B : ℤ) (hB : B ≠ 0) (q : ℕ) (hq : q ≠ 0) :
    (Eb (((q : ℤ) ^ 6 * B : ℤ) : ℚ)).LFunction = (Eb (B : ℚ)).LFunction := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have : (Eb (B : ℚ)).IsElliptic := by
    constructor
    rw [Eb_disc, isUnit_iff_ne_zero]
    have : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ this)
  let C : VariableChange ℚ := ⟨(Units.mk0 (q : ℚ) hq')⁻¹, 0, 0, 0⟩
  have : C • (Eb (B : ℚ)) = Eb (((q : ℤ) ^ 6 * B : ℤ) : ℚ) := by
    ext <;> simp [C, Eb, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆]
  rw [← this]
  exact BSDGlobalModelTransportSextic.LFunction_change _ _

theorem sixth_free (A : ℤ) (hA : A ≠ 0) : ∃ B : ℤ, B ≠ 0 ∧ (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 6 ∣ B)) ∧
    (Eb (A : ℚ)).LFunction = (Eb (B : ℚ)).LFunction := by
  induction hn : A.natAbs using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 6 ∣ A)
    · exact ⟨A, hA, h, rfl⟩
    · push Not at h
      obtain ⟨q, hq, A', rfl⟩ := h
      have hA' : A' ≠ 0 := fun h => hA (by rw [h, mul_zero])
      have hlt : A'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have h1 : 1 < q ^ 6 := Nat.one_lt_pow (by norm_num) hq.one_lt
        have h2 : 0 < A'.natAbs := Int.natAbs_pos.mpr hA'
        nlinarith
      obtain ⟨B, hB, hB4, hL⟩ := ih _ hlt A' hA' rfl
      exact ⟨B, hB, hB4, (L_twist A' hA' q hq.ne_zero).trans hL⟩

end Place

end ESextic
namespace ESextic
open scoped QuadraticAlgebra

/- ### Assembly -/

section Final

lemma primary_congr {z w : Eis} (h : (3 : Eis) ∣ z - w) : Primary z ↔ Primary w := by
  unfold Primary
  rw [show z - 1 = (z - w) + (w - 1) by ring, dvd_add_right h]

open Classical in
/-- Coefficient function on residues. -/
noncomputable def ph (M : ℕ) (η : Eis → Eis) (t : ZMod M × ZMod M) : ℂ :=
  if Primary ⟨t.1.val, t.2.val⟩ then toC (η ⟨t.1.val, t.2.val⟩) else 0

lemma rep_dvd (M : ℕ) [NeZero M] (z : ℤ × ℤ) :
    (M : Eis) ∣ (⟨((z.1 : ZMod M)).val, ((z.2 : ZMod M)).val⟩ : Eis) - ⟨z.1, z.2⟩ := by
  have h : ∀ a : ℤ, (M : ℤ) ∣ ((a : ZMod M).val : ℤ) - a := by
    intro a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  obtain ⟨s, hs⟩ := h z.1
  obtain ⟨t, ht⟩ := h z.2
  refine ⟨⟨s, t⟩, ?_⟩
  ext
  · simpa using hs
  · simpa using ht

open Classical in
lemma ph_red {M : ℕ} [NeZero M] {m : ℕ} (hm : m ∣ M) (h3 : 3 ∣ M) {η : Eis → Eis}
    (hper : ∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w) (z : ℤ × ℤ) :
    ph M η (EThSextic.red M z) = if Primary ⟨z.1, z.2⟩ then toC (η ⟨z.1, z.2⟩) else 0 := by
  have hd := rep_dvd M z
  have e := primary_congr ((show (3 : Eis) ∣ M from by exact_mod_cast Nat.cast_dvd_cast (α := Eis) h3).trans hd)
  unfold ph EThSextic.red
  simp only
  by_cases hz : Primary ⟨z.1, z.2⟩
  · rw [if_pos hz, if_pos (e.mpr hz), hper _ _ (e.mpr hz) hz ((Nat.cast_dvd_cast hm).trans hd)]
  · rw [if_neg hz, if_neg (fun h => hz (e.mp h))]

lemma primary_int {k : ℤ} (hk : k % 3 = 1) : Primary (k : Eis) := by
  rw [primary_iff]; simp; omega

lemma ph_inv {M : ℕ} [NeZero M] {m : ℕ} (hm : m ∣ M) (h3 : 3 ∣ M) {D : ℤ} (hD : D ∣ M) {η : Eis → Eis}
    (hpm : PM η) (hper : ∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w)
    (hint : ∀ k : ℤ, k % 3 = 1 → IsCoprime k D → η (k : Eis) = 1) : EThSextic.Inv (ph M η) := by
  intro p _ hp3 hcop t
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective t.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective t.2
  have ht : t = EThSextic.red M (x, y) := Prod.ext hx.symm hy.symm
  have hpt : ((p : ZMod M) * t.1, (p : ZMod M) * t.2) = EThSextic.red M ((p : ℤ) * x, (p : ℤ) * y) := by
    rw [← hx, ← hy]; simp [EThSextic.red]
  rw [hpt, ht, ph_red hm h3 hper, ph_red hm h3 hper]
  have hpP : Primary ((p : ℤ) : Eis) := primary_int (by omega)
  have e : (⟨(p : ℤ) * x, (p : ℤ) * y⟩ : Eis) = ((p : ℤ) : Eis) * ⟨x, y⟩ := by
    ext <;> simp
  have hco : IsCoprime (p : ℤ) D := by
    have : IsCoprime (p : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    exact this.of_isCoprime_of_dvd_right hD
  have hiff : Primary (⟨(p : ℤ) * x, (p : ℤ) * y⟩ : Eis) ↔ Primary (⟨x, y⟩ : Eis) := by
    rw [e]; exact primary_mul_iff hpP
  by_cases hz : Primary (⟨x, y⟩ : Eis)
  · have he : η (⟨(p : ℤ) * x, (p : ℤ) * y⟩ : Eis) = η (⟨x, y⟩ : Eis) := by
      rw [e, hpm _ _ hpP hz, hint _ (by omega) hco, one_mul]
    rw [if_pos (hiff.mpr hz), if_pos hz, he]
  · rw [if_neg (fun h => hz (hiff.mp h)), if_neg hz]

lemma co_mass {M : ℕ} [NeZero M] {m : ℕ} (hm : m ∣ M) (h3 : 3 ∣ M) {η : Eis → Eis}
    (hper : ∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w) (n : ℕ) :
    EThSextic.co (ph M η) n = toC (mass (fun z => η z * z) n) := by
  classical
  let eq : Eis ≃ ℤ × ℤ := ⟨fun z => (z.re, z.im), fun z => ⟨z.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [EThSextic.co, ← eq.tsum_eq, tsum_eq_sum (s := shell n)]
  · rw [mass, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    have hn' : z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) := by
      rw [← norm_sq, ← hn, natAbs_norm]
    show (if z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) then ph M η (EThSextic.red M (z.re, z.im)) * EThSextic.w (z.re, z.im) else 0) = _
    rw [if_pos hn', ph_red hm h3 hper, if_pos hP, map_mul]
    rfl
  · intro z hz
    show (if z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) then ph M η (EThSextic.red M (z.re, z.im)) * EThSextic.w (z.re, z.im) else 0) = _
    by_cases hn : z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ)
    · rw [if_pos hn, ph_red hm h3 hper, if_neg, zero_mul]
      intro hP
      exact hz (mem_shell.mpr ⟨hP, by rw [norm_sq]; exact (congrArg Int.natAbs hn).trans (Int.natAbs_natCast n)⟩)
    · rw [if_neg hn]

/-- Two-step recurrences determine a sequence. -/
lemma rec_unique {f g : ℕ → Eis} {a b : Eis} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ k, f (k + 2) = a * f (k + 1) - b * f k) (hg : ∀ k, g (k + 2) = a * g (k + 1) - b * g k) (k : ℕ) :
    f k = g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 => rw [hf, hg, ih k (by omega), ih (k + 1) (by omega)]

/-- The cusp form attached to a sextic symbol. -/
theorem assemble (B D : ℤ) (hD : D ≠ 0) (hSx : Sx B D) (L : ℕ → ℤ)
    (hbad : ∀ P : ℕ, P.Prime → (P = 3 ∨ (P : ℤ) ∣ D) → ∀ k, 1 ≤ k → L (P ^ k) = 0)
    (hgood : ∀ P : ℕ, ∀ _ : Fact P.Prime, P ≠ 3 → ¬ (P : ℤ) ∣ D → ∃ a : ℤ, (∀ k, L (P ^ k) = ic (gp a P) k) ∧
      (P % 3 = 2 → a = 0) ∧
      (P % 3 = 1 → (B : ZMod P) ≠ 0 ∧ a = (P : ℤ) + 1 - Nat.card (Eb (B : ZMod P)).toAffine.Point)) :
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
        (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (L (p ^ k) : ℂ)) := by
  obtain ⟨m, hm, η, hpm, hper, hint, hzero, hval⟩ := hSx
  let M : ℕ := 3 * m * D.natAbs
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm.ne') (Int.natAbs_ne_zero.mpr hD)
  have : NeZero M := ⟨hM0⟩
  have hmM : m ∣ M := ⟨3 * D.natAbs, by simp only [M]; ring⟩
  have h3M : 3 ∣ M := ⟨m * D.natAbs, by simp only [M]; ring⟩
  have hDM : D ∣ (M : ℤ) := by
    refine (Int.dvd_natAbs.mpr dvd_rfl).trans ?_
    exact_mod_cast (⟨3 * m, by simp only [M]; ring⟩ : D.natAbs ∣ M)
  obtain ⟨f, hf⟩ := EThSextic.cusp_form (ph M η) (ph_inv hmM h3M hDM hpm hper hint)
  let g : Eis → Eis := fun z => η z * z
  have hg : PM g := fun v w hv hw => by
    simp only [g]; rw [hpm v w hv hw]; ring
  have hco : ∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = toC (mass g n) := fun n => by
    rw [hf, co_mass hmM h3M hper]
  have hη1 : η 1 = 1 := by
    have := hint 1 (by norm_num) isCoprime_one_left
    simpa using this
  have hg1 : mass g 1 = 1 := mass_one (by simp [g, hη1])
  refine ⟨3 * M ^ 2, Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hM0)), f, ?_, ?_, ?_⟩
  · rw [hco, hg1, map_one]
  · intro a b hab
    rw [hco, hco, hco, mass_mul hg hab, map_mul]
  · intro P hP k hk
    have hPf : Fact P.Prime := ⟨hP⟩
    have hPi : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
    rw [hco]
    by_cases hd : P = 3 ∨ (P : ℤ) ∣ D
    · rw [hbad P hP hd k hk]
      have : mass g (P ^ k) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        obtain ⟨hzP, hzn⟩ := mem_shell.mp hz
        have hnorm : (P : ℤ) ∣ z.norm := by
          rw [← Int.dvd_natAbs, hzn]
          exact_mod_cast dvd_pow_self P (by omega)
        rcases hd with h3 | hPD
        · exfalso
          have := primary_norm hzP
          rw [h3] at hnorm
          push_cast at hnorm
          omega
        · simp only [g]
          rw [hzero P hP hPD z hzP hnorm, zero_mul]
      rw [this]; simp
    · push Not at hd
      obtain ⟨hP3, hPD⟩ := hd
      obtain ⟨a, hL, ha2, ha1⟩ := hgood P hPf hP3 hPD
      have hmod : P % 3 = 1 ∨ P % 3 = 2 := by
        have h : ¬ 3 ∣ P := fun h => hP3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp h).symm
        omega
      have hcop : IsCoprime (P : ℤ) D := (Prime.coprime_iff_not_dvd hPi).mpr hPD
      rw [hL k]
      obtain ⟨c0, c1, crec⟩ := ic_gp a P
      have key : mass g (P ^ k) = ((ic (gp a P) k : ℤ) : Eis) := by
        rcases hmod with h3 | h3
        · obtain ⟨hB0, ha⟩ := ha1 h3
          obtain ⟨ρ, hρ⟩ := EThSextic.exists_rho (p := P) h3
          have hs := pj_mem h3 ρ hρ
          have hne := distinct_star_of_prime hP (mem_shell.mp hs).2
          have e1 := hval P hPf h3 hPD ρ hρ
          have e2 := hval P hPf h3 hPD (ρ ^ 2) (conj_h ρ hρ)
          rw [← star_pj h3 ρ hρ, chi_conj h3 ρ hρ] at e2
          have h4 : (4 : ZMod P) ≠ 0 := by
            have hP2 : P ≠ 2 := by rintro rfl; norm_num at h3
            rw [show (4 : ZMod P) = 2 * 2 by norm_num]
            exact mul_ne_zero (two_ne' hP2) (two_ne' hP2)
          have hga : g (pj h3 ρ hρ) + g (star (pj h3 ρ hρ)) = (a : Eis) := by
            rw [ha, trace1 h3 ρ hρ hB0]
            simp only [g]
            rw [e1, e2]
          have hgb : g (pj h3 ρ hρ) * g (star (pj h3 ρ hρ)) = (P : Eis) := by
            have h1 := chi_star_mul h3 ρ hρ (mul_ne_zero h4 hB0)
            have h2 := pj_mul_star h3 ρ hρ
            have h5 : ((quadraticChar (ZMod P) (B : ZMod P) : ℤ) : Eis) ^ 2 = 1 := by
              exact_mod_cast congrArg (Int.cast : ℤ → Eis) (quadraticChar_sq_one hB0)
            simp only [g]
            rw [e1, e2]
            linear_combination (((quadraticChar (ZMod P) (B : ZMod P) : ℤ) : Eis) ^ 2 * (pj h3 ρ hρ * star (pj h3 ρ hρ))) * h1 +
              (pj h3 ρ hρ * star (pj h3 ρ hρ)) * h5 + h2
          refine rec_unique (f := fun k => mass g (P ^ k)) (g := fun k => ((ic (gp a P) k : ℤ) : Eis))
            (a := (a : Eis)) (b := (P : Eis)) ?_ ?_ ?_ ?_ k
          · simp only [pow_zero, hg1, c0, Int.cast_one]
          · simp only [pow_one, c1]
            rw [mass, shell_split_prime hP hs, Finset.sum_pair hne, hga]
          · intro k
            rw [split_recurrence hg hP hs hne k, hga, hgb]
          · intro k
            rw [crec]; push_cast; rfl
        · have ha := ha2 h3
          have e3 : η (-(P : Eis)) = 1 := by
            have := hint (-(P : ℤ)) (by omega) hcop.neg_left
            push_cast at this
            exact this
          refine rec_unique (f := fun k => mass g (P ^ k)) (g := fun k => ((ic (gp a P) k : ℤ) : Eis))
            (a := (a : Eis)) (b := (P : Eis)) ?_ ?_ ?_ ?_ k
          · simp only [pow_zero, hg1, c0, Int.cast_one]
          · simp only [pow_one, c1]
            rw [mass, inert_shell hP h3, Finset.sum_empty, ha, Int.cast_zero]
          · intro k
            rw [inert_recurrence hg hP h3 k, ha]
            simp only [g]
            rw [e3]; push_cast; ring
          · intro k
            rw [crec]; push_cast; rfl
      rw [key, map_intCast]

theorem main (A : ℤ) (hA : A ≠ 0) : ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
        (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = ((Eb (A : ℚ)).LFunction (p ^ k) : ℂ)) := by
  obtain ⟨B, hB, hB6, hL⟩ := sixth_free A hA
  rw [hL]
  -- the good primes at least five
  have hgood5 : ∀ P : ℕ, ∀ _ : Fact P.Prime, P ≠ 2 → P ≠ 3 → ¬ (P : ℤ) ∣ B → ∃ a : ℤ,
      (∀ k, (Eb (B : ℚ)).LFunction (P ^ k) = ic (gp a P) k) ∧ (P % 3 = 2 → a = 0) ∧
      (P % 3 = 1 → (B : ZMod P) ≠ 0 ∧ a = (P : ℤ) + 1 - Nat.card (Eb (B : ZMod P)).toAffine.Point) := by
    intro P hP hP2 hP3 hPB
    have hPi : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
    have hcop : IsCoprime B (P : ℤ) := ((Prime.coprime_iff_not_dvd hPi).mpr hPB).symm
    have hB0 : (B : ZMod P) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨_, fun k => L_good B P hP2 hP3 hcop k, fun h => trace2 hP2 h hB0, fun _ => ⟨hB0, rfl⟩⟩
  by_cases hc : ∃ c : ℤ, B = 16 * c ∧ c % 4 = 1
  · obtain ⟨c, rfl, hc4⟩ := hc
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc4
    refine assemble (16 * c) c hc0 (sx_good2 c hc4) (Eb ((16 * c : ℤ) : ℚ)).LFunction ?_ ?_
    · intro P hP hd k hk
      have : Fact P.Prime := ⟨hP⟩
      refine L_bad (16 * c) hB P (hB6 P hP) (Or.inl ⟨?_, ?_⟩) hk
      · rintro rfl
        rcases hd with h | h
        · norm_num at h
        · push_cast at h; omega
      · rcases hd with h | h
        · rw [h]; exact dvd_mul_right _ _
        · exact (h.mul_left _).mul_left _
    · intro P hP hP3 hPc
      by_cases hP2 : P = 2
      · subst hP2
        refine ⟨0, fun k => ?_, fun _ => rfl, fun h => by norm_num at h⟩
        have := L_good2 (c / 4) k
        rw [show 4 * (c / 4) + 1 = c by omega] at this
        exact_mod_cast this
      · refine hgood5 P hP hP2 hP3 fun h => ?_
        have hPi : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
        rcases hPi.dvd_mul.mp h with h | h
        · have h2 : (P : ℤ) ∣ 2 := hPi.dvd_of_dvd_pow (n := 4) (by norm_num; exact h)
          exact hP2 ((Nat.prime_dvd_prime_iff_eq hP.out Nat.prime_two).mp (by exact_mod_cast h2))
        · exact hPc h
  · refine assemble B (2 * B) (mul_ne_zero two_ne_zero hB) (sx_general B hB) (Eb (B : ℚ)).LFunction ?_ ?_
    · intro P hP hd k hk
      have : Fact P.Prime := ⟨hP⟩
      have hPi : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
      refine L_bad B hB P (hB6 P hP) ?_ hk
      by_cases hP2 : P = 2
      · exact Or.inr ⟨hP2, hc⟩
      · left
        refine ⟨hP2, ?_⟩
        rcases hd with h | h
        · rw [h]; exact dvd_mul_right _ _
        · rcases hPi.dvd_mul.mp h with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp (by exact_mod_cast h)) hP2
          · exact h.mul_left _
    · intro P hP hP3 hPD
      refine hgood5 P hP ?_ hP3 fun h => hPD (h.mul_left _)
      rintro rfl
      exact hPD (dvd_mul_right _ _)

end Final

end ESextic

namespace ESexticRat
open WeierstrassCurve ESextic

theorem L_mult (E : WeierstrassCurve ℚ) : E.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _ ?_
  · rw [card_pl v]
    exact (pv_prime v).isPrimePow
  · exact const_one _

/-- A rational coefficient can be replaced by an integer. -/
theorem L_rat (a : ℚ) (ha : a ≠ 0) : ∃ A : ℤ, A ≠ 0 ∧
    (Eb (A : ℚ)).LFunction = (Eb a).LFunction := by
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have : (Eb a).IsElliptic := by
    constructor
    rw [Eb_disc, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  refine ⟨a.num * (a.den : ℤ) ^ 5, mul_ne_zero (Rat.num_ne_zero.mpr ha)
    (pow_ne_zero _ (by exact_mod_cast a.den_ne_zero)), ?_⟩
  let C : VariableChange ℚ := ⟨(Units.mk0 (a.den : ℚ) hd)⁻¹, 0, 0, 0⟩
  have hA : (a.den : ℚ) ^ 6 * a = ((a.num * (a.den : ℤ) ^ 5 : ℤ) : ℚ) := by
    push_cast
    have := Rat.mul_den_eq_num a
    linear_combination (a.den : ℚ) ^ 5 * this
  have : C • (Eb a) = Eb (((a.num * (a.den : ℤ) ^ 5 : ℤ) : ℚ)) := by
    rw [← hA]
    ext <;> simp [C, Eb, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆]
  rw [← this]
  exact BSDGlobalModelTransportSextic.LFunction_change _ _

end ESexticRat

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H2 := by
  intro a ha W
  obtain ⟨A, hA, hL⟩ := ESexticRat.L_rat a ha
  obtain ⟨N, hN, f, h1, hm, hp⟩ := ESextic.main A hA
  refine ⟨N, hN, f, fun n hn => ?_⟩
  change _ = ((ESextic.Eb a).LFunction n : ℂ)
  rw [← hL]
  have hM := ESexticRat.L_mult (ESextic.Eb (A : ℚ))
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hP hk => exact fun _ => hp p hP k hk
  | zero => exact fun h => absurd h (by norm_num)
  | one => intro _; rw [h1, hM.1, Int.cast_one]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hm a b hab, hM.2 hab, iha (by omega), ihb (by omega), Int.cast_mul]

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Modularity of the curves y^2 = x^3 + B with Hecke relations at all primes

Reuses our own proof of WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1 (theta series over the Eisenstein
integers, Poisson summation, cubic reciprocity by Gauss sums, sextic symbol, point counts); namespaces renamed.
The mathematics is classical (Hecke, Deuring). Added here: the primes of the period of the sextic symbol divide `6 B`,
the level has exactly the primes of `6 B`, and the Hecke relations at all primes are read off from the shells.
The model is `y² = x³ + B` itself and the theta series is supported on elements prime to `6 B`, so the
coefficients at powers of the primes of the level vanish.

* `EisThetaN`: a theta series `∑ φ(z) z q^(N z)` with `φ` periodic modulo `M` and `φ(p z) = φ(z)` for the
  primes `p = 1 mod 3` not dividing `M` is a cusp form of weight two on `Γ₀(3 M²)`.
* `EisModN`: the ring, primary elements, shells, reciprocity, the symbol, point counts, assembly.

## Reused material (Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0)

* The plan and many lemmas go back to our proof of the sibling step
  WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2 (curves `y² = x³ + A x`, Gaussian integers).
* The lemmas on primary elements and shells are adapted from the namespace `TunnellGaussian` of the merged proof
  proofs/CongruentNumber.Tunnell_even.R1.H1.lean; the point count follows `TunnellCoates.card_points` there.
-/

namespace EisThetaN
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

end EisThetaN
namespace EisThetaN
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

end EisThetaN
namespace EisThetaN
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

end EisThetaN
namespace EisThetaN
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

end EisThetaN
namespace EisThetaN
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

end EisThetaN
namespace EisThetaN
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

end EisThetaN
namespace EisModN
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

end EisModN
namespace EisModN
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
  map_one' := by rw [one_pow, lift_one _ (EisThetaN.three_ne h3)]
  map_mul' x y := by rw [mul_pow, lift_mul _ (EisThetaN.three_ne h3) (hl_pow h3 x) (hl_pow h3 y)]
  map_nonunit' x hx := by
    have : x = 0 := by simpa using hx
    show lift _ _ = 0
    rw [this, zero_pow (three_k h3).2.ne', lift_zero _ (EisThetaN.three_ne h3)]

variable (h3 : p % 3 = 1) (ρ : ZMod p) (h : ρ ^ 2 + ρ + 1 = 0)

lemma chi_uo (x : ZMod p) : Uo (chi h3 ρ h x) := lift_uo _ _

lemma r_chi (x : ZMod p) : rr ρ h (chi h3 ρ h x) = x ^ ((p - 1) / 3) := r_lift _ (hl_pow h3 x)

lemma chi_eq {x : ZMod p} {u : Eis} (hu : Uo u) (hr : rr ρ h u = x ^ ((p - 1) / 3)) :
    chi h3 ρ h x = u := lift_eq _ (EisThetaN.three_ne h3) hu hr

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

lemma toC_rel : (-1 / 2 + EisThetaN.r3 / 2 * Complex.I) ^ 2 + (-1 / 2 + EisThetaN.r3 / 2 * Complex.I) + 1 = 0 := by
  linear_combination (Complex.I ^ 2 / 4) * EisThetaN.r3_sq + (3 / 4 : ℂ) * Complex.I_sq

/-- The complex embedding. -/
noncomputable abbrev toC : Eis →+* ℂ := homOf (-1 / 2 + EisThetaN.r3 / 2 * Complex.I) toC_rel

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

end EisModN
namespace EisModN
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
  ∃ m : ℕ, 0 < m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q = 3 ∨ (q : ℤ) ∣ A) ∧ ∃ η : Eis → Eis,
    PM η ∧
    (∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w) ∧
    (∀ k : ℤ, k % 3 = 1 → IsCoprime k A → η (k : Eis) = 1) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → ∀ z, Primary z → (q : ℤ) ∣ z.norm → η z = 0) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ h3 : p % 3 = 1, ¬ (p : ℤ) ∣ A → ∀ ρ : ZMod p, ∀ h : ρ ^ 2 + ρ + 1 = 0,
      η (pj h3 ρ h) = chi h3 ρ h (A : ZMod p))

lemma Good.mul {A B : ℤ} (hA : Good A) (hB : Good B) : Good (A * B) := by
  obtain ⟨m, hm, hmq, η, h1, h2, h3, h4, h5⟩ := hA
  obtain ⟨n, hn, hnq, θ, k1, k2, k3, k4, k5⟩ := hB
  refine ⟨m * n, Nat.mul_pos hm hn, fun q hq hd => (hq.dvd_mul.mp hd).elim
    (fun h => (hmq q hq h).imp id (fun h => h.mul_right _)) (fun h => (hnq q hq h).imp id (fun h => h.mul_left _)), fun z => η z * θ z, ?_, ?_, ?_, ?_, ?_⟩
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
  refine ⟨A.natAbs, Int.natAbs_pos.mpr hA0, fun q _ hd => Or.inr (Int.natCast_dvd.mpr hd), η, fun v w _ _ => h1 v w, fun z w _ _ hd => h2 z w ?_,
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
  refine ⟨9, by norm_num, fun q hq hd => Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
    (hq.dvd_of_dvd_pow (n := 2) (by norm_num; exact hd))), fun z => ((omu ^ (z.im / 3) : Eisˣ) : Eis), ?_, ?_, ?_, ?_, ?_⟩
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

end EisModN
namespace EisModN
open scoped QuadraticAlgebra

/- ### The sextic symbol -/

/-- The coefficient function of the curve `y² = x³ + B`, with bad primes the divisors of `D` (and 3). -/
def Sx (B D : ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q = 3 ∨ (q : ℤ) ∣ D) ∧ ∃ η : Eis → Eis,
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
  obtain ⟨m, hm, hmq, θ, k1, k2, k3, k4, k5⟩ := good (4 * B) (mul_ne_zero (by norm_num) hB)
  let η : Eis → Eis := fun z => θ z * ((if z.norm.natAbs % 2 = 1 then jacobiSym B z.norm.natAbs else 0 : ℤ) : Eis)
  refine ⟨m * (4 * B.natAbs), Nat.mul_pos hm (Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hB)), ?_, η, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq hd
    have hqi := Nat.prime_iff_prime_int.mp hq
    have h4 : (q : ℤ) ∣ 4 * B → (q : ℤ) ∣ 2 * B := fun h => by
      rcases hqi.dvd_mul.mp h with h | h
      · exact (hqi.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)).mul_right _
      · exact h.mul_left _
    rcases hq.dvd_mul.mp hd with h | h
    · exact (hmq q hq h).imp id h4
    · refine Or.inr (h4 ?_)
      rw [← Int.dvd_natAbs, Int.natAbs_mul]
      exact_mod_cast h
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
  have h30 := EisThetaN.three_ne (p := p) h3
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

end EisModN
namespace EisModN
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
    ph M η (EisThetaN.red M z) = if Primary ⟨z.1, z.2⟩ then toC (η ⟨z.1, z.2⟩) else 0 := by
  have hd := rep_dvd M z
  have e := primary_congr ((show (3 : Eis) ∣ M from by exact_mod_cast Nat.cast_dvd_cast (α := Eis) h3).trans hd)
  unfold ph EisThetaN.red
  simp only
  by_cases hz : Primary ⟨z.1, z.2⟩
  · rw [if_pos hz, if_pos (e.mpr hz), hper _ _ (e.mpr hz) hz ((Nat.cast_dvd_cast hm).trans hd)]
  · rw [if_neg hz, if_neg (fun h => hz (e.mp h))]

lemma primary_int {k : ℤ} (hk : k % 3 = 1) : Primary (k : Eis) := by
  rw [primary_iff]; simp; omega

lemma ph_inv {M : ℕ} [NeZero M] {m : ℕ} (hm : m ∣ M) (h3 : 3 ∣ M) {D : ℤ} (hD : D ∣ M) {η : Eis → Eis}
    (hpm : PM η) (hper : ∀ z w, Primary z → Primary w → (m : Eis) ∣ z - w → η z = η w)
    (hint : ∀ k : ℤ, k % 3 = 1 → IsCoprime k D → η (k : Eis) = 1) : EisThetaN.Inv (ph M η) := by
  intro p _ hp3 hcop t
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective t.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective t.2
  have ht : t = EisThetaN.red M (x, y) := Prod.ext hx.symm hy.symm
  have hpt : ((p : ZMod M) * t.1, (p : ZMod M) * t.2) = EisThetaN.red M ((p : ℤ) * x, (p : ℤ) * y) := by
    rw [← hx, ← hy]; simp [EisThetaN.red]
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
    EisThetaN.co (ph M η) n = toC (mass (fun z => η z * z) n) := by
  classical
  let eq : Eis ≃ ℤ × ℤ := ⟨fun z => (z.re, z.im), fun z => ⟨z.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [EisThetaN.co, ← eq.tsum_eq, tsum_eq_sum (s := shell n)]
  · rw [mass, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    have hn' : z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) := by
      rw [← norm_sq, ← hn, natAbs_norm]
    show (if z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) then ph M η (EisThetaN.red M (z.re, z.im)) * EisThetaN.w (z.re, z.im) else 0) = _
    rw [if_pos hn', ph_red hm h3 hper, if_pos hP, map_mul]
    rfl
  · intro z hz
    show (if z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) then ph M η (EisThetaN.red M (z.re, z.im)) * EisThetaN.w (z.re, z.im) else 0) = _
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

/-- Modularity of `y² = x³ + B` with all Hecke relations. -/
theorem main (B : ℤ) (hB : B ≠ 0) :
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, 0, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0 ∧
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
          (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p r : ℕ, p.Prime → ¬ p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
          (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1)) -
            p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ r)) ∧
        (∀ p r : ℕ, p.Prime → p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 2)) =
          (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (r + 1))) ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → (UpperHalfPlane.qExpansion 1 f).coeff p =
          (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ) := by
  have hD : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
  obtain ⟨m, hm, hmq, η, hpm, hper, hint, hzero, hval⟩ := sx_general B hB
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = 2 * B := ⟨_, rfl⟩
  rw [← hDdef] at hD hmq hint hzero hval
  let M : ℕ := 3 * m * D.natAbs
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm.ne') (Int.natAbs_ne_zero.mpr hD)
  have : NeZero M := ⟨hM0⟩
  have hmM : m ∣ M := ⟨3 * D.natAbs, by simp only [M]; ring⟩
  have h3M : 3 ∣ M := ⟨m * D.natAbs, by simp only [M]; ring⟩
  have hDn : D.natAbs ∣ M := ⟨3 * m, by simp only [M]; ring⟩
  have hDM : D ∣ (M : ℤ) := (Int.dvd_natAbs.mpr dvd_rfl).trans (by exact_mod_cast hDn)
  have hbadN : ∀ P : ℕ, P.Prime → P ∣ 3 * M ^ 2 → P = 3 ∨ (P : ℤ) ∣ D := by
    intro P hP h
    have e3 : P ∣ 3 → P = 3 := fun h => (Nat.prime_dvd_prime_iff_eq hP Nat.prime_three).mp h
    rcases hP.dvd_mul.mp h with h | h
    · exact Or.inl (e3 h)
    rcases hP.dvd_mul.mp (hP.dvd_of_dvd_pow h) with h | h
    · rcases hP.dvd_mul.mp h with h | h
      · exact Or.inl (e3 h)
      · exact hmq P hP h
    · exact Or.inr (Int.natCast_dvd.mpr h)
  have hgoodN : ∀ P : ℕ, ¬ P ∣ 3 * M ^ 2 → P ≠ 3 ∧ ¬ (P : ℤ) ∣ D := by
    intro P h
    refine ⟨?_, fun hd => h ?_⟩
    · rintro rfl; exact h (dvd_mul_right _ _)
    · exact ((Int.natCast_dvd.mp hd).trans hDn).trans ((dvd_pow_self M two_ne_zero).mul_left 3)
  obtain ⟨f, hf⟩ := EisThetaN.cusp_form (ph M η) (ph_inv hmM h3M hDM hpm hper hint)
  let g : Eis → Eis := fun z => η z * z
  have hg : PM g := fun v w hv hw => by
    simp only [g]; rw [hpm v w hv hw]; ring
  have hco : ∀ n, (UpperHalfPlane.qExpansion 1 f).coeff n = toC (mass g n) := fun n => by
    rw [hf, co_mass hmM h3M hper]
  have hη1 : η 1 = 1 := by
    have := hint 1 (by norm_num) isCoprime_one_left
    simpa using this
  have hg1 : mass g 1 = 1 := mass_one (by simp [g, hη1])
  have hg0 : mass g 0 = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hzP, hzn⟩ := mem_shell.mp hz
    have := primary_norm hzP
    exfalso; omega
  -- bad primes
  have hbad : ∀ P : ℕ, P.Prime → P ∣ 3 * M ^ 2 → ∀ k, 1 ≤ k → mass g (P ^ k) = 0 := by
    intro P hP hPN k hk
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hzP, hzn⟩ := mem_shell.mp hz
    have hnorm : (P : ℤ) ∣ z.norm := by
      rw [← Int.dvd_natAbs, hzn]
      exact_mod_cast dvd_pow_self P (by omega)
    rcases hbadN P hP hPN with h3 | hPD
    · exfalso
      have := primary_norm hzP
      rw [h3] at hnorm
      push_cast at hnorm
      omega
    · simp only [g]
      rw [hzero P hP hPD z hzP hnorm, zero_mul]
  -- good primes
  have hgood : ∀ P : ℕ, P.Prime → ¬ P ∣ 3 * M ^ 2 →
      (∀ k, mass g (P ^ (k + 2)) = mass g P * mass g (P ^ (k + 1)) - (P : Eis) * mass g (P ^ k)) ∧
      mass g P = (((P : ℤ) + 1 - Nat.card (Eb (B : ZMod P)).toAffine.Point : ℤ) : Eis) := by
    intro P hP hPN
    have hPf : Fact P.Prime := ⟨hP⟩
    have hPi : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
    obtain ⟨hP3, hPD⟩ := hgoodN P hPN
    have hP2 : P ≠ 2 := by
      rintro rfl
      exact hPD (hDdef ▸ dvd_mul_right _ _)
    have hB0 : (B : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => hPD (hDdef ▸ h.mul_left _)
    have hmod : P % 3 = 1 ∨ P % 3 = 2 := by
      have h : ¬ 3 ∣ P := fun h => hP3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp h).symm
      omega
    have hcop : IsCoprime (P : ℤ) D := (Prime.coprime_iff_not_dvd hPi).mpr hPD
    rcases hmod with h3 | h3
    · obtain ⟨ρ, hρ⟩ := EisThetaN.exists_rho (p := P) h3
      have hs := pj_mem h3 ρ hρ
      have hne := distinct_star_of_prime hP (mem_shell.mp hs).2
      have e1 := hval P hPf h3 hPD ρ hρ
      have e2 := hval P hPf h3 hPD (ρ ^ 2) (conj_h ρ hρ)
      rw [← star_pj h3 ρ hρ, chi_conj h3 ρ hρ] at e2
      have h4 : (4 : ZMod P) ≠ 0 := by
        rw [show (4 : ZMod P) = 2 * 2 by norm_num]
        exact mul_ne_zero (two_ne' hP2) (two_ne' hP2)
      have hga : g (pj h3 ρ hρ) + g (star (pj h3 ρ hρ)) =
          (((P : ℤ) + 1 - Nat.card (Eb (B : ZMod P)).toAffine.Point : ℤ) : Eis) := by
        rw [trace1 h3 ρ hρ hB0]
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
      have hP1 : mass g P = g (pj h3 ρ hρ) + g (star (pj h3 ρ hρ)) := by
        rw [mass, shell_split_prime hP hs, Finset.sum_pair hne]
      refine ⟨fun k => ?_, by rw [hP1, hga]⟩
      rw [split_recurrence hg hP hs hne k, hP1, hgb]
    · have e3 : η (-(P : Eis)) = 1 := by
        have := hint (-(P : ℤ)) (by omega) hcop.neg_left
        push_cast at this
        exact this
      have hP1 : mass g P = 0 := by rw [mass, inert_shell hP h3, Finset.sum_empty]
      refine ⟨fun k => ?_, by rw [hP1, trace2 hP2 h3 hB0, Int.cast_zero]⟩
      rw [inert_recurrence hg hP h3 k, hP1]
      simp only [g]
      rw [e3]; ring
  refine ⟨Eb B, ⟨1, by rw [one_smul]; rfl⟩, 3 * M ^ 2,
    Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hM0)), f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hco, hg0, map_zero]
  · rw [hco, hg1, map_one]
  · intro a b hab
    rw [hco, hco, hco, mass_mul hg hab, map_mul]
  · intro p r hp hpN
    rw [hco, hco, hco, hco, (hgood p hp hpN).1 r, map_sub, map_mul, map_mul, map_natCast]
  · intro p r hp hpN
    rw [hco, hco, hco, hbad p hp hpN _ (by omega), hbad p hp hpN _ (by omega), map_zero, mul_zero]
  · intro p hp hpN
    have hW : (Eb B).map (Int.castRingHom (ZMod p)) = Eb (B : ZMod p) := by
      ext <;> simp [Eb]
    rw [hco, (hgood p hp hpN).2, map_intCast, hW, Nat.card_zmod]

end Final

end EisModN

namespace HeckeProd

/- ### The Hecke product formula from multiplicativity and the prime power recurrences -/

lemma two_index {u : ℕ → ℂ} {c : ℂ} (h1 : ∀ r, u (r + 2) = u 1 * u (r + 1) - c * u r) (h0 : u 0 = 1) (a : ℕ) :
    ∀ b, u (a + 1) * u (b + 1) = c * (u a * u b) + u (a + b + 2) := by
  induction a with
  | zero =>
    intro b
    rw [zero_add, zero_add, h1 b, h0]; ring
  | succ a ih =>
    intro b
    have e := ih (b + 1)
    rw [show a + (b + 1) + 2 = a + 1 + b + 2 by ring, show b + 1 + 1 = b + 2 by ring, h1 b] at e
    rw [show a + 1 + 1 = a + 2 by ring, h1 a]
    linear_combination e

lemma sum_index {u : ℕ → ℂ} {c : ℂ} (h1 : ∀ r, u (r + 2) = u 1 * u (r + 1) - c * u r) (h0 : u 0 = 1) (j k : ℕ) :
    u k * u (k + j) = ∑ i ∈ Finset.range (k + 1), c ^ i * u (2 * (k - i) + j) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ', show k + 1 + j = k + j + 1 by ring, two_index h1 h0, ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]; ring
    · rw [pow_zero, one_mul, Nat.sub_zero]
      congr 1; ring

/-- The right side of the product formula. -/
noncomputable def F (a : ℕ → ℂ) (N m n : ℕ) : ℂ :=
  ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0

lemma F_comm (a : ℕ → ℂ) (N m n : ℕ) : F a N m n = F a N n m := by
  unfold F
  rw [Nat.gcd_comm, Nat.mul_comm]

variable {a : ℕ → ℂ} {N : ℕ}

lemma prime_le (h1 : a 1 = 1)
    (hg : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r))
    (hb : ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))
    {p : ℕ} (hp : p.Prime) (k j : ℕ) : a (p ^ k) * a (p ^ (k + j)) = F a N (p ^ k) (p ^ (k + j)) := by
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℂ, (∀ r, a (p ^ (r + 2)) = a (p ^ 1) * a (p ^ (r + 1)) - c * a (p ^ r)) ∧
      ∀ i : ℕ, c ^ i = if (p ^ i).Coprime N then ((p ^ i : ℕ) : ℂ) else 0 := by
    by_cases hpN : p ∣ N
    · refine ⟨0, fun r => by rw [hb p r hp hpN, pow_one]; ring, fun i => ?_⟩
      cases i with
      | zero => simp
      | succ i =>
        rw [if_neg, zero_pow (Nat.succ_ne_zero i)]
        intro h
        exact (hp.coprime_iff_not_dvd.mp (h.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)))) hpN
    · refine ⟨p, fun r => by rw [hg p r hp hpN, pow_one], fun i => ?_⟩
      rw [if_pos ((hp.coprime_iff_not_dvd.mpr hpN).pow_left i)]
      push_cast; rfl
  rw [sum_index (u := fun i => a (p ^ i)) hc (by simpa using h1) j k, F,
    Nat.gcd_eq_left (pow_dvd_pow p (Nat.le_add_right k j)), Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : p ^ k * p ^ (k + j) / (p ^ i) ^ 2 = p ^ (2 * (k - i) + j) := by
    rw [← pow_add, ← pow_mul, Nat.pow_div (by omega) hp.pos]
    congr 1; omega
  rw [hcz i, e, ite_mul, zero_mul]

lemma prime_pair (h1 : a 1 = 1)
    (hg : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r))
    (hb : ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))
    {p : ℕ} (hp : p.Prime) (k l : ℕ) : a (p ^ k) * a (p ^ l) = F a N (p ^ k) (p ^ l) := by
  rcases le_total k l with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact prime_le h1 hg hb hp k j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mul_comm, F_comm]
    exact prime_le h1 hg hb hp l j

lemma sum_divisors_coprime {G H : ℕ} (h : G.Coprime H) (f : ℕ → ℂ) :
    ∑ d ∈ (G * H).divisors, f d = ∑ x ∈ G.divisors, ∑ y ∈ H.divisors, f (x * y) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun xy _ => xy.1 * xy.2)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero hxy.1.2 hxy.2.2⟩
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' he
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy hxy' he
    have c1 : x.Coprime y' := Nat.Coprime.of_dvd hxy.1.1 hxy'.2.1 h
    have c2 : x'.Coprime y := Nat.Coprime.of_dvd hxy'.1.1 hxy.2.1 h
    have e : x = x' := Nat.dvd_antisymm (c1.dvd_of_dvd_mul_right (he ▸ dvd_mul_right x y))
      (c2.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right x' y'))
    subst e
    have hx0 : 0 < x := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hxy.1.2 hxy.1.1)
    rw [Nat.eq_of_mul_eq_mul_left hx0 he]
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd.1
    exact ⟨(x, y), by
      simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨hx, left_ne_zero_of_mul hd.2⟩, ⟨hy, right_ne_zero_of_mul hd.2⟩⟩, rfl⟩
  · intro _ _; rfl

lemma F_mul (hm : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) {P Q m n : ℕ}
    (h1 : P.Coprime m) (h2 : P.Coprime n) (h3 : Q.Coprime m) (h4 : Q.Coprime n) :
    F a N (P * m) (Q * n) = F a N P Q * F a N m n := by
  have hgcd : (P * m).gcd (Q * n) = P.gcd Q * m.gcd n := by
    rw [Nat.Coprime.gcd_mul _ h4, Nat.Coprime.gcd_mul_right_cancel P h3.symm, Nat.Coprime.gcd_mul_left_cancel m h2]
  have hcg : (P.gcd Q).Coprime (m.gcd n) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) h1
  unfold F
  rw [hgcd, sum_divisors_coprime hcg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx' := (Nat.dvd_of_mem_divisors hx)
  have hy' := (Nat.dvd_of_mem_divisors hy)
  have dx : x ^ 2 ∣ P * Q := by
    rw [sq]; exact mul_dvd_mul (hx'.trans (Nat.gcd_dvd_left _ _)) (hx'.trans (Nat.gcd_dvd_right _ _))
  have dy : y ^ 2 ∣ m * n := by
    rw [sq]; exact mul_dvd_mul (hy'.trans (Nat.gcd_dvd_left _ _)) (hy'.trans (Nat.gcd_dvd_right _ _))
  have hc : (P * Q).Coprime (m * n) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right h1 h2) (Nat.Coprime.mul_right h3 h4)
  have e : P * m * (Q * n) / (x * y) ^ 2 = (P * Q / x ^ 2) * (m * n / y ^ 2) := by
    rw [mul_pow, Nat.div_mul_div_comm dx dy]
    congr 1; ring
  have e2 : a ((P * Q / x ^ 2) * (m * n / y ^ 2)) = a (P * Q / x ^ 2) * a (m * n / y ^ 2) :=
    hm _ _ (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd dx) (Nat.div_dvd_of_dvd dy) hc)
  rw [e, e2]
  by_cases hxN : x.Coprime N
  · by_cases hyN : y.Coprime N
    · rw [if_pos hxN, if_pos hyN, if_pos (Nat.Coprime.mul_left hxN hyN)]
      push_cast; ring
    · rw [if_neg hyN, if_neg (fun h => hyN (h.coprime_dvd_left (dvd_mul_left _ _))), mul_zero]
  · rw [if_neg hxN, if_neg (fun h => hxN (h.coprime_dvd_left (dvd_mul_right _ _))), zero_mul]

theorem product (h0 : a 0 = 0) (h1 : a 1 = 1) (hm : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hg : ∀ p r : ℕ, p.Prime → ¬ p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r))
    (hb : ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))) (m : ℕ) :
    ∀ n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [h0]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [h0, mul_zero]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [h0]
    by_cases hm1 : m = 1
    · subst hm1
      simp [h1]
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨k, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hp.ne_one
      obtain ⟨l, n', hpn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
      have c1 : p.Coprime m' := hp.coprime_iff_not_dvd.mpr hpm'
      have c2 : p.Coprime n' := hp.coprime_iff_not_dvd.mpr hpn'
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hpm
        exact hpm' hpm
      have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; exact hpm' (dvd_zero _))
      have hlt : m' < p ^ k * m' := by
        have := Nat.one_lt_pow hk hp.one_lt
        nlinarith
      have e := ih m' hlt n'
      have e2 := prime_pair h1 hg hb hp k l
      have e3 := F_mul (N := N) hm (c1.pow_left k) (c2.pow_left k) (c1.pow_left l) (c2.pow_left l)
      show _ = F a N _ _
      rw [e3, ← e2, hm _ _ (c1.pow_left k), hm _ _ (c2.pow_left l)]
      change a m' * a n' = F a N m' n' at e
      rw [← e]; ring

end HeckeProd

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro B hB
  obtain ⟨W', hW, N, hN, f, h0, h1, h2, h3, h4, h5⟩ := EisModN.main B hB
  exact ⟨W', hW, N, hN, f, ⟨h1, HeckeProd.product h0 h1 h2 h3 h4⟩, fun p hp _ hpN => h5 p hp hpN⟩

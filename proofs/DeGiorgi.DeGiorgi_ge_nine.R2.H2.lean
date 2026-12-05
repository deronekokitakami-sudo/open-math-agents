import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R2
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Interior compactness for bounded Allen-Cahn profiles

Only a maximum principle is used: no kernels, no mollifiers.
1. Doubling variables with a localised quadratic penalty gives the linear interior estimate
   `‖Du(x0)‖ ≤ 2 (A + 30 M)` if `|u| ≤ M` and `|Δu| ≤ A` on the unit ball about `x0`.
2. Hence if `f_n` and `Δ f_n` converge locally uniformly, so do the gradients (apply 1 to differences).
3. A subsequence converges locally uniformly (equi-Lipschitz, dense sequence), so the gradients
   converge too; applied to difference quotients of the sequence this gives a `C²` limit.
4. The Laplacian of the limit is identified by the maximum principle.

Credit: the one-dimensional second derivative test, the line derivatives and the doubling of
variables are adapted from the merged proofs DeGiorgi.DeGiorgi_two.R1.H1 and
DeGiorgi.DeGiorgi_three.R1.H1.
-/

namespace OMA.DG9H2

open EuclideanGeometry InnerProductSpace Metric Filter Set
open scoped Laplacian Topology

abbrev E := ℝ^9

noncomputable def second (u : E → ℝ) (x d : E) : ℝ := (fderiv ℝ (fderiv ℝ u) x d) d

lemma line_deriv {u : E → ℝ} (hu : Differentiable ℝ u) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

lemma line_second {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x d : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (second u x d) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa [second] using he

lemma sum_second (u : E → ℝ) (b : OrthonormalBasis (Fin 9) ℝ E) (x : E) :
    (Δ u) x = ∑ i, second u x (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply, second]

lemma quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

lemma affine_deriv (a b t : ℝ) : HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

lemma local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  have hfg : deriv f = g := funext fun t => (hf t).deriv
  have hmin : IsLocalMin f 0 := by
    apply isLocalMin_of_deriv_deriv_pos _ hm.deriv_eq_zero (hf 0).continuousAt
    rw [hfg, hg.deriv]; exact hs
  have eq : f =ᶠ[𝓝 0] fun _ => f 0 := (hm.and hmin).mono fun t ht => le_antisymm ht.1 ht.2
  have hz : deriv (deriv f) 0 = 0 := by simpa using eq.deriv.deriv_eq
  rw [hfg, hg.deriv] at hz
  linarith

lemma basis_first (d : E) (hd : ‖d‖ = 1) : ∃ b : OrthonormalBasis (Fin 9) ℝ E, b 0 = d := by
  let v : Fin 9 → E := fun _ => d
  let s : Set (Fin 9) := {0}
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    let : Subsingleton s := ⟨fun i j => Subtype.ext
      (Set.subsingleton_singleton (a := (0 : Fin 9)) i.property j.property)⟩
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hd
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  exact ⟨b, hb 0 (by simp [s])⟩

noncomputable def Phi (u : E → ℝ) (L K : ℝ) (x0 x y : E) : ℝ :=
  u x - u y - L * (2 * ‖x - y‖ - ‖x - y‖ ^ 2) - K * ‖x - x0‖ ^ 2

lemma dir {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x y x0 a b d : E} {r c L K : ℝ}
    (hd : ‖d‖ = 1) (ha : ‖a‖ = 1) (hr : 0 < r) (hxy : x - y = r • d) (hab : a - b = c • d)
    (hmax : IsLocalMax (fun t : ℝ => Phi u L K x0 (x + t • a) (y + t • b)) 0) :
    second u x a - second u y b + 2 * L * c ^ 2 - 2 * K ≤ 0 := by
  have hdu := hu.differentiable (by norm_num)
  let A := L * (2 * r - r ^ 2) + K * ‖x - x0‖ ^ 2
  let B := L * (2 * c - 2 * r * c) + 2 * K * inner ℝ (x - x0) a
  let D := -L * c ^ 2 + K
  let p := fun t : ℝ => u (x + t • a) - u (y + t • b) - (A + B * t + D * t ^ 2)
  have heq : (fun t : ℝ => Phi u L K x0 (x + t • a) (y + t • b)) =ᶠ[𝓝 0] p := by
    have hc : ContinuousAt (fun t : ℝ => r + t * c) 0 := by fun_prop
    have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
      hc.eventually (lt_mem_nhds (by simpa using hr))
    filter_upwards [hp] with t ht
    have h1 : ‖x + t • a - (y + t • b)‖ = r + t * c := by
      have : x + t • a - (y + t • b) = (r + t * c) • d := by
        rw [add_smul, mul_smul, ← hab, ← hxy, smul_sub]; abel
      rw [this, norm_smul, hd, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have h2 : ‖x + t • a - x0‖ ^ 2 = ‖x - x0‖ ^ 2 + 2 * (t * inner ℝ (x - x0) a) + t ^ 2 := by
      rw [show x + t • a - x0 = (x - x0) + t • a by abel, norm_add_sq_real, norm_smul, ha,
        real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [Phi, p, A, B, D, h1, h2]
    ring
  have hm := heq.isLocalMax_iff.mp hmax
  have h := local_max_second_nonpos
    (fun t => ((line_deriv hdu x a t).sub (line_deriv hdu y b t)).sub (quadratic_deriv A B D t))
    (((line_second hu x a).sub (line_second hu y b)).sub (affine_deriv B (2 * D) 0)) hm
  simp only [D] at h
  linarith

def dom (x0 : E) : Set (E × E) := {p | ‖p.1 - x0‖ ≤ 1 / 2 ∧ ‖p.1 - p.2‖ ≤ 1 / 2}

lemma dom_snd {x0 x y : E} (h1 : ‖x - x0‖ ≤ 1 / 2) (h2 : ‖x - y‖ ≤ 1 / 2) : ‖y - x0‖ ≤ 1 := by
  have := norm_sub_le (x - x0) (x - y)
  rw [show x - x0 - (x - y) = y - x0 by abel] at this
  linarith

lemma dom_compact (x0 : E) : IsCompact (dom x0) := by
  have c1 : IsClosed {p : E × E | ‖p.1 - x0‖ ≤ 1 / 2} :=
    isClosed_le (by fun_prop) continuous_const
  have c2 : IsClosed {p : E × E | ‖p.1 - p.2‖ ≤ 1 / 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine ((isCompact_closedBall x0 1).prod (isCompact_closedBall x0 1)).of_isClosed_subset
    (c1.inter c2) ?_
  rintro ⟨z, w⟩ ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have : ‖z - x0‖ ≤ 1 / 2 := h1
    show ‖z - x0‖ ≤ 1
    linarith
  · rw [mem_closedBall, dist_eq_norm]; exact dom_snd h1 h2

lemma dom_max {u : E → ℝ} (hu : Continuous u) (x0 : E) (L K : ℝ) : ∃ z w : E,
    ‖z - x0‖ ≤ 1 / 2 ∧ ‖z - w‖ ≤ 1 / 2 ∧ ∀ z' w' : E, ‖z' - x0‖ ≤ 1 / 2 → ‖z' - w'‖ ≤ 1 / 2 →
        Phi u L K x0 z' w' ≤ Phi u L K x0 z w := by
  have hcont : Continuous (fun p : E × E => Phi u L K x0 p.1 p.2) := by
    unfold Phi; fun_prop
  have hne : (dom x0).Nonempty := ⟨(x0, x0), by simp [dom]⟩
  obtain ⟨⟨z, w⟩, hzw, hmax⟩ := (dom_compact x0).exists_isMaxOn hne hcont.continuousOn
  exact ⟨z, w, hzw.1, hzw.2, fun z' w' a b => isMaxOn_iff.mp hmax (z', w') ⟨a, b⟩⟩

lemma Phi_max {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) 
    {x y : E} (hx : ‖x - x0‖ ≤ 1 / 2) (hy : ‖x - y‖ ≤ 1 / 2)
    (hpos : 0 < Phi u (A + 30 * M) (8 * M) x0 x y) : ∃ z w : E, ‖z - x0‖ < 1 / 2 ∧ ‖z - w‖ < 1 / 2 ∧
      z ≠ w ∧ ‖w - x0‖ ≤ 1 ∧ ∀ z' w' : E, ‖z' - x0‖ ≤ 1 / 2 → ‖z' - w'‖ ≤ 1 / 2 →
        Phi u (A + 30 * M) (8 * M) x0 z' w' ≤ Phi u (A + 30 * M) (8 * M) x0 z w := by
  set L := A + 30 * M with hL
  obtain ⟨z, w, hz1, hz2, hmax⟩ := dom_max hu.continuous x0 L (8 * M)
  have hp : 0 < Phi u L (8 * M) x0 z w := hpos.trans_le (hmax x y hx hy)
  have hw : ‖w - x0‖ ≤ 1 := dom_snd hz1 hz2
  have uz := abs_le.mp (h1 z (by linarith))
  have uw := abs_le.mp (h1 w hw)
  have hLpos : 0 < L := by rw [hL]; linarith
  have n1 := norm_nonneg (z - w)
  have n2 := norm_nonneg (z - x0)
  have hmod : 0 ≤ L * (2 * ‖z - w‖ - ‖z - w‖ ^ 2) := mul_nonneg hLpos.le (by nlinarith)
  have hpen : 0 ≤ 8 * M * ‖z - x0‖ ^ 2 := by positivity
  have hz1' : ‖z - x0‖ < 1 / 2 := by
    refine lt_of_le_of_ne hz1 fun he => ?_
    rw [Phi, he] at hp
    linarith
  have hz2' : ‖z - w‖ < 1 / 2 := by
    refine lt_of_le_of_ne hz2 fun he => ?_
    rw [Phi, he] at hp
    linarith
  have hne : z ≠ w := by
    rintro rfl
    simp only [Phi, sub_self, norm_zero] at hp
    linarith
  exact ⟨z, w, hz1', hz2', hne, hw, hmax⟩

lemma Phi_nonpos {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) (h2 : ∀ y, ‖y - x0‖ ≤ 1 → |(Δ u) y| ≤ A)
    {x y : E} (hx : ‖x - x0‖ ≤ 1 / 2) (hy : ‖x - y‖ ≤ 1 / 2) :
    Phi u (A + 30 * M) (8 * M) x0 x y ≤ 0 := by
  by_contra! hpos
  obtain ⟨z, w, hz1', hz2', hne, hw, hmax⟩ := Phi_max hu hM hA h1 hx hy hpos
  set L := A + 30 * M with hL
  set r := ‖z - w‖ with hrdef
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let d : E := r⁻¹ • (z - w)
  have hd : ‖d‖ = 1 := by
    simp only [d, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← hrdef]
    exact inv_mul_cancel₀ hr.ne'
  have hzwd : z - w = r • d := by simp [d, smul_smul, hr.ne']
  have locmax (a b : E) :
      IsLocalMax (fun t : ℝ => Phi u L (8 * M) x0 (z + t • a) (w + t • b)) 0 := by
    have e1 : ∀ᶠ t : ℝ in 𝓝 0, ‖z + t • a - x0‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖z + t • a - x0‖) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hz1'))
    have e2 : ∀ᶠ t : ℝ in 𝓝 0, ‖z + t • a - (w + t • b)‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖z + t • a - (w + t • b)‖) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hz2'))
    filter_upwards [e1, e2] with t t1 t2
    have := hmax (z + t • a) (w + t • b) t1.le t2.le
    simpa only [zero_smul, add_zero] using this
  obtain ⟨b, hb⟩ := basis_first d hd
  have terms (i : Fin 9) : second u z (b i) - second u w (b i)
      + (if i = 0 then 8 * L else 0) - 16 * M ≤ 0 := by
    by_cases hi : i = 0
    · subst hi
      have h := dir hu (a := d) (b := -d) (c := 2) hd hd hr hzwd (by rw [two_smul]; abel)
        (locmax _ _)
      have hneg : second u w (-d) = second u w d := by simp [second]
      rw [hneg] at h
      simp only [hb, if_true]
      linarith
    · have h := dir hu (a := b i) (b := b i) (c := 0) hd (b.orthonormal.norm_eq_one i) hr hzwd
        (by simp) (locmax _ _)
      simp only [hi, if_false]
      linarith
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => terms i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_second u b,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have lz := abs_le.mp (h2 z (by linarith))
  have lw := abs_le.mp (h2 w hw)
  push_cast at hsum
  linarith

/-- Interior gradient estimate, linear in the data. -/
lemma grad_bound {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x0 : E} {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h1 : ∀ y, ‖y - x0‖ ≤ 1 → |u y| ≤ M) (h2 : ∀ y, ‖y - x0‖ ≤ 1 → |(Δ u) y| ≤ A) :
    ‖fderiv ℝ u x0‖ ≤ 2 * (A + 30 * M) := by
  have hL : 0 ≤ A + 30 * M := by linarith
  have low (e : E) : -(2 * (A + 30 * M) * ‖e‖) ≤ fderiv ℝ u x0 e := by
    have hlim := (line_deriv (hu.differentiable (by norm_num)) x0 e 0).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hlim
    refine ge_of_tendsto hlim ?_
    have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • e‖ < 1 / 2 := by
      have hc : ContinuousAt (fun t : ℝ => ‖t • e‖) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by simp)))
    filter_upwards [hc, self_mem_nhdsWithin] with t ht htp
    have htp : 0 < t := htp
    have h := Phi_nonpos hu hM hA h1 h2 (x := x0) (y := x0 + t • e) (by simp) (by simpa using ht.le)
    simp only [Phi, sub_self, norm_zero, sub_add_cancel_left, norm_neg] at h
    have hn : ‖t • e‖ = t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htp]
    rw [hn] at h
    have h3 : 0 ≤ (A + 30 * M) * (t * ‖e‖) ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ htp]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun e => ?_
  have a1 := low e
  have a2 := low (-e)
  rw [map_neg, norm_neg] at a2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Uniform convergence on every ball. -/
def LU (f : ℕ → E → ℝ) (F : E → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → |f n x - F x| ≤ ε

lemma LU.tendsto {f : ℕ → E → ℝ} {F : E → ℝ} (h : LU f F) (x : E) :
    Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h ‖x‖ (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  linarith [hN n hn x le_rfl]

lemma cau_lim {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (f : ℕ → E → V)
    (h : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → ‖f m x - f n x‖ ≤ ε) :
    ∃ F : E → V, ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖x‖ ≤ R → ‖f n x - F x‖ ≤ ε := by
  have hc (x : E) : CauchySeq (fun n => f n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ‖x‖ (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [hN m hm n hn x le_rfl]
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨F, fun R ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h R ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (hF x)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hN n hn m hm x hx

/-- Convergence of the functions and of the Laplacians forces convergence of the gradients. -/
lemma core {f : ℕ → E → ℝ} {F H : E → ℝ} (hf : ∀ n, ContDiff ℝ 2 (f n)) (h1 : LU f F)
    (h2 : LU (fun n => Δ (f n)) H) :
    ContDiff ℝ 1 F ∧ ∀ x, Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ F x)) := by
  have hdiff (n : ℕ) := (hf n).differentiable (by norm_num)
  obtain ⟨G, hG⟩ := cau_lim (fun n => fderiv ℝ (f n)) (by
    intro R ε hε
    obtain ⟨N1, hN1⟩ := h1 (R + 1) (ε / 124) (by linarith)
    obtain ⟨N2, hN2⟩ := h2 (R + 1) (ε / 124) (by linarith)
    refine ⟨max N1 N2, fun m hm n hn x hx => ?_⟩
    have hb (y : E) (hy : ‖y - x‖ ≤ 1) : ‖y‖ ≤ R + 1 := by
      have := norm_add_le (y - x) x
      rw [sub_add_cancel] at this
      linarith
    have hg := grad_bound ((hf m).sub (hf n)) (x0 := x) (M := ε / 62) (A := ε / 62)
      (by linarith) (by linarith)
      (by
        intro y hy
        have a1 := abs_le.mp (hN1 m (le_of_max_le_left hm) y (hb y hy))
        have a2 := abs_le.mp (hN1 n (le_of_max_le_left hn) y (hb y hy))
        change |f m y - f n y| ≤ _
        rw [abs_le]
        constructor <;> linarith)
      (by
        intro y hy
        have a1 := abs_le.mp (hN2 m (le_of_max_le_right hm) y (hb y hy))
        have a2 := abs_le.mp (hN2 n (le_of_max_le_right hn) y (hb y hy))
        rw [show (fun z => f m z - f n z) = f m - f n from rfl,
          (hf m).contDiffAt.laplacian_sub (hf n).contDiffAt, abs_le]
        constructor <;> linarith)
    rw [fderiv_fun_sub (hdiff m x) (hdiff n x)] at hg
    linarith)
  have hunif (R : ℝ) : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) G atTop (ball 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hG R (ε / 2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    rw [mem_ball_zero_iff] at hx
    rw [dist_comm, dist_eq_norm]
    linarith [hN n hn x hx.le]
  have hmem (x : E) : x ∈ ball (0 : E) (‖x‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  have hderiv (x : E) : HasFDerivAt F (G x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hunif (‖x‖ + 1))
      (fun n y _ => (hdiff n y).hasFDerivAt) (fun y _ => h1.tendsto y) (hmem x)
  have hfG : fderiv ℝ F = G := funext fun x => (hderiv x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hderiv x).differentiableAt, ?_⟩, fun x => ?_⟩
  · rw [hfG, continuous_iff_continuousAt]
    intro x
    refine ((hunif (‖x‖ + 1)).continuousOn (Frequently.of_forall fun n => ?_)).continuousAt
      (isOpen_ball.mem_nhds (hmem x))
    exact ((hf n).continuous_fderiv (by norm_num)).continuousOn
  · rw [hfG]
    exact (hunif (‖x‖ + 1)).tendsto_at (hmem x)

lemma dq_unif {F : E → ℝ} (hF : ContDiff ℝ 1 F) (e : E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ x, ‖x‖ ≤ R →
      |h⁻¹ * (F (x + h • e) - F x) - fderiv ℝ F x e| ≤ ε := by
  have hcont : Continuous (fun x => fderiv ℝ F x e) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hu := (isCompact_closedBall (0 : E) (R + ‖e‖)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hd⟩ := hu ε hε
  have he := norm_nonneg e
  refine ⟨min 1 (δ / (‖e‖ + 1)), lt_min one_pos (by positivity), fun h hh hhd x hx => ?_⟩
  have hh1 : h < 1 := hhd.trans_le (min_le_left _ _)
  have hh2 : h * (‖e‖ + 1) < δ := by
    have := hhd.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have hl := line_deriv (hF.differentiable one_ne_zero) x e
  obtain ⟨t, ht, hts⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (x + t • e))
    (fun t => fderiv ℝ F (x + t • e) e) hh
    (fun t _ => (hl t).continuousAt.continuousWithinAt) (fun t _ => hl t)
  have hn : ‖t • e‖ = t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  have hm1 : x + t • e ∈ closedBall (0 : E) (R + ‖e‖) := by
    rw [mem_closedBall_zero_iff]
    have := norm_add_le x (t • e)
    nlinarith [ht.2]
  have hm2 : x ∈ closedBall (0 : E) (R + ‖e‖) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hfin := hd _ hm1 _ hm2 (by
    rw [dist_eq_norm, add_sub_cancel_left, hn]
    nlinarith [ht.1, ht.2])
  rw [Real.dist_eq, hts] at hfin
  simp only [zero_smul, add_zero, sub_zero] at hfin
  rw [inv_mul_eq_div]
  exact hfin.le

noncomputable def st (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma st_pos (j : ℕ) : 0 < st j := by unfold st; positivity

lemma st_le (j : ℕ) : st j ≤ 1 := by
  unfold st
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma st_small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, st j < ε := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  exact eventually_atTop.mp h

noncomputable def dq (e : E) (j : ℕ) (f : E → ℝ) (x : E) : ℝ := (st j)⁻¹ * (f (x + st j • e) - f x)

lemma dq_LU {f : ℕ → E → ℝ} {F : E → ℝ} (h : LU f F) (hF : ContDiff ℝ 1 F) (e : E) :
    ∃ K : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, K j ≤ k j) →
      LU (fun j => dq e j (f (k j))) (fun x => fderiv ℝ F x e) := by
  choose K hK using fun j : ℕ => h ((j : ℝ) + ‖e‖) (st j ^ 2 / 2) (by have := st_pos j; positivity)
  refine ⟨K, fun k hk R ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := dq_unif hF e R (ε / 2) (by linarith)
  obtain ⟨N1, hN1⟩ := st_small δ hδ
  obtain ⟨N2, hN2⟩ := st_small (ε / 2) (by linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_ge R
  refine ⟨max N1 (max N2 N3), fun j hj x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hj
  have s0 := st_pos j
  have s1 := st_le j
  have hjR : R ≤ j := hN3.trans (by exact_mod_cast hj.2.2)
  have he := norm_nonneg e
  have a1 := hd (st j) s0 (hN1 j hj.1) x hx
  have a2 := abs_le.mp (hK j (k j) (hk j) x (by linarith))
  have a3 := abs_le.mp (hK j (k j) (hk j) (x + st j • e) (by
    have h1 := norm_add_le x (st j • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos s0] at h1
    nlinarith))
  have a4 := hN2 j hj.2.1
  set T := F (x + st j • e) - F x
  set P := f (k j) (x + st j • e) - f (k j) x
  have hPT : |(st j)⁻¹ * P - (st j)⁻¹ * T| ≤ st j := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr s0), inv_mul_le_iff₀ s0, abs_le]
    constructor
    · simp only [P, T]; nlinarith
    · simp only [P, T]; nlinarith
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp hPT
  change |(st j)⁻¹ * P - _| ≤ ε
  rw [abs_le]
  constructor <;> linarith

lemma dq_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e : E) (j : ℕ) : ContDiff ℝ 2 (dq e j f) :=
  contDiff_const.mul ((hf.comp (contDiff_id.add contDiff_const)).sub hf)

lemma dq_lap {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e : E) (j : ℕ) : Δ (dq e j f) = dq e j (Δ f) := by
  funext x
  let U := fun x => f (x + st j • e)
  have hU : ContDiff ℝ 2 U := hf.comp (contDiff_id.add contDiff_const)
  have shift : (Δ U) x = (Δ f) (x + st j • e) := by
    simp only [U, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
  change (Δ ((st j)⁻¹ • (U - f))) x = _
  have hsub : ContDiffAt ℝ 2 (U - f) x := (hU.sub hf).contDiffAt
  rw [laplacian_smul _ hsub, hU.contDiffAt.laplacian_sub hf.contDiffAt, shift]
  rfl

lemma limit_contDiff {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (h1 : LU g u)
    (h2 : LU (fun n => Δ (g n)) G) (hG : ContDiff ℝ 1 G) : ContDiff ℝ 2 u := by
  have hu := (core hg h1 h2).1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨hu.differentiable one_ne_zero, fun h => by simp at h, fun e => ?_⟩
  obtain ⟨K1, hK1⟩ := dq_LU h1 hu e
  obtain ⟨K2, hK2⟩ := dq_LU h2 hG e
  let k := fun j => max (K1 j) (K2 j)
  have c1 := hK1 k fun j => le_max_left _ _
  have c2 := hK2 k fun j => le_max_right _ _
  refine (core (f := fun j => dq e j (g (k j))) (H := fun x => fderiv ℝ G x e)
    (fun j => dq_contDiff (hg _) e j) c1 ?_).1
  simpa only [dq_lap (hg _)] using c2

lemma lap_continuous {u : E → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  have h : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have he : Δ u = fun x => ∑ i, second u x (EuclideanSpace.basisFun (Fin 9) ℝ i) :=
    funext fun x => sum_second u _ x
  rw [he]
  unfold second
  fun_prop

lemma bdry {w : E → ℝ} (hw : ContDiff ℝ 2 w) {x0 : E} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ y, ‖y - x0‖ ≤ r → c ≤ (Δ w) y) :
    ∃ y, ‖y - x0‖ ≤ r ∧ w x0 + c / 36 * r ^ 2 ≤ w y := by
  have hcw := hw.continuous
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x0 r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le)
    (show Continuous (fun x => w x - c / 36 * ‖x - x0‖ ^ 2) by fun_prop).continuousOn
  have hy : ‖y - x0‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hm (z : E) (hz : ‖z - x0‖ ≤ r) :
      w z - c / 36 * ‖z - x0‖ ^ 2 ≤ w y - c / 36 * ‖y - x0‖ ^ 2 :=
    isMaxOn_iff.mp hmax z (by rwa [mem_closedBall, dist_eq_norm])
  refine ⟨y, hy, ?_⟩
  by_cases hyr : ‖y - x0‖ = r
  · have := hm x0 (by simpa using hr.le)
    rw [hyr] at this
    simp only [sub_self, norm_zero] at this
    linarith
  · exfalso
    have hlt := lt_of_le_of_ne hy hyr
    let b := EuclideanSpace.basisFun (Fin 9) ℝ
    have terms (i : Fin 9) : second w y (b i) - c / 18 ≤ 0 := by
      have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      have hloc : IsLocalMax (fun t : ℝ => w (y + t • b i) -
          (c / 36 * ‖y - x0‖ ^ 2 + (c / 18 * inner ℝ (y - x0) (b i)) * t + c / 36 * t ^ 2)) 0 := by
        have hcn : ContinuousAt (fun t : ℝ => ‖y + t • b i - x0‖) 0 := by fun_prop
        filter_upwards [hcn.eventually (gt_mem_nhds (by simpa using hlt))] with t ht
        have h2 : ‖y + t • b i - x0‖ ^ 2
            = ‖y - x0‖ ^ 2 + 2 * (t * inner ℝ (y - x0) (b i)) + t ^ 2 := by
          rw [show y + t • b i - x0 = (y - x0) + t • b i by abel, norm_add_sq_real, norm_smul, hbi,
            real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
        have h3 := hm (y + t • b i) ht.le
        rw [h2] at h3
        simp only [zero_smul, add_zero]
        linarith
      have := local_max_second_nonpos
        (fun t => (line_deriv (hw.differentiable (by norm_num)) y (b i) t).sub
          (quadratic_deriv _ _ _ t))
        ((line_second hw y (b i)).sub (affine_deriv _ (2 * (c / 36)) 0)) hloc
      linarith
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => terms i
    simp only [Finset.sum_sub_distrib, ← sum_second w b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith [h y hy]

lemma lap_le {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (hu : ContDiff ℝ 2 u)
    (h1 : LU g u) (h2 : LU (fun n => Δ (g n)) G) (hG : Continuous G) (x0 : E) :
    (Δ u) x0 ≤ G x0 := by
  by_contra! hlt
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c < (Δ u) x0 - G x0 :=
    ⟨((Δ u) x0 - G x0) / 3, by linarith, by linarith⟩
  have hcont : Continuous (fun x => (Δ u) x - G x) := (lap_continuous hu).sub hG
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (lt_mem_nhds hc))
  have hin (y : E) (hy : ‖y - x0‖ ≤ r) : 2 * c < (Δ u) y - G y :=
    hball (by rwa [mem_closedBall, dist_eq_norm])
  have hb (y : E) (hy : ‖y - x0‖ ≤ r) : ‖y‖ ≤ ‖x0‖ + r := by
    have := norm_add_le (y - x0) x0
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨N1, hN1⟩ := h1 (‖x0‖ + r) (c / 36 * r ^ 2 / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := h2 (‖x0‖ + r) c hc0
  let n := max N1 N2
  have hw : ContDiff ℝ 2 (u - g n) := hu.sub (hg n)
  obtain ⟨y, hy, hyw⟩ := bdry hw (x0 := x0) hr hc0 (by
    intro y hy
    rw [hu.contDiffAt.laplacian_sub (hg n).contDiffAt]
    have := abs_le.mp (hN2 n (le_max_right _ _) y (hb y hy))
    linarith [hin y hy])
  have b1 := abs_le.mp (hN1 n (le_max_left _ _) y (hb y hy))
  have b2 := abs_le.mp (hN1 n (le_max_left _ _) x0 (by linarith))
  have b3 : 0 < c / 36 * r ^ 2 := by positivity
  simp only [Pi.sub_apply] at hyw
  linarith

lemma lap_neg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) : (Δ (fun y => -f y)) x = -(Δ f) x := by
  have h : (fun y => -f y) = (-1 : ℝ) • f := by ext; simp
  rw [h, laplacian_smul _ hf.contDiffAt]
  simp

lemma lap_eq {g : ℕ → E → ℝ} {u G : E → ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n)) (hu : ContDiff ℝ 2 u)
    (h1 : LU g u) (h2 : LU (fun n => Δ (g n)) G) (hG : Continuous G) (x0 : E) :
    (Δ u) x0 = G x0 := by
  refine le_antisymm (lap_le hg hu h1 h2 hG x0) ?_
  have h := lap_le (g := fun n x => -g n x) (u := fun x => -u x) (G := fun x => -G x)
    (fun n => (hg n).neg) hu.neg
    (fun R ε hε => (h1 R ε hε).imp fun N hN n hn x hx => by
      have := abs_le.mp (hN n hn x hx)
      rw [abs_le]; constructor <;> linarith)
    (fun R ε hε => (h2 R ε hε).imp fun N hN n hn x hx => by
      have := abs_le.mp (hN n hn x hx)
      show |(Δ fun x => -g n x) x - -G x| ≤ ε
      rw [lap_neg (hg n), abs_le]; constructor <;> linarith) hG.neg x0
  rw [lap_neg hu] at h
  linarith

/-- Locally uniformly convergent subsequence. -/
lemma extract {f : ℕ → E → ℝ} {C A : ℝ} (hf : ∀ k, ContDiff ℝ 2 (f k)) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ k x, |f k x| ≤ C) (hl : ∀ (k : ℕ) (x : E), ‖x‖ ≤ k → |(Δ (f k)) x| ≤ A) :
    ∃ (u : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ LU (fun k => f (φ k)) u := by
  let L := 2 * (A + 30 * (C + 1))
  have hL : 0 < L := by simp only [L]; linarith
  have lip (R : ℝ) (k : ℕ) (hk : R + 1 ≤ k) (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      |f k x - f k y| ≤ L * ‖x - y‖ := by
    have hgr (z : E) (hz : z ∈ closedBall (0 : E) R) : ‖fderiv ℝ (f k) z‖ ≤ L := by
      rw [mem_closedBall_zero_iff] at hz
      refine grad_bound (hf k) (M := C + 1) (by linarith) hA
        (fun y _ => (hb k y).trans (by linarith)) fun y hy => hl k y ?_
      have := norm_add_le (y - z) z
      rw [sub_add_cancel] at this
      linarith
    have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (f := f k)
      (fun z _ => (hf k).differentiable (by norm_num) z) hgr
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    simpa using this
  let d := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  have hK : IsCompact (Set.pi univ fun _ : ℕ => Icc (-C) C) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq (x := fun k i => f k (d i))
    fun k i _ => abs_le.mp (hb k (d i))
  rw [tendsto_pi_nhds] at ha
  obtain ⟨u, hu⟩ := cau_lim (fun k => f (φ k)) (by
    intro R ε hε
    let δ := min 1 (ε / (4 * L))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : L * δ ≤ ε / 4 := by
      have : δ ≤ ε / (4 * L) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover
      (fun i : ℕ => ball (d i) δ) (fun _ => isOpen_ball) (by
        intro x _
        obtain ⟨i, hi⟩ := hd.exists_dist_lt x hδ
        exact mem_iUnion.mpr ⟨i, mem_ball.mpr hi⟩)
    have hev : ∀ᶠ k in atTop, (∀ i ∈ t, |f (φ k) (d i) - a i| < ε / 4) ∧ R + 2 ≤ ((φ k : ℕ) : ℝ) := by
      refine Eventually.and ?_ ?_
      · rw [Filter.eventually_all_finset]
        intro i _
        have := (Metric.tendsto_nhds.mp (ha i)) (ε / 4) (by linarith)
        simpa only [Real.dist_eq, Function.comp_apply] using this
      · exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop (R + 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr hx))
    rw [mem_ball, dist_eq_norm] at hxi
    have hdi : ‖d i‖ ≤ R + 1 := by
      have := norm_sub_le x (x - d i)
      rw [sub_sub_cancel] at this
      linarith
    have hLx : L * ‖x - d i‖ ≤ ε / 4 := (mul_le_mul_of_nonneg_left hxi.le hL.le).trans hδ2
    have l1 := abs_le.mp (lip (R + 1) (φ m) (by linarith [(hN m hm).2]) x (d i) (by linarith) hdi)
    have l2 := abs_le.mp (lip (R + 1) (φ n) (by linarith [(hN n hn).2]) x (d i) (by linarith) hdi)
    have l3 := abs_lt.mp ((hN m hm).1 i hi)
    have l4 := abs_lt.mp ((hN n hn).1 i hi)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith)
  exact ⟨u, φ, hφ, hu⟩

/-- Cut a function on a ball off to a global one. -/
lemma cutoff {v : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (hv : ContDiffOn ℝ 2 v (ball 0 ((k : ℝ) + 1)))
    (hb : ∀ x, ‖x‖ < (k : ℝ) + 1 → |v x| ≤ C) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ x, |f x| ≤ C) ∧ ∀ x, ‖x‖ < (k : ℝ) + 1 / 2 → f =ᶠ[𝓝 x] v := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let χ : ContDiffBump (0 : E) := ⟨(k : ℝ) + 1 / 2, (k : ℝ) + 3 / 4, by linarith, by linarith⟩
  have hzero (x : E) (hx : (k : ℝ) + 3 / 4 ≤ ‖x‖) : χ x = 0 :=
    χ.zero_of_le_dist (by simpa [χ] using hx)
  refine ⟨fun x => χ x * v x, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < (k : ℝ) + 1
    · exact χ.contDiff.contDiffAt.mul
        (hv.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
    · have he : (fun x => χ x * v x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually
          (lt_mem_nhds (show (k : ℝ) + 3 / 4 < ‖x‖ by linarith))] with y hy
        rw [hzero y hy.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x
    by_cases hx : ‖x‖ < (k : ℝ) + 1
    · show |χ x * v x| ≤ C
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hb x hx)
    · show |χ x * v x| ≤ C
      rw [hzero x (by linarith), zero_mul, abs_zero]; exact hC
  · intro x hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hy.le)
    rw [this, one_mul]

lemma cubic_bound {s t C : ℝ} (hs : |s| ≤ C) (ht : |t| ≤ C) :
    |(s ^ 3 - s) - (t ^ 3 - t)| ≤ (3 * C ^ 2 + 1) * |s - t| := by
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp ht
  rw [show (s ^ 3 - s) - (t ^ 3 - t) = (s ^ 2 + s * t + t ^ 2 - 1) * (s - t) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t, sq_nonneg C]
  · nlinarith [sq_nonneg (s - t)]

lemma lap_bound {s l e C : ℝ} (hs : |s| ≤ C) (hl : |l + s - s ^ 3| ≤ e) (he : e ≤ 1) :
    |l| ≤ 1 + C + C ^ 3 := by
  have h1 := abs_le.mp hl
  have h2 := abs_le.mp hs
  have hc : |s ^ 3| ≤ C ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 3
  have h3 := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

end OMA.DG9H2

open OMA.DG9H2 in
open scoped Laplacian Topology in
open Filter in
theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R2.H2 := by
  intro C v hv hb
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0 (by simp)).1
  choose f hf hfb hfe using fun k => cutoff hC k (hv k) fun x hx => (hb k x hx).1
  have res (k : ℕ) (x : E) (hx : ‖x‖ ≤ k) :
      |(Δ (f k)) x + f k x - f k x ^ 3| ≤ 1 / ((k : ℝ) + 1) := by
    have he := hfe k x (by linarith)
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, he.eq_of_nhds]
    exact (hb k x (by linarith)).2
  obtain ⟨u, φ, hφ, hLU⟩ := extract hf hC (A := 1 + C + C ^ 3) (by positivity) hfb
    (fun k x hx => lap_bound (hfb k x) (res k x hx) (st_le k))
  have hu (x : E) : |u x| ≤ C :=
    le_of_tendsto (hLU.tendsto x).abs (Eventually.of_forall fun k => hfb _ x)
  have hlap : LU (fun k => Δ (f (φ k))) (fun x => u x ^ 3 - u x) := by
    intro R ε hε
    obtain ⟨N1, hN1⟩ := hLU R (ε / (2 * (3 * C ^ 2 + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := st_small (ε / 2) (by linarith)
    obtain ⟨N3, hN3⟩ := exists_nat_ge R
    refine ⟨max N1 (max N2 N3), fun k hk x hx => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hk
    have hkφ : k ≤ φ k := hφ.id_le k
    have a1 := hN1 k hk.1 x hx
    have a2 := cubic_bound (hfb (φ k) x) (hu x)
    have a3 := res (φ k) x (hx.trans (hN3.trans (by exact_mod_cast hk.2.2.trans hkφ)))
    have a4 := hN2 (φ k) (hk.2.1.trans hkφ)
    have a5 : (3 * C ^ 2 + 1) * |f (φ k) x - u x| ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at a1
      linarith
    unfold st at a4
    have b1 := abs_le.mp (a2.trans a5)
    have b2 := abs_le.mp a3
    rw [abs_le]
    constructor <;> linarith
  have hu1 := core (fun k => hf (φ k)) hLU hlap
  have hG : ContDiff ℝ 1 (fun x => u x ^ 3 - u x) := (hu1.1.pow 3).sub hu1.1
  have hu2 := limit_contDiff (fun k => hf (φ k)) hLU hlap hG
  refine ⟨u, φ, hφ, ⟨hu2, ⟨C, hu⟩, fun x => ?_⟩, fun x => ?_⟩
  · rw [lap_eq (fun k => hf (φ k)) hu2 hLU hlap hG.continuous x]
    ring
  · have hev : ∀ᶠ k in atTop, f (φ k) =ᶠ[𝓝 x] v (φ k) := by
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop ‖x‖]
        with k hk
      have hk : ‖x‖ ≤ ((φ k : ℕ) : ℝ) := hk
      exact hfe (φ k) x (by linarith)
    refine ⟨(hLU.tendsto x).congr' (hev.mono fun k hk => hk.eq_of_nhds), ?_⟩
    have h := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1 : E)).continuous.tendsto
      _).comp (hu1.2 x)
    refine Tendsto.congr' (hev.mono fun k hk => ?_) h
    simp [hk.fderiv_eq]

import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H2_R2
import Mathlib

/-!
# Analyticity of the group law in canonical coordinates (`Hilbert5.hilbert_fifth_problem.R1.H2.R2.H2`)

A connected Hausdorff topological group `H` with a chart `φ` at `1` whose inverse `E = φ.symm` maps
radial lines to local one-parameter subgroups and satisfies the product formula
`(E (u / k) * E (v / k)) ^ k → E (u + v)` has a real-analytic group law `φ (E u * E v)` near `(0, 0)`.

The proof avoids the Baker-Campbell-Hausdorff series, Ado's theorem and Gleason metrics.
1. Conjugation read in the chart is additive (product formula) and homogeneous, hence linear:
   `g * E v * g⁻¹ = E (Ad g v)` with `Ad : H →* End V` continuous (`Ctx.Ad`, `Ctx.Ad_contAt`).
2. `t ↦ Ad (E (t v))` is a one-parameter group of matrices; with the local logarithm and the
   Lie product formula (`lie_product`) one gets a linear `ad` with `Ad (E v) = exp (ad v)` (`Ctx.ad_exists`).
3. With a linear `λ` such that `ad ∘ λ ∘ ad = ad`, the smooth law
   `M (u, v) = u + v + λ (log (exp (ad u) * exp (ad v)) - ad u - ad v)` differs from `μ (u, v) = φ (E u * E v)`
   by a continuous central 2-cocycle `c` (`World.decomp`).
4. Averaging `c` against a bump function on both sides, with the change of variables formula
   (`cvK_formula`) and parametric convolution (`contDiffOn_convolution_right_with_param`), gives
   `c = δβ + c₁` with `c₁` of class `C²` (`stage1`); the doubling relation on rays splits `β = b + q`
   with `q` of class `C¹` and `b (2 x) = 2 b x` (`stage2`).
5. The product formula forces `b` to be additive, hence linear, so `μ` is `C¹` (`World.mu_C1`).
6. For a `C¹` local group law, `D₂μ(-s, s) = ∫₀¹ exp (-r ad s) dr` (computed with a block operator,
   `phiA_char`), so `t ↦ μ (t u, t v)` solves an ODE `z' = F (z) (u, v)` with `F` analytic
   (`analytic_of_C1`); the analytic radial ODE lemma then gives analyticity.

Credit: the analytic radial ODE solver `analyticAt_of_radial_ode` (Cauchy majorants, here with the
spaces generalized) and `contDiff_det_euclidean` are taken from the merged proof
`proofs/Hilbert5.hilbert_fifth_problem.R1.H3.lean` (@yhay81).
-/

namespace OMAH5Ode
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff BigOperators ENNReal NNReal

/- ### Part 3: Cauchy Majorant Multilinear Power Series ODE Solver -/

private noncomputable def mlTensor {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {j r : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) A)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) (A →L[ℝ] B)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (j + r) => E) B :=
  MultilinearMap.mkContinuous
    { toFun := fun v => g (fun i => v (Fin.natAdd j i)) (f (fun i => v (Fin.castAdd r i)))
      map_update_add' := fun m i x y => by
        have hne : ∀ (a : Fin j) (b : Fin r), Fin.castAdd r a ≠ Fin.natAdd j b := by
          intro a b h; have := congrArg Fin.val h; simp at this; omega
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · have hnat : ∀ z, (fun k : Fin r => Function.update m (Fin.castAdd r i₁) z (Fin.natAdd j k)) =
              fun k => m (Fin.natAdd j k) := by
            intro z; ext k; exact Function.update_of_ne (hne i₁ k).symm _ _
          have hcast : ∀ z, (fun k : Fin j => Function.update m (Fin.castAdd r i₁) z (Fin.castAdd r k)) =
              Function.update (fun k => m (Fin.castAdd r k)) i₁ z := by
            intro z; ext k
            by_cases hk : k = i₁
            · subst hk; simp
            · have hne' : Fin.castAdd r k ≠ Fin.castAdd r i₁ := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))
              simp [hk, hne']
          rw [hnat, hnat, hnat, hcast, hcast, hcast, f.map_update_add, map_add]
        · have hcast : ∀ z, (fun k : Fin j => Function.update m (Fin.natAdd j i₂) z (Fin.castAdd r k)) =
              fun k => m (Fin.castAdd r k) := by
            intro z; ext k; exact Function.update_of_ne (hne k i₂) _ _
          have hnat : ∀ z, (fun k : Fin r => Function.update m (Fin.natAdd j i₂) z (Fin.natAdd j k)) =
              Function.update (fun k => m (Fin.natAdd j k)) i₂ z := by
            intro z; ext k
            by_cases hk : k = i₂
            · subst hk; simp
            · have hne' : Fin.natAdd j k ≠ Fin.natAdd j i₂ := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp [hk, hne']
          rw [hcast, hcast, hcast, hnat, hnat, hnat, g.map_update_add]
          rfl
      map_update_smul' := fun m i c x => by
        have hne : ∀ (a : Fin j) (b : Fin r), Fin.castAdd r a ≠ Fin.natAdd j b := by
          intro a b h; have := congrArg Fin.val h; simp at this; omega
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · have hnat : ∀ z, (fun k : Fin r => Function.update m (Fin.castAdd r i₁) z (Fin.natAdd j k)) =
              fun k => m (Fin.natAdd j k) := by
            intro z; ext k; exact Function.update_of_ne (hne i₁ k).symm _ _
          have hcast : ∀ z, (fun k : Fin j => Function.update m (Fin.castAdd r i₁) z (Fin.castAdd r k)) =
              Function.update (fun k => m (Fin.castAdd r k)) i₁ z := by
            intro z; ext k
            by_cases hk : k = i₁
            · subst hk; simp
            · have hne' : Fin.castAdd r k ≠ Fin.castAdd r i₁ := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))
              simp [hk, hne']
          rw [hnat, hnat, hcast, hcast, f.map_update_smul, map_smul]
        · have hcast : ∀ z, (fun k : Fin j => Function.update m (Fin.natAdd j i₂) z (Fin.castAdd r k)) =
              fun k => m (Fin.castAdd r k) := by
            intro z; ext k; exact Function.update_of_ne (hne k i₂) _ _
          have hnat : ∀ z, (fun k : Fin r => Function.update m (Fin.natAdd j i₂) z (Fin.natAdd j k)) =
              Function.update (fun k => m (Fin.natAdd j k)) i₂ z := by
            intro z; ext k
            by_cases hk : k = i₂
            · subst hk; simp
            · have hne' : Fin.natAdd j k ≠ Fin.natAdd j i₂ := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp [hk, hne']
          rw [hcast, hcast, hnat, hnat, g.map_update_smul]
          rfl }
    (‖f‖ * ‖g‖)
    (fun v => by
      calc ‖g (fun i => v (Fin.natAdd j i)) (f (fun i => v (Fin.castAdd r i)))‖
          ≤ ‖g (fun i => v (Fin.natAdd j i))‖ * ‖f (fun i => v (Fin.castAdd r i))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖g‖ * ∏ i : Fin r, ‖v (Fin.natAdd j i)‖) *
              (‖f‖ * ∏ i : Fin j, ‖v (Fin.castAdd r i)‖) :=
            mul_le_mul (g.le_opNorm _) (f.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = (‖f‖ * ‖g‖) * ((∏ i : Fin j, ‖v (Fin.castAdd r i)‖) *
              ∏ i : Fin r, ‖v (Fin.natAdd j i)‖) := by ring
        _ = (‖f‖ * ‖g‖) * ∏ i : Fin (j + r), ‖v i‖ := by
            rw [← Fin.prod_univ_add (fun i : Fin (j + r) => ‖v i‖)])

private lemma norm_mlTensor_le {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {j r : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) A)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) (A →L[ℝ] B)) :
    ‖mlTensor f g‖ ≤ ‖f‖ * ‖g‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

private noncomputable def mlEval {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ} (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] B)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) B :=
  MultilinearMap.mkContinuous
    { toFun := fun v => g (Fin.tail v) (v 0)
      map_update_add' := fun m i x y => by
        cases i using Fin.cases with
        | zero =>
          have htail : ∀ z, Fin.tail (Function.update m 0 z) = Fin.tail m := fun z => by
            ext j; simp [Fin.tail]
          simp only [htail, Function.update_self, map_add]
        | succ i' =>
          have h0 : ∀ z, Function.update m i'.succ z 0 = m 0 := fun z =>
            Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
          have htail : ∀ z, Fin.tail (Function.update m i'.succ z) = Function.update (Fin.tail m) i' z := fun z => by
            ext j
            by_cases hj : j = i'
            · subst hj; simp [Fin.tail]
            · simp [Fin.tail, hj, (Fin.succ_injective _).ne hj]
          simp only [h0, htail, g.map_update_add]; rfl
      map_update_smul' := fun m i c x => by
        cases i using Fin.cases with
        | zero =>
          have htail : ∀ z, Fin.tail (Function.update m 0 z) = Fin.tail m := fun z => by
            ext j; simp [Fin.tail]
          simp only [htail, Function.update_self, map_smul]
        | succ i' =>
          have h0 : ∀ z, Function.update m i'.succ z 0 = m 0 := fun z =>
            Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
          have htail : ∀ z, Fin.tail (Function.update m i'.succ z) = Function.update (Fin.tail m) i' z := fun z => by
            ext j
            by_cases hj : j = i'
            · subst hj; simp [Fin.tail]
            · simp [Fin.tail, hj, (Fin.succ_injective _).ne hj]
          simp only [h0, htail, g.map_update_smul]; rfl }
    ‖g‖
    (fun v => by
      calc ‖g (Fin.tail v) (v 0)‖
          ≤ ‖g (Fin.tail v)‖ * ‖v 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖g‖ * ∏ i : Fin k, ‖Fin.tail v i‖) * ‖v 0‖ :=
            mul_le_mul_of_nonneg_right (g.le_opNorm _) (norm_nonneg _)
        _ = ‖g‖ * (‖v 0‖ * ∏ i : Fin k, ‖v i.succ‖) := by simp [Fin.tail]; ring
        _ = ‖g‖ * ∏ i : Fin (k + 1), ‖v i‖ := by
            rw [Fin.prod_univ_succ (fun i : Fin (k + 1) => ‖v i‖)])

private lemma mlEval_diag {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ} (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] B)) (v : E) :
    mlEval g (fun _ => v) = g (fun _ => v) v := rfl

private lemma norm_mlEval_le {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ} (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] B)) :
    ‖mlEval g‖ ≤ ‖g‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/- Compositions of `k` into `m` positive parts -/

private def compList : ℕ → ℕ → List (List ℕ)
  | 0, k => if k = 0 then [[]] else []
  | m + 1, k => (List.range k).flatMap fun i =>
      (compList m (k - (i + 1))).map fun l => (i + 1) :: l

private lemma mem_compList : ∀ {m k : ℕ} {l : List ℕ},
    l ∈ compList m k ↔ l.length = m ∧ l.sum = k ∧ ∀ j ∈ l, 1 ≤ j
  | 0, k, l => by
    unfold compList
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨rfl, _, _⟩; rfl
    · simp only [hk, ite_false, List.not_mem_nil, false_iff, not_and]
      intro hlen hsum _; rw [List.length_eq_zero_iff.mp hlen] at hsum; exact hk hsum.symm
  | m + 1, k, l => by
    unfold compList
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, l', hl', rfl⟩
      have h' := (mem_compList (m := m) (k := k - (i + 1)) (l := l')).mp hl'
      refine ⟨by simp [h'.1], by simp [h'.2.1]; omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · omega
      · exact h'.2.2 j hj'
    · rintro ⟨hlen, hsum, hpos⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
        have hsum' : a + l'.sum = k := by simpa using hsum
        refine ⟨a - 1, by omega, l', ?_, by simp; omega⟩
        rw [mem_compList]
        refine ⟨by simpa using hlen, by omega, fun j hj => hpos j (List.mem_cons_of_mem _ hj)⟩

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Stronger inductive bound: <= 2 - 1/(N+1)
      have hstrong : ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ihk =>
          have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            have h1 : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
              field_simp; ring
            rw [h1]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      have h1 := hstrong (m + 2) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

private lemma conv_inv_sq_le {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2) ≤ 16 / (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hterm : ∀ j ∈ Finset.Ico 1 k,
      (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2) ≤
        (4 / (k : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2 + 1 / ((k - j : ℕ) : ℝ) ^ 2) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hkjpos : (0 : ℝ) < (k - j : ℕ) := by exact_mod_cast (show 0 < k - j by omega)
    have hsum : (j : ℝ) + ((k - j : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.add_sub_of_le hjk.le
    rcases le_total (j : ℝ) ((k - j : ℕ) : ℝ) with hle | hge
    · have hhalf : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by linarith
      have hsq : (k : ℝ) ^ 2 ≤ 4 * ((k - j : ℕ) : ℝ) ^ 2 := by nlinarith
      have h1 : (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ 2 ≤ 4 / (k : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2)
          = (1 / ((k - j : ℕ) : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2) := by ring
        _ ≤ (4 / (k : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (4 / (k : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2 + 1 / ((k - j : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / ((k - j : ℕ) : ℝ) ^ 2 by positivity]
    · have hhalf : (k : ℝ) ≤ 2 * (j : ℝ) := by linarith
      have hsq : (k : ℝ) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
      have h1 : (1 : ℝ) / (j : ℝ) ^ 2 ≤ 4 / (k : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2)
          = (1 / (j : ℝ) ^ 2) * (1 / ((k - j : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (4 / (k : ℝ) ^ 2) * (1 / ((k - j : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (4 / (k : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2 + 1 / ((k - j : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2 by positivity]
  have h1 : ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
    have hsub : Finset.Ico 1 k ⊆ Finset.Icc 1 k := Finset.Ico_subset_Icc_self
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_sq_le_two k)
  have h2 : ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨k - j, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij]; exact h1
  calc ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Ico 1 k, (4 / (k : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2 + 1 / ((k - j : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (4 / (k : ℝ) ^ 2) * (∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ) ^ 2 +
          ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 / (k : ℝ) ^ 2) * (2 + 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16 / (k : ℝ) ^ 2 := by ring

private lemma compList_zero_of_pos {m : ℕ} (hm : 1 ≤ m) : compList m 0 = [] := by
  cases m with
  | zero => omega
  | succ m' => simp [compList]

private lemma compList_one {k : ℕ} (hk : 1 ≤ k) : compList 1 k = [[k]] := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [show (1 : ℕ) = 0 + 1 from rfl, compList, hk_eq, List.range_succ, List.flatMap_append]
  have hleft : ((List.range (k - 1)).flatMap fun i =>
      (compList 0 ((k - 1 + 1) - (i + 1))).map fun l => (i + 1) :: l) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    have hik : i < k - 1 := List.mem_range.mp hi
    have hne : k - 1 - i ≠ 0 := by omega
    simp [compList, hne]
  rw [hleft, List.nil_append]
  simp [compList, ← hk_eq]

private lemma list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_range_eq_finset {k : ℕ} (f : ℕ → ℝ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma compList_inv_sq_sum : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), 1 ≤ k →
    ((compList m k).map (fun l => (l.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod)).sum ≤
      (16 : ℝ) ^ (m - 1) / (k : ℝ) ^ 2
  | 0, hm, _, _ => by omega
  | 1, _, k, hk => by
    rw [compList_one hk]
    simp
  | m + 2, _, k, hk => by
    let w : List ℕ → ℝ := fun l => (l.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod
    have hstep : ((compList (m + 2) k).map w).sum =
        ∑ i ∈ Finset.range k,
          ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * ((compList (m + 1) (k - (i + 1))).map w).sum := by
      change (((List.range k).flatMap fun i =>
          (compList (m + 1) (k - (i + 1))).map fun l => (i + 1) :: l).map w).sum = _
      rw [List.map_flatMap, list_sum_flatMap, ← list_sum_range_eq_finset]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [List.map_map]
      have hcomp : w ∘ (fun l : List ℕ => (i + 1) :: l) =
          fun l => ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * w l := by
        ext l; simp [w]
      rw [hcomp, list_sum_map_mul_left]
    rw [hstep]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [compList_zero_of_pos (show 1 ≤ m + 1 by omega)]
    · have hsplit : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlast : k - (k - 1 + 1) = 0 := by omega
      rw [hlast, compList_zero_of_pos (show 1 ≤ m + 1 by omega)]
      simp only [List.map_nil, List.sum_nil, mul_zero, zero_add]
      have hbound : ∑ i ∈ Finset.range (k - 1),
          ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * ((compList (m + 1) (k - (i + 1))).map w).sum ≤
          (16 : ℝ) ^ m * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        have hbij : ∑ i ∈ Finset.range (k - 1),
            ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * ((compList (m + 1) (k - (i + 1))).map w).sum =
            ∑ j ∈ Finset.Ico 1 k,
              ((1 : ℝ) / (j : ℝ) ^ 2) * ((compList (m + 1) (k - j)).map w).sum := by
          refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
          · intro a _ b _ hab; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i _; rfl
        rw [hbij]
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hih := compList_inv_sq_sum (m + 1) (by omega) (k - j) (by omega)
        have heq : (16 : ℝ) ^ m * (1 / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2)) =
            (1 / (j : ℝ) ^ 2) * ((16 : ℝ) ^ m / ((k - j : ℕ) : ℝ) ^ 2) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by simpa [w] using hih) (by positivity)
      calc ∑ i ∈ Finset.range (k - 1),
            ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * ((compList (m + 1) (k - (i + 1))).map w).sum
          ≤ (16 : ℝ) ^ m * ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) ^ 2 * ((k - j : ℕ) : ℝ) ^ 2) := hbound
        _ ≤ (16 : ℝ) ^ m * (16 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (conv_inv_sq_le hk2) (by positivity)
        _ = (16 : ℝ) ^ (m + 2 - 1) / (k : ℝ) ^ 2 := by
            simp only [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring

/- List and tsum helpers + Front-coordinate currying and multilinear list composition -/

private lemma list_norm_sum_le {V : Type} [SeminormedAddCommGroup V] (L : List V) :
    ‖L.sum‖ ≤ (L.map (fun x => ‖x‖)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_map_attach_val {α β : Type} (L : List α) (f : α → β) :
    L.attach.map (fun x => f x.1) = L.map f := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

private lemma tsum_nat_zero_add {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [T2Space M] {f : ℕ → M} (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) := by
  have h1 : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  exact h1.hasSum.zero_add.tsum_eq

private noncomputable def mlPopFront {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Z) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) (Z →L[ℝ] W) :=
  MultilinearMap.mkContinuous
    { toFun := fun u =>
        LinearMap.mkContinuous
          { toFun := fun z => Q (Fin.cons (α := fun _ => Z) z u)
            map_add' := fun z₁ z₂ => by
              have h := Q.map_update_add (Fin.cons (α := fun _ => Z) z₁ u) 0 z₁ z₂
              simpa [Fin.update_cons_zero] using h
            map_smul' := fun c z => by
              have h := Q.map_update_smul (Fin.cons (α := fun _ => Z) z u) 0 c z
              simpa [Fin.update_cons_zero] using h }
          (‖Q‖ * ∏ i : Fin m, ‖u i‖)
          (fun z => by
            let consZ : Z → (Fin m → Z) → (Fin (m + 1) → Z) := fun z u => Fin.cons z u
            calc ‖Q (consZ z u)‖
                ≤ ‖Q‖ * ∏ i : Fin (m + 1), ‖consZ z u i‖ := Q.le_opNorm (consZ z u)
              _ = ‖Q‖ * (‖z‖ * ∏ i : Fin m, ‖u i‖) := by
                  rw [Fin.prod_univ_succ (fun i : Fin (m + 1) => ‖consZ z u i‖)]; simp [consZ]
              _ = (‖Q‖ * ∏ i : Fin m, ‖u i‖) * ‖z‖ := by ring)
      map_update_add' := fun u i x y => by
        ext z
        let consZ : Z → (Fin m → Z) → (Fin (m + 1) → Z) := fun z u => Fin.cons z u
        have hupd : ∀ w : Z, Function.update (consZ z u) i.succ w = consZ z (Function.update u i w) := by
          intro w; ext k; cases k using Fin.cases with
          | zero => simp [consZ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
          | succ k' =>
            by_cases hk : k' = i
            · subst hk; simp [consZ]
            · simp [consZ, hk, (Fin.succ_injective _).ne hk]
        change Q (consZ z (Function.update u i (x + y))) =
          Q (consZ z (Function.update u i x)) + Q (consZ z (Function.update u i y))
        rw [← hupd, ← hupd, ← hupd]
        exact Q.map_update_add (consZ z u) i.succ x y
      map_update_smul' := fun u i c x => by
        ext z
        let consZ : Z → (Fin m → Z) → (Fin (m + 1) → Z) := fun z u => Fin.cons z u
        have hupd : ∀ w : Z, Function.update (consZ z u) i.succ w = consZ z (Function.update u i w) := by
          intro w; ext k; cases k using Fin.cases with
          | zero => simp [consZ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
          | succ k' =>
            by_cases hk : k' = i
            · subst hk; simp [consZ]
            · simp [consZ, hk, (Fin.succ_injective _).ne hk]
        change Q (consZ z (Function.update u i (c • x))) =
          c • Q (consZ z (Function.update u i x))
        rw [← hupd, ← hupd]
        exact Q.map_update_smul (consZ z u) i.succ c x }
    ‖Q‖
    (fun u => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => by
      let consZ : Z → (Fin m → Z) → (Fin (m + 1) → Z) := fun z u => Fin.cons z u
      change ‖Q (consZ z u)‖ ≤ (‖Q‖ * ∏ i : Fin m, ‖u i‖) * ‖z‖
      calc ‖Q (consZ z u)‖
          ≤ ‖Q‖ * ∏ i : Fin (m + 1), ‖consZ z u i‖ := Q.le_opNorm (consZ z u)
        _ = ‖Q‖ * (‖z‖ * ∏ i : Fin m, ‖u i‖) := by
            rw [Fin.prod_univ_succ (fun i : Fin (m + 1) => ‖consZ z u i‖)]; simp [consZ]
        _ = (‖Q‖ * ∏ i : Fin m, ‖u i‖) * ‖z‖ := by ring))

private lemma norm_mlPopFront_le {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Z) W) :
    ‖mlPopFront Q‖ ≤ ‖Q‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg Q) _

private lemma mlPopFront_apply {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Z) W) (u : Fin m → Z) (z : Z) :
    mlPopFront Q u z = Q (Fin.cons z u) := rfl

private noncomputable def evalList {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∀ {m : ℕ}, ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W →
      (ℕ → Z) → (l : List ℕ) → l.length = m → W
  | 0, Q, _, [], _ => Q ![]
  | m + 1, Q, a, j :: l', hlen =>
      evalList (mlPopFront Q) a l' (by simpa using hlen) (a j)

private lemma norm_evalList_le {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∀ {m : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W)
      (a : ℕ → Z) (l : List ℕ) (hlen : l.length = m),
      ‖evalList Q a l hlen‖ ≤ ‖Q‖ * (l.map (fun j => ‖a j‖)).prod
  | 0, Q, _, [], _ => by
      simp only [evalList, List.map_nil, List.prod_nil, mul_one]
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using Q.le_opNorm ![]
  | m + 1, Q, a, j :: l', hlen => by
      simp only [evalList, List.map_cons, List.prod_cons]
      have h1 : ‖evalList (mlPopFront Q) a l' (by simpa using hlen) (a j)‖ ≤
          ‖evalList (mlPopFront Q) a l' (by simpa using hlen)‖ * ‖a j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 := norm_evalList_le (mlPopFront Q) a l' (by simpa using hlen)
      have h3 := norm_mlPopFront_le Q
      have hprod_nn : 0 ≤ (l'.map (fun k => ‖a k‖)).prod :=
        List.prod_nonneg (fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
      calc ‖evalList (mlPopFront Q) a l' (by simpa using hlen) (a j)‖
          ≤ ‖evalList (mlPopFront Q) a l' (by simpa using hlen)‖ * ‖a j‖ := h1
        _ ≤ (‖mlPopFront Q‖ * (l'.map (fun k => ‖a k‖)).prod) * ‖a j‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ (‖Q‖ * (l'.map (fun k => ‖a k‖)).prod) * ‖a j‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hprod_nn) (norm_nonneg _)
        _ = ‖Q‖ * (‖a j‖ * (l'.map (fun k => ‖a k‖)).prod) := by ring

private noncomputable def mlApplyList {E Z W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j => E) Z) :
    ∀ {m : ℕ}, ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W →
      (l : List ℕ) → l.length = m →
      ContinuousMultilinearMap ℝ (fun _ : Fin l.sum => E) W
  | 0, Q, [], _ => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (Q ![])
  | m + 1, Q, j :: l', hlen =>
      mlTensor (c j) (mlApplyList c (mlPopFront Q) l' (by simpa using hlen))

private lemma mlApplyList_diag {E Z W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j => E) Z) :
    ∀ {m : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W)
      (l : List ℕ) (hlen : l.length = m) (v : E),
      mlApplyList c Q l hlen (fun _ => v) = evalList Q (fun j => c j (fun _ => v)) l hlen
  | 0, _, [], _, _ => rfl
  | m + 1, Q, j :: l', hlen, v => by
      change mlApplyList c (mlPopFront Q) l' (by simpa using hlen) (fun _ => v) (c j (fun _ => v)) = _
      rw [mlApplyList_diag c (mlPopFront Q) l' (by simpa using hlen) v]
      rfl

private lemma norm_mlApplyList_le {E Z W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j => E) Z) :
    ∀ {m : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W)
      (l : List ℕ) (hlen : l.length = m),
      ‖mlApplyList c Q l hlen‖ ≤ ‖Q‖ * (l.map (fun j => ‖c j‖)).prod
  | 0, Q, [], _ => by
      change ‖ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (Q ![])‖ ≤ ‖Q‖ * 1
      rw [mul_one]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg Q) (fun x => ?_)
      rw [ContinuousMultilinearMap.constOfIsEmpty_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using Q.le_opNorm ![]
  | m + 1, Q, j :: l', hlen => by
      simp only [mlApplyList, List.map_cons, List.prod_cons]
      have h1 := norm_mlTensor_le (c j) (mlApplyList c (mlPopFront Q) l' (by simpa using hlen))
      have h2 := norm_mlApplyList_le c (mlPopFront Q) l' (by simpa using hlen)
      have h3 := norm_mlPopFront_le Q
      have hprod_nn : 0 ≤ (l'.map (fun k => ‖c k‖)).prod :=
        List.prod_nonneg (fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
      calc ‖mlTensor (c j) (mlApplyList c (mlPopFront Q) l' (by simpa using hlen))‖
          ≤ ‖c j‖ * ‖mlApplyList c (mlPopFront Q) l' (by simpa using hlen)‖ := h1
        _ ≤ ‖c j‖ * (‖mlPopFront Q‖ * (l'.map (fun k => ‖c k‖)).prod) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ ‖c j‖ * (‖Q‖ * (l'.map (fun k => ‖c k‖)).prod) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hprod_nn) (norm_nonneg _)
        _ = ‖Q‖ * (‖c j‖ * (l'.map (fun k => ‖c k‖)).prod) := by ring

private lemma mlApplyList_congr {E Z W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {c₁ c₂ : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j => E) Z} :
    ∀ {m : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W)
      (l : List ℕ) (hlen : l.length = m),
      (∀ j ∈ l, c₁ j = c₂ j) → mlApplyList c₁ Q l hlen = mlApplyList c₂ Q l hlen
  | 0, _, [], _, _ => rfl
  | m + 1, Q, j :: l', hlen, hEq => by
      simp only [mlApplyList]
      rw [hEq j (List.mem_cons_self ..),
          mlApplyList_congr (mlPopFront Q) l' (by simpa using hlen)
            (fun k hk => hEq k (List.mem_cons_of_mem _ hk))]

/- Cauchy product for m-multilinear map evaluated on a power series -/

private noncomputable def sumEvalList {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W) (a : ℕ → Z) (k : ℕ) : W :=
  ((compList m k).attach.map (fun l => evalList Q a l.1 (mem_compList.mp l.2).1)).sum

private lemma sumEvalList_eq_zero_of_nil {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W) (a : ℕ → Z) (k : ℕ)
    (h : compList m k = []) : sumEvalList Q a k = 0 := by
  unfold sumEvalList
  have hattach : (compList m k).attach = [] := by rw [h]; rfl
  rw [hattach]; simp

private lemma norm_sumEvalList_le {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W) (a : ℕ → Z) (k : ℕ) :
    ‖sumEvalList Q a k‖ ≤ ‖Q‖ * ((compList m k).map (fun l => (l.map (fun j => ‖a j‖)).prod)).sum := by
  have h1 : ‖sumEvalList Q a k‖ ≤
      (((compList m k).attach.map (fun l => ‖evalList Q a l.1 (mem_compList.mp l.2).1‖)).sum) := by
    unfold sumEvalList
    simpa only [List.map_map, Function.comp_def] using list_norm_sum_le
      ((compList m k).attach.map (fun l => evalList Q a l.1 (mem_compList.mp l.2).1))
  have h2 : (((compList m k).attach.map (fun l => ‖evalList Q a l.1 (mem_compList.mp l.2).1‖)).sum) ≤
      ((compList m k).map (fun l => ‖Q‖ * (l.map (fun j => ‖a j‖)).prod)).sum := by
    rw [← list_map_attach_val (compList m k) (fun l => ‖Q‖ * (l.map (fun j => ‖a j‖)).prod)]
    exact List.sum_le_sum (fun l _ => norm_evalList_le Q a l.1 (mem_compList.mp l.2).1)
  rw [list_sum_map_mul_left] at h2
  exact h1.trans h2

private lemma hasSum_compList_prod {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j)
    (hb_sum : Summable (fun i : ℕ => b (i + 1))) :
    ∀ m : ℕ, HasSum (fun k : ℕ => ((compList m k).map (fun l => (l.map b).prod)).sum)
      ((∑' i : ℕ, b (i + 1)) ^ m)
  | 0 => by
    have h0 : (fun k : ℕ => ((compList 0 k).map (fun l => (l.map b).prod)).sum) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [compList, hk]
    rw [h0, pow_zero]
    exact hasSum_ite_eq 0 (1 : ℝ)
  | m + 1 => by
    have hih := hasSum_compList_prod hb_nn hb_sum m
    let f : ℕ → ℝ := fun k => if k = 0 then 0 else b k
    have hf_sum : HasSum f (∑' i : ℕ, b (i + 1)) := by
      have := (hasSum_nat_add_iff' 1 (f := f)).mp (by simpa [f] using hb_sum.hasSum)
      exact this
    have hf_norm : Summable (fun k => ‖f k‖) := by
      have : (fun k => ‖f k‖) = f := by
        ext k; by_cases hk : k = 0 <;> simp [f, hk, Real.norm_of_nonneg (hb_nn k)]
      rw [this]; exact hf_sum.summable
    have hih_norm : Summable (fun k => ‖((compList m k).map (fun l => (l.map b).prod)).sum‖) := by
      have : (fun k => ‖((compList m k).map (fun l => (l.map b).prod)).sum‖) =
          fun k => ((compList m k).map (fun l => (l.map b).prod)).sum := by
        ext k
        apply Real.norm_of_nonneg
        apply List.sum_nonneg
        intro r hr
        rcases List.mem_map.mp hr with ⟨l, _, rfl⟩
        exact List.prod_nonneg (fun _ hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hb_nn j)
      rw [this]; exact hih.summable
    have hsum_anti : Summable (fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k,
        f kl.1 * ((compList m kl.2).map (fun l => (l.map b).prod)).sum) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hih_norm).of_norm
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hih_norm
    rw [hf_sum.tsum_eq, hih.tsum_eq] at htsum_eq
    have hcauchy : HasSum (fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k,
        f kl.1 * ((compList m kl.2).map (fun l => (l.map b).prod)).sum)
        ((∑' i : ℕ, b (i + 1)) * (∑' i : ℕ, b (i + 1)) ^ m) :=
      htsum_eq ▸ hsum_anti.hasSum
    rw [pow_succ']
    refine hcauchy.congr_fun fun k => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * ((compList m j).map (fun l => (l.map b).prod)).sum)]
    symm
    -- Show ∑ i ∈ range (k+1), f i * S_m (k - i) = ((compList (m+1) k).map prod).sum
    change (∑ i ∈ Finset.range (k + 1),
      f i * ((compList m (k - i)).map (fun l => (l.map b).prod)).sum) =
      ((compList (m + 1) k).map (fun l => (l.map b).prod)).sum
    rw [Finset.sum_range_succ']
    simp only [f, ite_true, zero_mul, add_zero]
    have hstep : ((compList (m + 1) k).map (fun l => (l.map b).prod)).sum =
        ∑ i ∈ Finset.range k,
          b (i + 1) * ((compList m (k - (i + 1))).map (fun l => (l.map b).prod)).sum := by
      change (((List.range k).flatMap fun i =>
          (compList m (k - (i + 1))).map fun l => (i + 1) :: l).map (fun l => (l.map b).prod)).sum = _
      rw [List.map_flatMap, list_sum_flatMap, ← list_sum_range_eq_finset]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [List.map_map]
      have hcomp : (fun l : List ℕ => (l.map b).prod) ∘ (fun l : List ℕ => (i + 1) :: l) =
          fun l => b (i + 1) * (l.map b).prod := by ext l; simp
      rw [hcomp, list_sum_map_mul_left]
    rw [hstep]
    apply Finset.sum_congr rfl
    intro i _
    simp

private lemma list_sum_map_eval_apply {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {α : Type} (L : List α)
    (g : α → (Z →L[ℝ] W)) (x : Z) :
    (L.map g).sum x = (L.map (fun a => g a x)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma sumEvalList_succ {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Z) W) (a : ℕ → Z) (k : ℕ) :
    sumEvalList Q a k =
      ∑ i ∈ Finset.range k, sumEvalList (mlPopFront Q) a (k - (i + 1)) (a (i + 1)) := by
  -- Use Finset.sum via list_sum_flatMap on unattached compList by defining a total wrapper
  have h1 : ∀ (L : List (List ℕ)) (hL : ∀ l ∈ L, l.length = m + 1),
      (L.attach.map (fun l => evalList Q a l.1 (hL l.1 l.2))).sum =
      (L.map (fun l => if h : l.length = m + 1 then evalList Q a l h else 0)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
      rw [dif_pos (hL x (List.mem_cons_self ..))]
      congr 1
      exact ih (fun l hl => hL l (List.mem_cons_of_mem _ hl))
  have h2 : ∀ (L : List (List ℕ)) (hL : ∀ l ∈ L, l.length = m),
      (L.attach.map (fun l => evalList (mlPopFront Q) a l.1 (hL l.1 l.2))).sum =
      (L.map (fun l => if h : l.length = m then evalList (mlPopFront Q) a l h else 0)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
      rw [dif_pos (hL x (List.mem_cons_self ..))]
      congr 1
      exact ih (fun l hl => hL l (List.mem_cons_of_mem _ hl))
  unfold sumEvalList
  rw [h1 _ (fun l hl => (mem_compList.mp hl).1)]
  change (((List.range k).flatMap fun i =>
      (compList m (k - (i + 1))).map fun l => (i + 1) :: l).map
        (fun l => if h : l.length = m + 1 then evalList Q a l h else 0)).sum = _
  rw [List.map_flatMap]
  -- Prove list sum over flatMap in W
  have hflat : ∀ (L : List ℕ) (f : ℕ → List W),
      (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hrange : ∀ (n : ℕ) (f : ℕ → W), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hflat, hrange]
  apply Finset.sum_congr rfl
  intro i _
  rw [h2 _ (fun l hl => (mem_compList.mp hl).1), list_sum_map_eval_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l hl
  have hlen : l.length = m := (mem_compList.mp hl).1
  have hlen' : ((i + 1) :: l).length = m + 1 := by simp [hlen]
  simp only [Function.comp_apply, dif_pos hlen, dif_pos hlen']
  rfl

private lemma hasSum_sumEvalList {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a : ℕ → Z} {t : ℝ} (hsum : Summable (fun i : ℕ => ‖a (i + 1)‖ * |t| ^ (i + 1))) :
    ∀ {m : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => Z) W),
      HasSum (fun k : ℕ => (t ^ k) • sumEvalList Q a k)
        (Q (fun _ => ∑' i : ℕ, (t ^ (i + 1)) • a (i + 1)))
  | 0, Q => by
    have h0 : (fun k : ℕ => (t ^ k) • sumEvalList Q a k) =
        fun k => if k = 0 then Q ![] else 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [sumEvalList, compList, evalList]
      · have hnil : compList 0 k = [] := by unfold compList; simp [hk]
        have hzero : sumEvalList Q a k = 0 := by
          unfold sumEvalList
          have hattach : (compList 0 k).attach = [] := by rw [hnil]; rfl
          rw [hattach]; simp
        simp [hzero, hk]
    rw [h0]
    have hQ : Q (fun _ => ∑' i : ℕ, (t ^ (i + 1)) • a (i + 1)) = Q ![] := by
      congr 1; ext i; exact Fin.elim0 i
    rw [hQ]
    exact hasSum_ite_eq 0 (Q ![])
  | m + 1, Q => by
    set z : Z := ∑' i : ℕ, (t ^ (i + 1)) • a (i + 1)
    have hih := hasSum_sumEvalList hsum (mlPopFront Q)
    have hz_sum : HasSum (fun i : ℕ => (t ^ (i + 1)) • a (i + 1)) z := by
      refine Summable.hasSum (Summable.of_norm ?_)
      refine hsum.congr (fun i => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    let g : ℕ → Z := fun k => if k = 0 then 0 else (t ^ k) • a k
    have hg_sum : HasSum g z :=
      (hasSum_nat_add_iff' 1 (f := g)).mp (by simpa [g] using hz_sum)
    have hg_norm : Summable (fun k => ‖g k‖) := by
      have h1 : Summable (fun i => ‖g (i + 1)‖) := by
        refine hsum.congr (fun i => ?_)
        simp only [g, Nat.succ_ne_zero, ite_false, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
      exact (summable_nat_add_iff 1).mp h1
    let S : ℕ → (Z →L[ℝ] W) := fun r => (t ^ r) • sumEvalList (mlPopFront Q) a r
    have hS_norm : Summable (fun r => ‖S r‖) := by
      let b : ℕ → ℝ := fun j => ‖a j‖ * |t| ^ j
      have hb_nn : ∀ j, 0 ≤ b j := fun j => by positivity
      have hb_sum : Summable (fun i => b (i + 1)) := hsum
      have hcomp_sum := (hasSum_compList_prod hb_nn hb_sum m).summable.mul_left ‖mlPopFront Q‖
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hcomp_sum
      have h1 := norm_sumEvalList_le (mlPopFront Q) a r
      have h2 : ‖S r‖ = |t| ^ r * ‖sumEvalList (mlPopFront Q) a r‖ := by
        simp [S, norm_smul, Real.norm_eq_abs]
      rw [h2]
      have hprod_eq : |t| ^ r * ((compList m r).map (fun l => (l.map (fun j => ‖a j‖)).prod)).sum =
          ((compList m r).map (fun l => (l.map b).prod)).sum := by
        rw [← list_sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro l hl
        have hsum_l : l.sum = r := (mem_compList.mp hl).2.1
        rw [← hsum_l]
        clear hsum_l hl
        induction l with
        | nil => simp
        | cons j ls ih =>
          simp only [List.sum_cons, List.map_cons, List.prod_cons, pow_add, b]
          rw [mul_assoc, ← ih]; ring
      calc |t| ^ r * ‖sumEvalList (mlPopFront Q) a r‖
          ≤ |t| ^ r * (‖mlPopFront Q‖ * ((compList m r).map (fun l => (l.map (fun j => ‖a j‖)).prod)).sum) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖mlPopFront Q‖ * (|t| ^ r * ((compList m r).map (fun l => (l.map (fun j => ‖a j‖)).prod)).sum) := by ring
        _ = ‖mlPopFront Q‖ * ((compList m r).map (fun l => (l.map b).prod)).sum := by rw [hprod_eq]
    -- Bilinear Cauchy product of HasSum S (mlPopFront Q (fun _ => z)) and HasSum g z
    have hprod_summable : Summable (fun p : ℕ × ℕ => S p.2 (g p.1)) := by
      refine Summable.of_norm ?_
      have hmul : Summable (fun p : ℕ × ℕ => ‖S p.2‖ * ‖g p.1‖) :=
        (hg_norm.mul_of_nonneg hS_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
          (fun p => mul_comm _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmul
      exact ContinuousLinearMap.le_opNorm (S p.2) (g p.1)
    have hsum_prod : HasSum (fun p : ℕ × ℕ => S p.2 (g p.1)) (mlPopFront Q (fun _ => z) z) := by
      have h1 : HasSum (fun i => ∑' r, S r (g i)) (mlPopFront Q (fun _ => z) z) := by
        have heq : ∀ i, ∑' r, S r (g i) = mlPopFront Q (fun _ => z) (g i) := by
          intro i
          exact ((ContinuousLinearMap.apply ℝ W (g i)).hasSum hih).tsum_eq
        simp_rw [heq]
        exact (mlPopFront Q (fun _ => z)).hasSum hg_sum
      have ht := hprod_summable.tsum_prod
      have hval : ∑' p : ℕ × ℕ, S p.2 (g p.1) = mlPopFront Q (fun _ => z) z := by
        rw [ht]
        exact h1.tsum_eq
      exact hval ▸ hprod_summable.hasSum
    -- Group hsum_prod by diagonal k = p.1 + p.2 via Equiv.sigmaFiberEquiv
    have hgroup : HasSum (fun k : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, S p.2 (g p.1))
        (mlPopFront Q (fun _ => z) z) := by
      have hEq : (fun k : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, S p.2 (g p.1)) =
          fun k => ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, S x.1.2 (g x.1.1) := by
        ext k
        let e : (Finset.HasAntidiagonal.antidiagonal k) ≃ {p : ℕ × ℕ // p.1 + p.2 = k} :=
          { toFun := fun p => ⟨p.1, Finset.HasAntidiagonal.mem_antidiagonal.mp p.2⟩
            invFun := fun x => ⟨x.1, Finset.HasAntidiagonal.mem_antidiagonal.mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← e.tsum_eq, tsum_fintype]
        simp only [e, Equiv.coe_fn_mk]
        exact (Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal k) (fun p => S p.2 (g p.1))).symm
      rw [hEq]
      have hsig := (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)).hasSum_iff.mpr hsum_prod
      exact hsig.sigma (fun k => (hprod_summable.subtype _).hasSum)
    have hQeq : Q (fun _ => z) = mlPopFront Q (fun _ => z) z := by
      rw [mlPopFront_apply]
      congr 1; ext i; cases i using Fin.cases <;> rfl
    rw [hQeq]
    refine hgroup.congr_fun fun k => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => S j (g i)), Finset.sum_range_succ', sumEvalList_succ]
    simp only [g, ite_true, map_zero, add_zero, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    simp only [S, Nat.succ_ne_zero, ite_false, smul_apply, map_smul, smul_smul]
    congr 1
    rw [← pow_add]
    congr 1
    omega

/- Structural recursion for the Cauchy-majorant multilinear power series `c` -/

private noncomputable def cSeq {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) :
    ℕ → ∀ k : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) Z
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => mlEval (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (P 0 ![]))
  | N + 1, k + 2 =>
      ((k + 2 : ℝ)⁻¹) • ∑ m ∈ Finset.Icc 1 (k + 1),
        ((compList m (k + 1)).attach.map fun l =>
          mlEval ((mlApplyList (cSeq P N) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
            (finCongr (mem_compList.mp l.2).2.1))).sum

private lemma cSeq_stable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) :
    ∀ k N₁ N₂, k ≤ N₁ → k ≤ N₂ → cSeq P N₁ k = cSeq P N₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro N₁ N₂ h₁ h₂
    match k with
    | 0 =>
      cases N₁ <;> cases N₂ <;> rfl
    | 1 =>
      obtain ⟨n₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₁ ≠ 0)
      obtain ⟨n₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₂ ≠ 0)
      rfl
    | k' + 2 =>
      obtain ⟨n₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₁ ≠ 0)
      obtain ⟨n₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₂ ≠ 0)
      simp only [cSeq]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      apply List.map_congr_left
      intro l _
      congr 2
      apply mlApplyList_congr
      intro j hj
      have hj_le : j ≤ k' + 1 := by
        have hsum := (mem_compList.mp l.2).2.1
        have hle := List.le_sum_of_mem hj
        omega
      exact ih j (by omega) n₁ n₂ (by omega) (by omega)

private noncomputable def cSer {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) : FormalMultilinearSeries ℝ E Z :=
  fun k => cSeq P k k

private lemma cSer_zero {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) : cSer P 0 = 0 := rfl

private lemma cSer_one_diag {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) (v : E) :
    cSer P 1 (fun _ => v) = P 0 ![] v := rfl

private lemma cSer_succ_succ {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) (k : ℕ) :
    cSer P (k + 2) = ((k + 2 : ℝ)⁻¹) • ∑ m ∈ Finset.Icc 1 (k + 1),
      ((compList m (k + 1)).attach.map fun l =>
        mlEval ((mlApplyList (cSer P) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
          (finCongr (mem_compList.mp l.2).2.1))).sum := by
  change cSeq P (k + 2) (k + 2) = _
  simp only [cSeq]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply List.map_congr_left
  intro l _
  congr 2
  apply mlApplyList_congr
  intro j hj
  have hj_le : j ≤ k + 1 := by
    have hsum := (mem_compList.mp l.2).2.1
    have hle := List.le_sum_of_mem hj
    omega
  exact cSeq_stable P j (k + 1) j hj_le le_rfl

private lemma cSer_succ_succ_diag {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z)) (k : ℕ) (v : E) :
    ((k + 2 : ℝ)) • cSer P (k + 2) (fun _ => v) =
      ∑ m ∈ Finset.Icc 1 (k + 1),
        sumEvalList (P m) (fun j => cSer P j (fun _ => v)) (k + 1) v := by
  rw [cSer_succ_succ]
  simp only [smul_apply, smul_smul,
    mul_inv_cancel₀ (by positivity : (k + 2 : ℝ) ≠ 0), one_smul,
    sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  have hlist_eval : ∀ (L : List (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => E) Z)),
      L.sum (fun _ => v) = (L.map (fun g => g (fun _ => v))).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [hlist_eval, List.map_map, sumEvalList, list_sum_map_eval_apply]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, mlEval_diag, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  exact mlApplyList_diag (cSer P) (P m) l.1 _ v

private lemma norm_cSer_le {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : FormalMultilinearSeries ℝ Z (E →L[ℝ] Z))
    {M R : ℝ} (hM : 1 ≤ M) (hR : 0 < R) (hP : ∀ m, ‖P m‖ ≤ M * R⁻¹ ^ m) :
    let A := M
    let B := 64 * (M + 1) * (A + 1) / R
    ∀ k : ℕ, 1 ≤ k → ‖cSer P k‖ ≤ A * B ^ (k - 1) / (k : ℝ) ^ 2 := by
  intro A B
  have hA : 1 ≤ A := hM
  have hB_pos : 0 < B := by positivity
  have hratio : 16 * A / (R * B) ≤ 1 / 2 := by
    have hRB : R * B = 64 * (M + 1) * (A + 1) := by dsimp [B]; field_simp [hR.ne']
    rw [div_le_iff₀ (by positivity), hRB]
    nlinarith
  have hpref : 8 * M * A / (R * B) ≤ A := by
    have hRB : R * B = 64 * (M + 1) * (A + 1) := by dsimp [B]; field_simp [hR.ne']
    rw [div_le_iff₀ (by positivity), hRB]
    have h1 : 8 * M ≤ 64 * (M + 1) * (A + 1) := by nlinarith
    nlinarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_pow, div_one]
      change ‖mlEval (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (P 0 ![]))‖ ≤ A
      calc ‖mlEval (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (P 0 ![]))‖
          ≤ ‖ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (P 0 ![])‖ := norm_mlEval_le _
        _ = ‖P 0 ![]‖ := by simp [ContinuousMultilinearMap.norm_constOfIsEmpty]
        _ ≤ ‖P 0‖ := by simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using (P 0).le_opNorm ![]
        _ ≤ M * R⁻¹ ^ 0 := hP 0
        _ = A := by simp [A]
    | n + 2 =>
      set s := n + 1
      have hs1 : 1 ≤ s := Nat.succ_pos n
      rw [cSer_succ_succ, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum_norm :
          ‖∑ m ∈ Finset.Icc 1 s, ((compList m s).attach.map fun l =>
            mlEval ((mlApplyList (cSer P) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
              (finCongr (mem_compList.mp l.2).2.1))).sum‖ ≤
          ∑ m ∈ Finset.Icc 1 s,
            (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * ((16 : ℝ) ^ (m - 1) / (s : ℝ) ^ 2) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 s,
              ‖((compList m s).attach.map fun l =>
                mlEval ((mlApplyList (cSer P) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
                  (finCongr (mem_compList.mp l.2).2.1))).sum‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 s,
              (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * ((16 : ℝ) ^ (m - 1) / (s : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hms : m ≤ s := (Finset.mem_Icc.mp hm).2
            have h1 : ‖((compList m s).attach.map fun l =>
                mlEval ((mlApplyList (cSer P) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
                  (finCongr (mem_compList.mp l.2).2.1))).sum‖ ≤
                ((compList m s).attach.map fun l =>
                  (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * (l.1.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod).sum := by
              refine (list_norm_sum_le _).trans ?_
              rw [List.map_map]
              refine List.sum_le_sum fun l _ => ?_
              dsimp only [Function.comp_apply]
              have hlen := (mem_compList.mp l.2).1
              have hsuml := (mem_compList.mp l.2).2.1
              have hposl := (mem_compList.mp l.2).2.2
              have hn1 := norm_mlEval_le ((mlApplyList (cSer P) (P m) l.1 hlen).domDomCongr (finCongr hsuml))
              rw [ContinuousMultilinearMap.norm_domDomCongr] at hn1
              have hn2 := norm_mlApplyList_le (cSer P) (P m) l.1 hlen
              have hprod_le : (l.1.map (fun j => ‖cSer P j‖)).prod ≤
                  A ^ m * B ^ (s - m) * (l.1.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod := by
                have hgen : ∀ (L : List ℕ), (∀ j ∈ L, 1 ≤ j ∧ j ≤ s) →
                    (L.map (fun j => ‖cSer P j‖)).prod ≤
                      A ^ L.length * B ^ (L.sum - L.length) * (L.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod := by
                  intro L hL
                  induction L with
                  | nil => simp
                  | cons j ls ihL =>
                    have hj1 := (hL j (List.mem_cons_self ..)).1
                    have hjs := (hL j (List.mem_cons_self ..)).2
                    have hcj := ih j (by omega) hj1
                    have hls := ihL (fun r hr => hL r (List.mem_cons_of_mem _ hr))
                    have hls_len : ls.length ≤ ls.sum := by
                      have haux : ∀ L' : List ℕ, (∀ r ∈ L', 1 ≤ r) → L'.length ≤ L'.sum := by
                        intro L' hL'
                        induction L' with
                        | nil => simp
                        | cons a t iht =>
                          have ha1 := hL' a (List.mem_cons_self ..)
                          have ht := iht (fun r hr => hL' r (List.mem_cons_of_mem _ hr))
                          simp; omega
                      exact haux ls (fun r hr => (hL r (List.mem_cons_of_mem _ hr)).1)
                    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
                    calc ‖cSer P j‖ * (ls.map (fun r => ‖cSer P r‖)).prod
                        ≤ (A * B ^ (j - 1) / (j : ℝ) ^ 2) *
                            (A ^ ls.length * B ^ (ls.sum - ls.length) *
                              (ls.map (fun r => (1 : ℝ) / (r : ℝ) ^ 2)).prod) :=
                          mul_le_mul hcj hls
                            (List.prod_nonneg (fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _))
                            (by positivity)
                      _ = A ^ (ls.length + 1) * (B ^ (j - 1) * B ^ (ls.sum - ls.length)) *
                            ((1 / (j : ℝ) ^ 2) * (ls.map (fun r => (1 : ℝ) / (r : ℝ) ^ 2)).prod) := by
                          rw [pow_succ]; ring
                      _ = A ^ (ls.length + 1) * B ^ (j + ls.sum - (ls.length + 1)) *
                            ((1 / (j : ℝ) ^ 2) * (ls.map (fun r => (1 : ℝ) / (r : ℝ) ^ 2)).prod) := by
                          rw [← pow_add, show (j - 1) + (ls.sum - ls.length) = j + ls.sum - (ls.length + 1) by omega]
                have := hgen l.1 (fun j hj => ⟨hposl j hj, (List.le_sum_of_mem hj).trans hsuml.le⟩)
                rwa [hlen, hsuml] at this
              have hprod_nn : 0 ≤ (l.1.map (fun j => ‖cSer P j‖)).prod :=
                List.prod_nonneg (fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
              calc _ ≤ ‖P m‖ * (l.1.map (fun j => ‖cSer P j‖)).prod := hn1.trans hn2
                _ ≤ (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m) * (l.1.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod) :=
                    mul_le_mul (hP m) hprod_le hprod_nn (by positivity)
                _ = (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * (l.1.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod := by ring
            have hmap : ((compList m s).attach.map fun l =>
                (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * (l.1.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod).sum =
                (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) *
                  ((compList m s).map (fun l => (l.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod)).sum := by
              rw [list_map_attach_val (compList m s) (fun l =>
                (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * (l.map (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).prod),
                list_sum_map_mul_left]
            rw [hmap] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (compList_inv_sq_sum m hm1 s hs1) (by positivity))
      -- Bound the sum over m ∈ Icc 1 s by geometric series
      have hgeom : ∑ m ∈ Finset.Icc 1 s,
          (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * ((16 : ℝ) ^ (m - 1) / (s : ℝ) ^ 2) ≤
          (2 * M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2) := by
        have hterm : ∀ m ∈ Finset.Icc 1 s,
            (M * R⁻¹ ^ m) * (A ^ m * B ^ (s - m)) * ((16 : ℝ) ^ (m - 1) / (s : ℝ) ^ 2) =
            (M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2) * (16 * A / (R * B)) ^ (m - 1) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hms : m ≤ s := (Finset.mem_Icc.mp hm).2
          have hBs : B ^ s = B ^ (s - m) * B ^ (m - 1) * B := by
            rw [← pow_add, ← pow_succ, show s - m + (m - 1) + 1 = s by omega]
          have hRm : R⁻¹ ^ m = R⁻¹ * R⁻¹ ^ (m - 1) := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]
          have hAm : A ^ m = A * A ^ (m - 1) := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]
          have h16 : (16 * A / (R * B)) ^ (m - 1) =
              16 ^ (m - 1) * A ^ (m - 1) * R⁻¹ ^ (m - 1) * B⁻¹ ^ (m - 1) := by
            rw [div_eq_mul_inv, mul_inv, mul_pow, mul_pow, mul_pow]; ring
          have hB1 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB_pos.ne'
          have hBm : B ^ (m - 1) * B⁻¹ ^ (m - 1) = 1 := by rw [← mul_pow, hB1, one_pow]
          have hRB_div : M * A / (R * B) = M * A * R⁻¹ * B⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
          rw [hBs, hRm, hAm, h16, hRB_div]
          calc (M * (R⁻¹ * R⁻¹ ^ (m - 1))) * (A * A ^ (m - 1) * B ^ (s - m)) * ((16 : ℝ) ^ (m - 1) / (s : ℝ) ^ 2)
              = (M * A * R⁻¹ * R⁻¹ ^ (m - 1) * A ^ (m - 1) * 16 ^ (m - 1) / (s : ℝ) ^ 2) * B ^ (s - m) * 1 * 1 := by ring
            _ = (M * A * R⁻¹ * R⁻¹ ^ (m - 1) * A ^ (m - 1) * 16 ^ (m - 1) / (s : ℝ) ^ 2) * B ^ (s - m) *
                  (B ^ (m - 1) * B⁻¹ ^ (m - 1)) * (B * B⁻¹) := by rw [hBm, hB1]
            _ = M * A * R⁻¹ * B⁻¹ * (B ^ (s - m) * B ^ (m - 1) * B / (s : ℝ) ^ 2) *
                  (16 ^ (m - 1) * A ^ (m - 1) * R⁻¹ ^ (m - 1) * B⁻¹ ^ (m - 1)) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hhalf : ∑ m ∈ Finset.Icc 1 s, (16 * A / (R * B)) ^ (m - 1) ≤ 2 := by
          calc ∑ m ∈ Finset.Icc 1 s, (16 * A / (R * B)) ^ (m - 1)
              ≤ ∑ m ∈ Finset.Icc 1 s, (1 / 2 : ℝ) ^ (m - 1) :=
                Finset.sum_le_sum (fun m _ => pow_le_pow_left₀ (by positivity) hratio _)
            _ = ∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
                · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
            _ = 2 - 2 * (1 / 2 : ℝ) ^ s := by
                rw [geom_sum_eq (by norm_num)]; ring
            _ ≤ 2 := by
                have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
                linarith
        calc (M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 s, (16 * A / (R * B)) ^ (m - 1)
            ≤ (M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = (2 * M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2) := by ring
      have hsq : (1 : ℝ) / (s : ℝ) ^ 2 ≤ 4 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsR : ((n + 2 : ℕ) : ℝ) = (s : ℝ) + 1 := by dsimp [s]; push_cast; ring
        rw [hsR]
        have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
        nlinarith
      have hinv_le1 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n + 2 by omega))
      calc ((n + 2 : ℝ))⁻¹ * ‖∑ m ∈ Finset.Icc 1 s, ((compList m s).attach.map fun l =>
              mlEval ((mlApplyList (cSer P) (P m) l.1 (mem_compList.mp l.2).1).domDomCongr
                (finCongr (mem_compList.mp l.2).2.1))).sum‖
          ≤ 1 * ((2 * M * A / (R * B)) * (B ^ s / (s : ℝ) ^ 2)) :=
            mul_le_mul (by exact_mod_cast hinv_le1) (hsum_norm.trans hgeom) (norm_nonneg _) zero_le_one
        _ = (2 * M * A / (R * B)) * B ^ s * (1 / (s : ℝ) ^ 2) := by ring
        _ ≤ (2 * M * A / (R * B)) * B ^ s * (4 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (8 * M * A / (R * B)) * (B ^ s / ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ A * (B ^ s / ((n + 2 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpref (by positivity)
        _ = A * B ^ (n + 2 - 1) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
            rw [show n + 2 - 1 = s from rfl]; ring

/- Identify ODE solution with power series `cSer P` via Gronwall uniqueness -/

private lemma summable_compList_prod_bound {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j)
    (hb_sum : Summable (fun i : ℕ => b (i + 1))) {M R C : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hC : 0 ≤ C)
    (hSb : ∑' i : ℕ, b (i + 1) ≤ R / 2) :
    Summable (fun p : ℕ × ℕ => (M * R⁻¹ ^ p.1 * C) * ((compList p.1 p.2).map (fun l => (l.map b).prod)).sum) := by
  have hSb_nn : 0 ≤ ∑' i : ℕ, b (i + 1) := tsum_nonneg (fun i => hb_nn (i + 1))
  have houter : Summable (fun m : ℕ => (M * R⁻¹ ^ m * C) * (∑' i : ℕ, b (i + 1)) ^ m) := by
    have hgeo : Summable (fun m : ℕ => (M * C) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeo
    have h1 : R⁻¹ * ∑' i : ℕ, b (i + 1) ≤ 1 / 2 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hR]; linarith
    calc (M * R⁻¹ ^ m * C) * (∑' i : ℕ, b (i + 1)) ^ m
        = (M * C) * (R⁻¹ * ∑' i : ℕ, b (i + 1)) ^ m := by rw [mul_pow]; ring
      _ ≤ (M * C) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) (by positivity)
  refine (summable_prod_of_nonneg (fun p => by
    refine mul_nonneg (by positivity) (List.sum_nonneg fun _ hx => ?_)
    rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
    exact List.prod_nonneg fun _ hy => by rcases List.mem_map.mp hy with ⟨j, _, rfl⟩; exact hb_nn j)).mpr ?_
  refine ⟨fun m => (hasSum_compList_prod hb_nn hb_sum m).summable.mul_left (M * R⁻¹ ^ m * C), ?_⟩
  refine houter.congr fun m => ?_
  dsimp only
  rw [tsum_mul_left, (hasSum_compList_prod hb_nn hb_sum m).tsum_eq]

set_option maxHeartbeats 800000 in
theorem analyticAt_of_radial_ode {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [ProperSpace Z]
    {F : Z → (X →L[ℝ] Z)} {z_fn : X → Z} {r_v : ℝ}
    (hr_v : 0 < r_v) (hF_an : AnalyticAt ℝ F 0)
    (hz0 : z_fn 0 = 0) (hz_cont : ContinuousOn z_fn (ball 0 (2 * r_v)))
    (hode : ∀ v ∈ ball 0 r_v, ∀ t ∈ Ioo (-1.5 : ℝ) 1.5,
      HasDerivAt (fun s : ℝ => z_fn (s • v)) (F (z_fn (t • v)) v) t) :
    AnalyticAt ℝ z_fn 0 := by
  obtain ⟨P, r_P, hP⟩ := hF_an
  have hr_P_pos : 0 < r_P := hP.r_pos
  -- Extract R > 0 with (R : ℝ≥0∞) < r_P and M ≥ 1 with ‖P m‖ ≤ M * R⁻¹ ^ m
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ : ∃ R₀ : ℝ≥0, 0 < R₀ ∧ (R₀ : ℝ≥0∞) < r_P := by
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hr_P_pos with ⟨R₀, h1, h2⟩
    exact ⟨R₀, by exact_mod_cast h1, h2⟩
  set R : ℝ := (R₀ : ℝ) / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt_rP : (ENNReal.ofReal R) < r_P := by
    have : ENNReal.ofReal R < (R₀ : ℝ≥0∞) := by
      rw [show (R₀ : ℝ≥0∞) = ENNReal.ofReal (R₀ : ℝ) by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (R₀.coe_pos.mpr hR₀_pos)).mpr
        (by dsimp [R]; linarith [R₀.coe_pos.mpr hR₀_pos])
    exact this.trans hR₀_lt
  have hP_sum_R : Summable (fun m : ℕ => ‖P m‖ * R ^ m) := by
    let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
    have hlt_rad : (ENNReal.ofReal R) < P.radius := hR_lt_rP.trans_le hP.r_le
    have hlt_rad' : (Rnn : ℝ≥0∞) < P.radius := by
      rwa [ENNReal.ofReal_eq_coe_nnreal hR_pos.le] at hlt_rad
    exact P.summable_norm_mul_pow (r := Rnn) hlt_rad'
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ m : ℕ, ‖P m‖ * R ^ m ≤ M₀ := by
    have hbd := hP_sum_R.tendsto_atTop_zero.bddAbove_range
    obtain ⟨M₀, hM₀⟩ := hbd
    exact ⟨M₀, fun m => hM₀ ⟨m, rfl⟩⟩
  set M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hP_bd : ∀ m : ℕ, ‖P m‖ ≤ M * R⁻¹ ^ m := by
    intro m
    have h1 : ‖P m‖ * R ^ m ≤ M := (hM₀ m).trans (le_max_right _ _)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR_pos m)]
    exact h1
  -- Also get a Lipschitz constant K_F for F on closedBall 0 (R / 2)
  have hF_c1 : ContDiffOn ℝ 1 F (ball 0 R) := by
    have h1 : AnalyticOnNhd ℝ F (Metric.eball (0 : Z) r_P) := hP.analyticOnNhd
    have hsub : ball (0 : Z) R ⊆ Metric.eball (0 : Z) r_P := by
      intro z hz
      rw [Metric.mem_eball, edist_dist]
      have hz' := Metric.mem_ball.mp hz
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos |>.mpr hz').trans hR_lt_rP
    exact ((h1.mono hsub).contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Z) (R / 2)).exists_bound_of_continuousOn
    ((hF_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
      (Metric.closedBall_subset_ball (by linarith)))
  set K_F : ℝ≥0 := ⟨max 0 K₀, le_max_left _ _⟩
  have hF_lip : LipschitzOnWith K_F F (closedBall (0 : Z) (R / 2)) := by
    refine (convex_closedBall (0 : Z) (R / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hF_c1.differentiableOn (by decide) z (Metric.closedBall_subset_ball (by linarith) hz)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hz))) ?_
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hK₀ z hz).trans (le_max_right _ _)
  -- Set up c = cSer P and its convergence radius
  set A : ℝ := M
  set B : ℝ := 64 * (M + 1) * (A + 1) / R
  have hB_pos : 0 < B := by positivity
  have hc_bd : ∀ k : ℕ, 1 ≤ k → ‖cSer P k‖ ≤ A * B ^ (k - 1) / (k : ℝ) ^ 2 :=
    norm_cSer_le P hM1 hR_pos hP_bd
  -- Pick r_g small enough so both z_fn(t•v) and g(t, v) stay in closedBall 0 (R / 2) for t ∈ [-1.2, 1.2]
  have hz_small : ∀ᶠ v in 𝓝 (0 : X), z_fn v ∈ closedBall (0 : Z) (R / 2) :=
    (hz_cont.continuousAt (Metric.ball_mem_nhds 0 (by positivity))).eventually
      (by rw [hz0]; exact Metric.closedBall_mem_nhds 0 (by positivity))
  obtain ⟨r_z, hr_z, hbr_z⟩ := Metric.mem_nhds_iff.mp hz_small
  set r_g : ℝ := min (r_v / 2) (min (r_z / 2) (min (1 / (8 * B)) (R / (16 * A))))
  have hr_g : 0 < r_g := by positivity
  have hrg_rv : r_g < r_v := by have := min_le_left (r_v / 2) (min (r_z / 2) (min (1 / (8 * B)) (R / (16 * A)))); linarith
  have hrg_rz : 1.5 * r_g < r_z := by
    have : r_g ≤ r_z / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have hrg_B : 1.5 * r_g * B ≤ 1 / 4 := by
    have : r_g ≤ 1 / (8 * B) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : r_g * B ≤ 1 / 8 := by rw [le_div_iff₀ (by positivity)] at this; linarith
    linarith
  have hrg_A : 4 * A * (1.5 * r_g) ≤ R / 2 := by
    have : r_g ≤ R / (16 * A) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : 16 * A * r_g ≤ R := by rw [le_div_iff₀ (by positivity)] at this; linarith
    linarith
  -- Show z_fn v = ∑' k, cSer P k (fun _ => v) for every v ∈ ball 0 r_g
  have hmain_eq : ∀ v ∈ ball 0 r_g, HasSum (fun k => cSer P k (fun _ => v)) (z_fn v) := by
    intro v hv
    have hv_norm : ‖v‖ < r_g := by simpa [Metric.mem_ball, dist_zero_right] using hv
    let g : ℝ → Z := fun t => ∑' k : ℕ, (t ^ k) • cSer P k (fun _ => v)
    let u : ℕ → ℝ := fun k => if k = 0 then 0 else (A / B) * (1 / 4 : ℝ) ^ k * 2
    -- Wait: uniform bound on derivative term ‖k * t^(k-1) • c_k(v)‖ for |t| < 1.5
    have hterm_bd : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, |t| ≤ 1.5 →
        ‖(t ^ k) • cSer P k (fun _ => v)‖ ≤ A * (1.5 * r_g) * (1 / 4 : ℝ) ^ (k - 1) ∧
        ‖((k : ℝ) * t ^ (k - 1)) • cSer P k (fun _ => v)‖ ≤ A * r_g * (1 / 4 : ℝ) ^ (k - 1) := by
      intro k hk t ht
      have hcv : ‖cSer P k (fun _ => v)‖ ≤ (A * B ^ (k - 1) / (k : ℝ) ^ 2) * r_g ^ k := by
        calc ‖cSer P k (fun _ => v)‖
            ≤ ‖cSer P k‖ * ∏ _i : Fin k, ‖v‖ := (cSer P k).le_opNorm _
          _ = ‖cSer P k‖ * ‖v‖ ^ k := by simp
          _ ≤ (A * B ^ (k - 1) / (k : ℝ) ^ 2) * r_g ^ k :=
              mul_le_mul (hc_bd k hk) (pow_le_pow_left₀ (norm_nonneg v) hv_norm.le k) (by positivity) (by positivity)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow_rg : r_g ^ k = r_g * r_g ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hpow_t : |t| ^ k ≤ (1.5 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
      have hpow_t1 : |t| ^ (k - 1) ≤ (1.5 : ℝ) ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg t) ht (k - 1)
      have hprod_pow : (1.5 : ℝ) ^ (k - 1) * (B ^ (k - 1) * r_g ^ (k - 1)) ≤ (1 / 4 : ℝ) ^ (k - 1) := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) (k - 1)
      constructor
      · rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc |t| ^ k * ‖cSer P k (fun _ => v)‖
            ≤ (1.5 : ℝ) ^ k * ((A * B ^ (k - 1) / (k : ℝ) ^ 2) * r_g ^ k) :=
              mul_le_mul hpow_t hcv (norm_nonneg _) (by positivity)
          _ ≤ (1.5 : ℝ) ^ k * ((A * B ^ (k - 1) / 1) * r_g ^ k) := by
              gcongr; nlinarith
          _ = A * (1.5 * r_g) * ((1.5 : ℝ) ^ (k - 1) * (B ^ (k - 1) * r_g ^ (k - 1))) := by
              rw [hpow_rg, show (1.5 : ℝ) ^ k = 1.5 * (1.5 : ℝ) ^ (k - 1) by
                rw [← pow_succ', show k - 1 + 1 = k by omega]]; ring
          _ ≤ A * (1.5 * r_g) * (1 / 4 : ℝ) ^ (k - 1) :=
              mul_le_mul_of_nonneg_left hprod_pow (by positivity)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k), abs_pow]
        calc (k : ℝ) * |t| ^ (k - 1) * ‖cSer P k (fun _ => v)‖
            ≤ (k : ℝ) * (1.5 : ℝ) ^ (k - 1) * ((A * B ^ (k - 1) / (k : ℝ) ^ 2) * r_g ^ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_t1 (by positivity)) hcv (norm_nonneg _) (by positivity)
          _ = (1 / (k : ℝ)) * (A * r_g * ((1.5 : ℝ) ^ (k - 1) * (B ^ (k - 1) * r_g ^ (k - 1)))) := by
              rw [hpow_rg]; field_simp
          _ ≤ 1 * (A * r_g * (1 / 4 : ℝ) ^ (k - 1)) :=
              mul_le_mul ((div_le_one (by positivity)).mpr hk1)
                (mul_le_mul_of_nonneg_left hprod_pow (by positivity)) (by positivity) zero_le_one
          _ = A * r_g * (1 / 4 : ℝ) ^ (k - 1) := one_mul _
    -- Prove HasDerivAt g (F (g t) v) t for all t ∈ Ioo (-1.5) 1.5
    have hg_deriv : ∀ t ∈ Ioo (-1.5 : ℝ) 1.5, HasDerivAt g (F (g t) v) t := by
      intro t ht
      have ht_abs : |t| ≤ 1.5 := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
      let u_bd : ℕ → ℝ := fun k => if k = 0 then 0 else A * r_g * (1 / 4 : ℝ) ^ (k - 1)
      have hu_sum : Summable u_bd := by
        rw [← summable_nat_add_iff 1]
        have h1 : (fun i : ℕ => u_bd (i + 1)) = fun i => (A * r_g) * (1 / 4 : ℝ) ^ i := by
          ext i; simp [u_bd]
        rw [h1]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hg_hasDeriv : HasDerivAt g (∑' k : ℕ, ((k : ℝ) * t ^ (k - 1)) • cSer P k (fun _ => v)) t := by
        change HasDerivAt (fun s : ℝ => ∑' k : ℕ, (s ^ k) • cSer P k (fun _ => v))
          (∑' k : ℕ, ((k : ℝ) * t ^ (k - 1)) • cSer P k (fun _ => v)) t
        refine hasDerivAt_tsum_of_isPreconnected
          (g := fun k s => (s ^ k) • cSer P k (fun _ => v))
          (g' := fun k s => ((k : ℝ) * s ^ (k - 1)) • cSer P k (fun _ => v))
          (y₀ := (0 : ℝ))
          hu_sum isOpen_Ioo isPreconnected_Ioo ?_ ?_
          (show (0 : ℝ) ∈ Ioo (-1.5 : ℝ) 1.5 by norm_num) ?_ ht
        · intro k s _
          cases k with
          | zero => simp [cSer_zero]; exact hasDerivAt_const s (0 : Z)
          | succ k' =>
            simpa using (hasDerivAt_pow (k' + 1) s).smul_const (cSer P (k' + 1) (fun _ => v))
        · intro k s hs
          cases k with
          | zero => simp [cSer_zero, u_bd]
          | succ k' =>
            simpa [u_bd] using (hterm_bd (k' + 1) (Nat.succ_pos k') s (abs_lt.mpr ⟨hs.1, hs.2⟩).le).2
        · refine Summable.of_norm ?_
          have h0 : (fun k : ℕ => ‖((0 : ℝ) ^ k) • cSer P k (fun _ => v)‖) = fun _ => 0 := by
            ext k; cases k with
            | zero => simp [cSer_zero]
            | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
          rw [h0]; exact summable_zero
      -- Show g t ∈ closedBall 0 (R / 2) ⊆ ball 0 R
      have hsum_gt : Summable (fun i : ℕ => ‖cSer P (i + 1) (fun _ => v)‖ * |t| ^ (i + 1)) := by
        have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hgeom
        have := (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).1
        simpa [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm] using this
      have hgt_norm : ‖g t‖ ≤ R / 2 := by
        have hgt_eq : g t = ∑' i : ℕ, (t ^ (i + 1)) • cSer P (i + 1) (fun _ => v) := by
          have hs_all : Summable (fun k : ℕ => (t ^ k) • cSer P k (fun _ => v)) := by
            rw [← summable_nat_add_iff 1]
            exact Summable.of_norm (hsum_gt.congr fun i => by
              rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm])
          rw [show g t = ∑' k : ℕ, (t ^ k) • cSer P k (fun _ => v) from rfl, tsum_nat_zero_add hs_all]
          simp [cSer_zero]
        rw [hgt_eq]
        have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hle1 : ‖∑' i : ℕ, (t ^ (i + 1)) • cSer P (i + 1) (fun _ => v)‖ ≤
            ∑' i : ℕ, A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i := by
          calc _ ≤ ∑' i : ℕ, ‖(t ^ (i + 1)) • cSer P (i + 1) (fun _ => v)‖ :=
                norm_tsum_le_tsum_norm (hsum_gt.congr fun i => by
                  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm])
            _ ≤ ∑' i : ℕ, A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i :=
                Summable.tsum_le_tsum (fun i => (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).1)
                  (hsum_gt.congr fun i => by rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]) hgeom
        have hgeval : ∑' i : ℕ, A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i = A * (1.5 * r_g) * (4 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        rw [hgeval] at hle1
        nlinarith
      -- Show F (g t) v = ∑' k, (k * t^(k-1)) • c_k(v) via P-expansion and compList Cauchy product
      have hF_eq_deriv : F (g t) v = ∑' k : ℕ, ((k : ℝ) * t ^ (k - 1)) • cSer P k (fun _ => v) := by
        have hgt_eball : g t ∈ Metric.eball (0 : Z) r_P := by
          rw [Metric.mem_eball, edist_dist, dist_zero_right]
          exact (ENNReal.ofReal_lt_ofReal_iff hR_pos |>.mpr (by linarith)).trans hR_lt_rP
        have hF_hasSum : HasSum (fun m : ℕ => P m (fun _ => g t) v) (F (g t) v) := by
          have h1 := hP.hasSum (by simpa using hgt_eball)
          have h1' : HasSum (fun m : ℕ => P m (fun _ => g t)) (F (g t)) := by
            rwa [show (0 : Z) + g t = g t from zero_add _] at h1
          exact (ContinuousLinearMap.apply ℝ (Z) v).hasSum h1'
        have hgt_shift : g t = ∑' i : ℕ, (t ^ (i + 1)) • cSer P (i + 1) (fun _ => v) := by
          have hs_all : Summable (fun k : ℕ => (t ^ k) • cSer P k (fun _ => v)) := by
            rw [← summable_nat_add_iff 1]
            exact Summable.of_norm (hsum_gt.congr fun i => by
              rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm])
          rw [show g t = ∑' k : ℕ, (t ^ k) • cSer P k (fun _ => v) from rfl, tsum_nat_zero_add hs_all]
          simp [cSer_zero]
        have hinner : ∀ m : ℕ, HasSum
            (fun k : ℕ => (t ^ k) • (sumEvalList (P m) (fun j => cSer P j (fun _ => v)) k v))
            (P m (fun _ => g t) v) := by
          intro m
          have h1 := hasSum_sumEvalList (a := fun j => cSer P j (fun _ => v)) hsum_gt (P m)
          rw [← hgt_shift] at h1
          have h2 := (ContinuousLinearMap.apply ℝ (Z) v).hasSum h1
          simpa using h2
        -- Double summability over (m, k)
        let term : ℕ × ℕ → Z := fun p =>
          (t ^ p.2) • (sumEvalList (P p.1) (fun j => cSer P j (fun _ => v)) p.2 v)
        have hdouble : Summable term := by
          refine Summable.of_norm ?_
          let b : ℕ → ℝ := fun j => ‖cSer P j (fun _ => v)‖ * |t| ^ j
          have hb_nn : ∀ j, 0 ≤ b j := fun j => by positivity
          have hS_b_le : ∑' i : ℕ, b (i + 1) ≤ R / 2 := by
            have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            have hle1 : ∑' i : ℕ, b (i + 1) ≤ ∑' i : ℕ, A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i :=
              Summable.tsum_le_tsum (fun i => by
                have := (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).1
                simpa [b, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm] using this) hsum_gt hgeom
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle1
            nlinarith
          have hbound_prod : Summable (fun p : ℕ × ℕ =>
              (M * R⁻¹ ^ p.1 * ‖v‖) * ((compList p.1 p.2).map (fun l => (l.map b).prod)).sum) :=
            summable_compList_prod_bound hb_nn hsum_gt (by positivity) hR_pos (norm_nonneg v) hS_b_le
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hbound_prod
          have h1 : ‖term p‖ ≤ |t| ^ p.2 * (‖sumEvalList (P p.1) (fun j => cSer P j (fun _ => v)) p.2‖ * ‖v‖) := by
            simp only [term, norm_smul, Real.norm_eq_abs, abs_pow]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
          have h2 := norm_sumEvalList_le (P p.1) (fun j => cSer P j (fun _ => v)) p.2
          have hprod_eq : |t| ^ p.2 * ((compList p.1 p.2).map (fun l => (l.map (fun j => ‖cSer P j (fun _ => v)‖)).prod)).sum =
              ((compList p.1 p.2).map (fun l => (l.map b).prod)).sum := by
            rw [← list_sum_map_mul_left]
            congr 1; apply List.map_congr_left; intro l hl
            have hsum_l : l.sum = p.2 := (mem_compList.mp hl).2.1
            rw [← hsum_l]; clear hsum_l hl
            induction l with
            | nil => simp
            | cons j ls ih => simp only [List.sum_cons, List.map_cons, List.prod_cons, pow_add, b]; rw [mul_assoc, ← ih]; ring
          calc ‖term p‖
              ≤ |t| ^ p.2 * ((‖P p.1‖ * ((compList p.1 p.2).map (fun l => (l.map (fun j => ‖cSer P j (fun _ => v)‖)).prod)).sum) * ‖v‖) :=
                h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)) (by positivity))
            _ ≤ |t| ^ p.2 * (((M * R⁻¹ ^ p.1) * ((compList p.1 p.2).map (fun l => (l.map (fun j => ‖cSer P j (fun _ => v)‖)).prod)).sum) * ‖v‖) := by
                have hnn : 0 ≤ ((compList p.1 p.2).map (fun l => (l.map (fun j => ‖cSer P j (fun _ => v)‖)).prod)).sum :=
                  List.sum_nonneg fun _ hx => by
                    rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
                    exact List.prod_nonneg fun _ hy => by rcases List.mem_map.mp hy with ⟨j, _, rfl⟩; exact norm_nonneg _
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP_bd p.1) hnn) (norm_nonneg v)) (by positivity)
            _ = (M * R⁻¹ ^ p.1 * ‖v‖) * (|t| ^ p.2 * ((compList p.1 p.2).map (fun l => (l.map (fun j => ‖cSer P j (fun _ => v)‖)).prod)).sum) := by ring
            _ = (M * R⁻¹ ^ p.1 * ‖v‖) * ((compList p.1 p.2).map (fun l => (l.map b).prod)).sum := by rw [hprod_eq]
        -- Swap double sum via Summable.tsum_comm
        have hswap : ∑' m : ℕ, ∑' k : ℕ, term (m, k) = ∑' k : ℕ, ∑' m : ℕ, term (m, k) :=
          (Summable.tsum_comm (f := fun m k => term (m, k)) hdouble).symm
        have hLHS : F (g t) v = ∑' m : ℕ, ∑' k : ℕ, term (m, k) := by
          rw [← hF_hasSum.tsum_eq]
          congr 1; funext m; exact (hinner m).tsum_eq.symm
        rw [hLHS, hswap]
        -- Reindex RHS from k to k + 1 (k = 0 term is 0)
        have hderiv_sum : Summable (fun k : ℕ => ((k : ℝ) * t ^ (k - 1)) • cSer P k (fun _ => v)) := by
          rw [← summable_nat_add_iff 1]
          exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun i => (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).2)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))
        rw [tsum_nat_zero_add hderiv_sum]
        simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add]
        congr 1; funext k
        cases k with
        | zero =>
          rw [tsum_eq_single 0]
          · simp [term, sumEvalList, compList, evalList, cSer_one_diag]
          · intro m hm
            simp [term, sumEvalList_eq_zero_of_nil _ _ _ (compList_zero_of_pos (Nat.pos_of_ne_zero hm))]
        | succ k' =>
          rw [tsum_eq_sum (s := Finset.Icc 1 (k' + 1))]
          · dsimp only [term]
            rw [← Finset.smul_sum, ← cSer_succ_succ_diag P k' v, smul_smul]
            congr 1; push_cast; ring
          · intro m hm
            simp only [Finset.mem_Icc, not_and_or, not_le] at hm
            rcases hm with hm0 | hmbig
            · have hm_eq : m = 0 := by omega
              subst hm_eq
              have hnil : compList 0 (k' + 1) = [] := by unfold compList; simp
              simp [term, sumEvalList_eq_zero_of_nil _ _ _ hnil]
            · have hempty : compList m (k' + 1) = [] := by
                rw [List.eq_nil_iff_forall_not_mem]
                intro l hl
                have hlen := (mem_compList.mp hl).1
                have hsuml := (mem_compList.mp hl).2.1
                have hposl := (mem_compList.mp hl).2.2
                have hge : l.length ≤ l.sum := by
                  clear hlen hsuml hl
                  induction l with
                  | nil => simp
                  | cons a t iht =>
                    have ha := hposl a (List.mem_cons_self ..)
                    have ht := iht (fun r hr => hposl r (List.mem_cons_of_mem _ hr))
                    simp; omega
                omega
              simp [term, sumEvalList_eq_zero_of_nil _ _ _ hempty]
      rwa [← hF_eq_deriv] at hg_hasDeriv
    -- Apply Gronwall uniqueness ODE_solution_unique_of_mem_Icc on [-0.5, 1.1]
    have hgt_in : ∀ t ∈ Ioo (-0.5 : ℝ) 1.1, g t ∈ closedBall (0 : Z) (R / 2) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      have ht_abs : |t| ≤ 1.5 := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hsum_gt : Summable (fun i : ℕ => ‖cSer P (i + 1) (fun _ => v)‖ * |t| ^ (i + 1)) := by
        have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hgeom
        have := (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).1
        simpa [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm] using this
      have hgt_eq : g t = ∑' i : ℕ, (t ^ (i + 1)) • cSer P (i + 1) (fun _ => v) := by
        have hs_all : Summable (fun k : ℕ => (t ^ k) • cSer P k (fun _ => v)) := by
          rw [← summable_nat_add_iff 1]
          exact Summable.of_norm (hsum_gt.congr fun i => by
            rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm])
        rw [show g t = ∑' k : ℕ, (t ^ k) • cSer P k (fun _ => v) from rfl, tsum_nat_zero_add hs_all]
        simp [cSer_zero]
      rw [hgt_eq]
      have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle1 : ‖∑' i : ℕ, (t ^ (i + 1)) • cSer P (i + 1) (fun _ => v)‖ ≤
          ∑' i : ℕ, A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i :=
        (norm_tsum_le_tsum_norm (hsum_gt.congr fun i => by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm])).trans
          (Summable.tsum_le_tsum (fun i => (hterm_bd (i + 1) (Nat.succ_pos i) t ht_abs).1)
            (hsum_gt.congr fun i => by rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]) hgeom)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle1
      nlinarith
    have hv_lip : ∀ t ∈ Ioo (-0.5 : ℝ) 1.1,
        LipschitzOnWith (K_F * ‖v‖₊) (fun z => F z v) (closedBall (0 : Z) (R / 2)) := by
      intro _ _ z₁ hz₁ z₂ hz₂
      have h1 := hF_lip hz₁ hz₂
      rw [edist_dist, edist_dist] at h1 ⊢
      rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
      have h2 : ‖(F z₁ - F z₂) v‖ ≤ ‖F z₁ - F z₂‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      have h1' : dist (F z₁) (F z₂) ≤ (K_F : ℝ) * dist z₁ z₂ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K_F)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K_F) dist_nonneg)).mp h1
      rw [dist_eq_norm] at h1'
      have h3 : ‖(F z₁ - F z₂) v‖ ≤ ((K_F * ‖v‖₊ : ℝ≥0) : ℝ) * dist z₁ z₂ := by
        push_cast; rw [mul_right_comm]; exact h2.trans (mul_le_mul_of_nonneg_right h1' (norm_nonneg v))
      calc ENNReal.ofReal ‖(F z₁ - F z₂) v‖
          ≤ ENNReal.ofReal (((K_F * ‖v‖₊ : ℝ≥0) : ℝ) * dist z₁ z₂) := ENNReal.ofReal_le_ofReal h3
        _ = ((K_F * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖z₁ - z₂‖ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, dist_eq_norm]
    have huniq := ODE_solution_unique_of_mem_Icc
      (a := -0.5) (b := 1.1) (t₀ := 0) (K := K_F * ‖v‖₊)
      (v := fun _ z => F z v) (s := fun _ => closedBall 0 (R / 2))
      (f := fun s => z_fn (s • v)) (g := g)
      hv_lip (by norm_num)
      (by
        refine hz_cont.comp (continuousOn_id.smul continuousOn_const) (fun t ht => ?_)
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have ht_abs : |t| ≤ 1.1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith)
      (fun t ht => hode v (Metric.ball_subset_ball hrg_rv.le hv) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        apply hbr_z
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have ht_abs : |t| ≤ 1.5 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith)
      (by
        intro t ht
        exact (hg_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht => hg_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hgt_in
      (by
        simp only [zero_smul, hz0, g]
        symm
        have hzero : (fun k : ℕ => ((0 : ℝ) ^ k) • cSer P k (fun _ => v)) = fun _ => 0 := by
          funext k; cases k with
          | zero => simp [cSer_zero]
          | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
        rw [hzero, tsum_zero])
    have h1eq := huniq (by norm_num : (1 : ℝ) ∈ Icc (-0.5 : ℝ) 1.1)
    simp only [one_smul, g, one_pow, one_smul] at h1eq
    rw [h1eq]
    refine Summable.hasSum (Summable.of_norm ?_)
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun i : ℕ => A * (1.5 * r_g) * (1 / 4 : ℝ) ^ i) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
    have := (hterm_bd (i + 1) (Nat.succ_pos i) 1 (by norm_num)).1
    simpa using this
  -- Assemble HasFPowerSeriesOnBall z_fn (cSer P) 0 (ENNReal.ofReal r_g)
  have hrad : ENNReal.ofReal r_g ≤ (cSer P).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr_g.le]
    refine FormalMultilinearSeries.le_radius_of_bound (cSer P) (r := ⟨r_g, hr_g.le⟩) (A * r_g) (fun k => ?_)
    cases k with
    | zero => simp [cSer_zero]; positivity
    | succ k' =>
      have hk := hc_bd (k' + 1) (Nat.succ_pos k')
      have hpow : r_g ^ (k' + 1) = r_g * r_g ^ k' := pow_succ' r_g k'
      have hrgB : B * r_g ≤ 1 := by linarith
      have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
        nlinarith
      have hdiv : A * B ^ k' / ((k' + 1 : ℕ) : ℝ) ^ 2 ≤ A * B ^ k' / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
      calc ‖cSer P (k' + 1)‖ * r_g ^ (k' + 1)
          ≤ (A * B ^ k' / ((k' + 1 : ℕ) : ℝ) ^ 2) * (r_g * r_g ^ k') := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hk (by positivity)
        _ ≤ (A * B ^ k' / 1) * (r_g * r_g ^ k') :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (A * r_g) * (B * r_g) ^ k' := by rw [mul_pow]; ring
        _ ≤ (A * r_g) * 1 ^ k' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrgB k') (by positivity)
        _ = A * r_g := by simp
  have hfps : HasFPowerSeriesOnBall z_fn (cSer P) 0 (ENNReal.ofReal r_g) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr hr_g
      hasSum := fun {y} hy => by
        have hy_ball : y ∈ ball 0 r_g := by
          rw [Metric.mem_eball, edist_dist] at hy
          rw [Metric.mem_ball]
          exact (ENNReal.ofReal_lt_ofReal_iff hr_g).mp hy
        simpa using hmain_eq y hy_ball }
  exact hfps.analyticAt


end OMAH5Ode

open Filter Set Topology Metric MeasureTheory

namespace OMAH5B

section generic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- rescaled copy of `f` -/
noncomputable def resc (f : V → W) (n : ℕ) (x : V) : W := ((2:ℝ) ^ n) • f (((2:ℝ) ^ n)⁻¹ • x)

lemma resc_stab (f : V → W) {ε : ℝ}
    (hadd : ∀ u v, u ∈ ball (0:V) ε → v ∈ ball (0:V) ε → u + v ∈ ball (0:V) ε →
      f (u + v) = f u + f v)
    (x : V) (m : ℕ) (hm : ‖x‖ < 2 ^ m * ε) : ∀ n, m ≤ n → resc f n x = resc f m x := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    have h2n : (0:ℝ) < 2 ^ n := by positivity
    have hy : ‖((2:ℝ) ^ (n+1))⁻¹ • x‖ < ε := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_lt_iff₀ (by positivity)]
      have : (2:ℝ) ^ m ≤ 2 ^ (n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hε : 0 < ε := by
        by_contra h; push Not at h
        have : 2 ^ m * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        linarith [norm_nonneg x]
      nlinarith
    have hy2 : ‖((2:ℝ) ^ n)⁻¹ • x‖ < ε := by
      have : ((2:ℝ) ^ n)⁻¹ • x = (2:ℝ) • (((2:ℝ) ^ (n+1))⁻¹ • x) := by
        rw [smul_smul, pow_succ]; congr 1; field_simp
      rw [this, norm_smul, Real.norm_two]
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two] at hy ⊢
      have := hy
      rw [pow_succ] at this
      have h' : ‖x‖ < 2 ^ m * ε := hm
      have : (2:ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hmn
      rw [inv_mul_lt_iff₀ (by positivity)] at hy
      rw [pow_succ] at hy
      calc 2 * (((2:ℝ) ^ (n + 1))⁻¹ * ‖x‖) = ((2:ℝ) ^ n)⁻¹ * ‖x‖ := by
            rw [pow_succ]; field_simp
        _ < ε := by rw [inv_mul_lt_iff₀ (by positivity)]; nlinarith
    have key := hadd (((2:ℝ) ^ (n+1))⁻¹ • x) (((2:ℝ) ^ (n+1))⁻¹ • x)
      (mem_ball_zero_iff.2 hy) (mem_ball_zero_iff.2 hy)
    have e2 : ((2:ℝ) ^ (n+1))⁻¹ • x + ((2:ℝ) ^ (n+1))⁻¹ • x = ((2:ℝ) ^ n)⁻¹ • x := by
      rw [← two_smul ℝ, smul_smul, pow_succ]; congr 1; field_simp
    rw [e2] at key
    have key' := key (mem_ball_zero_iff.2 hy2)
    simp only [resc]
    rw [key', ← two_smul ℝ (f _), smul_smul, pow_succ]

/-- Lemma L: a continuous locally additive map on a ball is the restriction of a continuous
linear map. -/
lemma exists_clm_of_local_additive (f : V → W) {ε : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn f (ball (0:V) ε))
    (hadd : ∀ u v, u ∈ ball (0:V) ε → v ∈ ball (0:V) ε → u + v ∈ ball (0:V) ε →
      f (u + v) = f u + f v) :
    ∃ A : V →L[ℝ] W, ∀ x ∈ ball (0:V) ε, f x = A x := by
  classical
  have hexr : ∀ t : ℝ, ∃ n : ℕ, t < 2 ^ n * ε := fun t => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / ε) (by norm_num : (1:ℝ) < 2)
    exact ⟨n, by rwa [div_lt_iff₀ hε] at hn⟩
  have hex : ∀ x : V, ∃ n : ℕ, ‖x‖ < 2 ^ n * ε := fun x => hexr ‖x‖
  let N : V → ℕ := fun x => Classical.choose (hex x)
  have hN : ∀ x, ‖x‖ < 2 ^ N x * ε := fun x => Classical.choose_spec (hex x)
  let F : V → W := fun x => resc f (N x) x
  have hF : ∀ x n, ‖x‖ < 2 ^ n * ε → F x = resc f n x := by
    intro x n hn
    show resc f (N x) x = resc f n x
    rw [← resc_stab f hadd x (N x) (hN x) (max (N x) n) (le_max_left _ _),
      ← resc_stab f hadd x n hn (max (N x) n) (le_max_right _ _)]
  have hsc : ∀ (n : ℕ) (x : V), ‖x‖ < 2 ^ n * ε → ((2:ℝ) ^ n)⁻¹ • x ∈ ball (0:V) ε := by
    intro n x hx
    rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_pow, Real.norm_two,
      inv_mul_lt_iff₀ (by positivity)]
    exact hx
  have hFadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    obtain ⟨n, hn⟩ := hexr (‖x‖ + ‖y‖ + ‖x + y‖)
    have h1 : ‖x‖ < 2 ^ n * ε := by linarith [norm_nonneg y, norm_nonneg (x+y)]
    have h2 : ‖y‖ < 2 ^ n * ε := by linarith [norm_nonneg x, norm_nonneg (x+y)]
    have h3 : ‖x + y‖ < 2 ^ n * ε := by linarith [norm_nonneg x, norm_nonneg y]
    rw [hF _ n h3, hF _ n h1, hF _ n h2]
    simp only [resc]
    rw [smul_add, hadd _ _ (hsc n x h1) (hsc n y h2) (by rw [← smul_add]; exact hsc n _ h3),
      smul_add]
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x0
    obtain ⟨n, hn⟩ := hexr (‖x0‖ + 1)
    have hev : ∀ᶠ x in 𝓝 x0, F x = resc f n x := by
      filter_upwards [ball_mem_nhds x0 one_pos] with x hx
      apply hF
      have : ‖x‖ ≤ ‖x0‖ + ‖x - x0‖ := by
        calc ‖x‖ = ‖x0 + (x - x0)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
    show ContinuousAt (fun x => ((2:ℝ) ^ n) • f (((2:ℝ) ^ n)⁻¹ • x)) x0
    refine ContinuousAt.const_smul ?_ _
    have hin : ((2:ℝ) ^ n)⁻¹ • x0 ∈ ball (0:V) ε := hsc n x0 (by linarith)
    exact (hcont.continuousAt (isOpen_ball.mem_nhds hin)).comp
      (continuous_const_smul _).continuousAt
  have hF0 : F 0 = 0 := by
    have h := hFadd 0 0; rw [add_zero] at h
    exact add_eq_left.mp h.symm
  let Fh : V →+ W := { toFun := F, map_zero' := hF0, map_add' := hFadd }
  refine ⟨Fh.toRealLinearMap hFcont, fun x hx => ?_⟩
  show f x = F x
  rw [hF x 0 (by simpa using hx)]
  simp [resc]

/-- continuous linear maps that agree near `0` are equal -/
lemma clm_eq_of_eventually {A B : V →L[ℝ] W} (h : ∀ᶠ v in 𝓝 (0:V), A v = B v) : A = B := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  ext y
  by_cases hy : y = 0
  · simp [hy]
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  set t : ℝ := ε / (2 * ‖y‖)
  have ht : 0 < t := by positivity
  have hmem : t • y ∈ ball (0:V) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    simp only [t]; field_simp; nlinarith
  have := hball _ hmem
  rw [map_smul, map_smul] at this
  exact smul_right_injective W ht.ne' this

/-- a function continuous on an open set and zero on another open set covering the space -/
lemma continuous_of_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y]
    {f : X → Y} {U O : Set X} (hU : IsOpen U) (hO : IsOpen O) (hcov : U ∪ O = univ)
    (hf : ContinuousOn f U) (h0 : ∀ x ∈ O, f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : x ∈ U ∪ O := hcov ▸ mem_univ x
  rcases hx with hx | hx
  · exact hf.continuousAt (hU.mem_nhds hx)
  · refine (continuousAt_const (y := (0:Y))).congr ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    exact (h0 y hy).symm

end generic

end OMAH5B

open Filter Set Topology Metric MeasureTheory

namespace OMAH5B

section integrals

variable {P Y E' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- smoothness of `p ↦ ∫ k p y • f y` (a convolution with parameter evaluated at `0`) -/
lemma contDiffOn_integral_kernel_smul {n : ℕ∞} (f : Y → E') (hf : LocallyIntegrable f μ)
    (k : P → Y → ℝ) {U : Set P} {K : Set Y} (hU : IsOpen U) (hK : IsCompact K)
    (hk0 : ∀ p y, p ∈ U → y ∉ K → k p y = 0)
    (hk : ContDiffOn ℝ n (fun q : P × Y => k q.1 q.2) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ y, k p y • f y ∂μ) U := by
  let L : E' →L[ℝ] ℝ →L[ℝ] E' := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let g : P → Y → ℝ := fun p x => k p (-x)
  have hgs : ∀ p x, p ∈ U → x ∉ -K → g p x = 0 := by
    intro p x hp hx
    apply hk0 p (-x) hp
    simpa [Set.mem_neg] using hx
  have hg : ContDiffOn ℝ n (fun q : P × Y => g q.1 q.2) (U ×ˢ univ) := by
    have h1 : ContDiff ℝ n (fun q : P × Y => (q.1, -q.2)) := contDiff_fst.prodMk contDiff_snd.neg
    refine hk.comp h1.contDiffOn ?_
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hconv := contDiffOn_convolution_right_with_param (μ := μ) L hU hK.neg hgs hf hg
  have h2 : ContDiff ℝ n (fun p : P => (p, (0 : Y))) := contDiff_id.prodMk contDiff_const
  have h3 := hconv.comp h2.contDiffOn (fun p hp => ⟨hp, mem_univ _⟩)
  refine h3.congr ?_
  intro p _
  simp only [Function.comp_apply, convolution_def, L, g, zero_sub, neg_neg]
  rfl

/-- smoothness of `p ↦ ∫ G p y` for a jointly smooth compactly supported integrand -/
lemma contDiffOn_integral_param {n : ℕ∞} (G : P → Y → E') {U : Set P} {K : Set Y}
    (hU : IsOpen U) (hK : IsCompact K) (hG0 : ∀ p y, p ∈ U → y ∉ K → G p y = 0)
    (hG : ContDiffOn ℝ n (fun q : P × Y => G q.1 q.2) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ y, G p y ∂μ) U := by
  let L : ℝ →L[ℝ] E' →L[ℝ] E' := ContinuousLinearMap.lsmul ℝ ℝ
  let g : P → Y → E' := fun p x => G p (-x)
  have hgs : ∀ p x, p ∈ U → x ∉ -K → g p x = 0 := by
    intro p x hp hx
    apply hG0 p (-x) hp
    simpa [Set.mem_neg] using hx
  have hg : ContDiffOn ℝ n (fun q : P × Y => g q.1 q.2) (U ×ˢ univ) := by
    have h1 : ContDiff ℝ n (fun q : P × Y => (q.1, -q.2)) := contDiff_fst.prodMk contDiff_snd.neg
    refine hG.comp h1.contDiffOn ?_
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hf : LocallyIntegrable (fun _ : Y => (1:ℝ)) μ := locallyIntegrable_const 1
  have hconv := contDiffOn_convolution_right_with_param (μ := μ) L hU hK.neg hgs hf hg
  have h2 : ContDiff ℝ n (fun p : P => (p, (0 : Y))) := contDiff_id.prodMk contDiff_const
  have h3 := hconv.comp h2.contDiffOn (fun p hp => ⟨hp, mem_univ _⟩)
  refine h3.congr ?_
  intro p _
  simp only [Function.comp_apply, convolution_def, L, g, zero_sub, neg_neg,
    ContinuousLinearMap.lsmul_apply, one_smul]

end integrals

section cv

variable {d : ℕ}

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- the change of variables kernel -/
noncomputable def cvK (S : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ρb : (EuclideanSpace ℝ (Fin d)) → ℝ) (R : ℝ) (p y : (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (ball (0:(EuclideanSpace ℝ (Fin d))) R).indicator (fun y => (fderiv ℝ (S p) y).det * ρb (S p y)) y

lemma cvK_eq_zero (S T : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ρb : (EuclideanSpace ℝ (Fin d)) → ℝ) {s0 R δ : ℝ}
    (hsupp : ∀ w, ρb w ≠ 0 → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ)
    (hTS : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, S p y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ → T p (S p y) = y)
    (hT : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ, T p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R/2))
    (p : (EuclideanSpace ℝ (Fin d))) (hp : p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0) (y : (EuclideanSpace ℝ (Fin d))) (hy : y ∉ ball (0:(EuclideanSpace ℝ (Fin d))) (R/2)) : cvK S ρb R p y = 0 := by
  unfold cvK
  by_cases hyR : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R
  · rw [indicator_of_mem hyR]
    by_cases h : ρb (S p y) = 0
    · rw [h, mul_zero]
    · exfalso
      have hS := hsupp _ h
      have := hT p hp _ hS
      rw [hTS p hp y hyR hS] at this
      exact hy this
  · rw [indicator_of_notMem hyR]

lemma cvK_formula (S T : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ρb : (EuclideanSpace ℝ (Fin d)) → ℝ) {s0 R δ : ℝ}
    (hsupp : ∀ w, ρb w ≠ 0 → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ)
    (hS : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, DifferentiableAt ℝ (S p) y)
    (hdet : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, 0 < (fderiv ℝ (S p) y).det)
    (hST : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ, T p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R/2) ∧ S p (T p w) = w)
    (hTS : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, S p y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ → T p (S p y) = y)
    (hinj : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, InjOn (S p) (ball (0:(EuclideanSpace ℝ (Fin d))) R))
    (hR : 0 < R)
    (F : (EuclideanSpace ℝ (Fin d)) → E') (p : (EuclideanSpace ℝ (Fin d))) (hp : p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0) :
    ∫ w, ρb w • F (T p w) = ∫ y, cvK S ρb R p y • F y := by
  have himg := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (s := ball (0:(EuclideanSpace ℝ (Fin d))) R) (f := S p) (f' := fun y => fderiv ℝ (S p) y) measurableSet_ball
    (fun y hy => (hS p hp y hy).hasFDerivAt.hasFDerivWithinAt) (hinj p hp)
    (fun w => ρb w • F (T p w))
  have hL : ∫ w in S p '' ball (0:(EuclideanSpace ℝ (Fin d))) R, ρb w • F (T p w) = ∫ w, ρb w • F (T p w) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    by_cases h : ρb w = 0
    · rw [h, zero_smul]
    · exfalso
      have hwδ := hsupp w h
      obtain ⟨h1, h2⟩ := hST p hp w hwδ
      apply hw
      refine ⟨T p w, ?_, h2⟩
      have : ball (0:(EuclideanSpace ℝ (Fin d))) (R/2) ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) R := ball_subset_ball (by linarith)
      exact this h1
  rw [← hL, himg]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0:(EuclideanSpace ℝ (Fin d))) R)
    (f := fun y => cvK S ρb R p y • F y)]
  · apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [cvK, indicator_of_mem hy]
    rw [abs_of_pos (hdet p hp y hy), smul_smul]
    by_cases h : ρb (S p y) = 0
    · simp [h]
    · rw [hTS p hp y hy (hsupp _ h)]
  · intro y hy
    simp [cvK, indicator_of_notMem hy]

lemma cvK_contDiffOn (S : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ρb : (EuclideanSpace ℝ (Fin d)) → ℝ) {s0 R : ℝ} {n : ℕ∞}
    (hK0 : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y, y ∉ ball (0:(EuclideanSpace ℝ (Fin d))) (R/2) → cvK S ρb R p y = 0)
    (hR : 0 < R)
    (hsm : ContDiffOn ℝ n (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (fderiv ℝ (S q.1) q.2).det * ρb (S q.1 q.2))
      (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) R)) :
    ContDiffOn ℝ n (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => cvK S ρb R q.1 q.2) (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨p, y⟩ ⟨hp, -⟩
  by_cases hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R
  · refine ⟨ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) R, isOpen_ball.prod isOpen_ball, ⟨hp, hy⟩, ?_⟩
    refine (hsm.mono inter_subset_right).congr ?_
    rintro ⟨p', y'⟩ ⟨-, hp', hy'⟩
    simp [cvK, indicator_of_mem hy']
  · refine ⟨ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ (closedBall (0:(EuclideanSpace ℝ (Fin d))) (R/2))ᶜ,
      isOpen_ball.prod isClosed_closedBall.isOpen_compl, ⟨hp, ?_⟩, ?_⟩
    · intro hc
      apply hy
      exact closedBall_subset_ball (by linarith) hc
    · refine (contDiffOn_const (c := (0:ℝ))).congr ?_
      rintro ⟨p', y'⟩ ⟨-, hp', hy'⟩
      apply hK0 p' hp' y'
      intro hb
      exact hy' (ball_subset_closedBall hb)

end cv

end OMAH5B
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff

namespace OMAH5B

/-- Smoothness of the determinant on `EuclideanSpace ℝ (Fin n)`; taken from the merged proof
`proofs/Hilbert5.hilbert_fifth_problem.R1.H3.lean` (credit: @yhay81). -/
lemma contDiff_det_euclidean (n : ℕ) :
    ContDiff ℝ ∞ (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T.det) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet : (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T.det) =
      fun T => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (T (b i)) (σ i) := by
    ext T
    change LinearMap.det (T.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap) (σ i) i = (T (b i)) (σ i)
    simp [LinearMap.toMatrix_apply, b]
  rw [hdet]
  refine ContDiff.sum (fun σ _ => ContDiff.mul contDiff_const (contDiff_prod (fun i _ => ?_)))
  have hlin : ContDiff ℝ ∞
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        (EuclideanSpace.proj (σ i)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (b i)) T) :=
    ContinuousLinearMap.contDiff _
  exact hlin

section stage1

variable {d : ℕ}

/-- a product `k y • h y` with `k` supported in a closed ball inside the ball where `h` is continuous -/
lemma continuous_cut {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : (EuclideanSpace ℝ (Fin d)) → ℝ} {h : (EuclideanSpace ℝ (Fin d)) → E'}
    {r ρ : ℝ} (hrρ : r < ρ) (hk : Continuous k) (hk0 : ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) r → k y = 0)
    (hh : ContinuousOn h (ball (0:(EuclideanSpace ℝ (Fin d))) ρ)) : Continuous (fun y => k y • h y) := by
  apply continuous_of_cover isOpen_ball (isClosed_closedBall (x := (0:(EuclideanSpace ℝ (Fin d)))) (ε := r)).isOpen_compl
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) r
    · exact Or.inl (closedBall_subset_ball hrρ hy)
    · exact Or.inr hy
  · exact hk.continuousOn.smul hh
  · intro y hy; simp [hk0 y hy]

lemma integrable_cut {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : (EuclideanSpace ℝ (Fin d)) → ℝ} {h : (EuclideanSpace ℝ (Fin d)) → E'}
    {r ρ : ℝ} (hrρ : r < ρ) (hk : Continuous k) (hk0 : ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) r → k y = 0)
    (hh : ContinuousOn h (ball (0:(EuclideanSpace ℝ (Fin d))) ρ)) : Integrable (fun y => k y • h y) := by
  refine (continuous_cut hrρ hk hk0 hh).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r) ?_
  intro y hy; simp [hk0 y hy]

/-- Fubini for the double kernels -/
lemma fubini_cut {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {a b : (EuclideanSpace ℝ (Fin d)) → ℝ} {c : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → E'} {r ρ : ℝ} (hrρ : r < ρ)
    (ha : Continuous a) (ha0 : ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) r → a y = 0)
    (hb : Continuous b) (hb0 : ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) r → b y = 0)
    (hc : ContinuousOn c (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ)) :
    ∫ w, a w • ∫ y, b y • c (w, y) =
      ∫ Y, (a Y.1 * b Y.2) • (closedBall (0:(EuclideanSpace ℝ (Fin d))) r ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) r).indicator c Y
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
  have hF : (fun Y : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (a Y.1 * b Y.2) • (closedBall (0:(EuclideanSpace ℝ (Fin d))) r ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) r).indicator c Y)
      = fun Y => (a Y.1 * b Y.2) • c Y := by
    funext Y
    by_cases hY : Y ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) r ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) r
    · rw [indicator_of_mem hY]
    · rw [indicator_of_notMem hY]
      simp only [mem_prod, not_and_or] at hY
      rcases hY with h | h
      · simp [ha0 _ h]
      · simp [hb0 _ h]
  rw [hF]
  have hcont : Continuous (fun Y : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (a Y.1 * b Y.2) • c Y) := by
    apply continuous_of_cover (isOpen_ball.prod isOpen_ball)
      ((isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).prod (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r)).isClosed.isOpen_compl
      (U := ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ)
    · refine eq_univ_of_forall fun Y => ?_
      by_cases hY : Y ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) r ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) r
      · exact Or.inl ⟨closedBall_subset_ball hrρ hY.1, closedBall_subset_ball hrρ hY.2⟩
      · exact Or.inr hY
    · exact ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).continuousOn.smul hc
    · intro Y hY
      simp only [mem_compl_iff, mem_prod, not_and_or] at hY
      rcases hY with h | h
      · simp [ha0 _ h]
      · simp [hb0 _ h]
  have hint : Integrable (fun Y : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (a Y.1 * b Y.2) • c Y) ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro ((isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).prod (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r)) ?_
    intro Y hY
    simp only [mem_prod, not_and_or] at hY
    rcases hY with h | h
    · simp [ha0 _ h]
    · simp [hb0 _ h]
  rw [integral_prod _ hint]
  congr 1
  funext w
  simp only [mul_smul]
  rw [integral_smul]

lemma locallyIntegrable_cut {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {c : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → E'} {r ρ : ℝ} (hrρ : r < ρ) (hc : ContinuousOn c (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ)) :
    LocallyIntegrable ((closedBall (0:(EuclideanSpace ℝ (Fin d))) r ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) r).indicator c)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
  apply Integrable.locallyIntegrable
  apply IntegrableOn.integrable_indicator _
    ((isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).prod (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r)).isClosed.measurableSet
  apply ContinuousOn.integrableOn_compact ((isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).prod (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r))
  apply hc.mono
  intro Y hY
  exact ⟨closedBall_subset_ball hrρ hY.1, closedBall_subset_ball hrρ hY.2⟩

end stage1

end OMAH5B
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff

namespace OMAH5B

section stage1main

variable {d : ℕ}

lemma neg_mem_ball0 {r : ℝ} {p : (EuclideanSpace ℝ (Fin d))} (hp : p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r) : -p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r := by
  simpa using hp

lemma small_of_cont (M : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ContinuousOn M (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (hM00 : M (0, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η ≤ ρ ∧ ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) η, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) η, M (x, y) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
  have hca : ContinuousAt M (0, 0) :=
    hM.continuousAt (prod_mem_nhds (ball_mem_nhds 0 hρ) (ball_mem_nhds 0 hρ))
  have h := hca.preimage_mem_nhds (ball_mem_nhds (M (0, 0)) hε)
  rw [hM00] at h
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨min η ρ, lt_min hη hρ, min_le_right _ _, fun x hx y hy => ?_⟩
  have : (x, y) ∈ ball ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) η := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hx, ball_subset_ball (min_le_left _ _) hy⟩
  exact hsub this

lemma continuousOn_cut2 {X E' : Type} [TopologicalSpace X] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : (EuclideanSpace ℝ (Fin d)) → ℝ} {H : X → (EuclideanSpace ℝ (Fin d)) → E'} {U : Set X} {r ρ : ℝ} (hrρ : r < ρ)
    (hk : Continuous k) (hk0 : ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) r → k y = 0)
    (hH : ContinuousOn (fun q : X × (EuclideanSpace ℝ (Fin d)) => H q.1 q.2) (U ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ)) (hU : IsOpen U) :
    ContinuousOn (fun q : X × (EuclideanSpace ℝ (Fin d)) => k q.2 • H q.1 q.2) (U ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  rintro ⟨x, y⟩ ⟨hx, -⟩
  by_cases hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ
  · refine ⟨U ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, hU.prod isOpen_ball, ⟨hx, hy⟩, ?_⟩
    refine ContinuousOn.mono ?_ inter_subset_right
    exact (hk.comp continuous_snd).continuousOn.smul hH
  · refine ⟨univ ×ˢ (closedBall (0:(EuclideanSpace ℝ (Fin d))) r)ᶜ, isOpen_univ.prod isClosed_closedBall.isOpen_compl,
      ⟨mem_univ _, fun h => hy (closedBall_subset_ball hrρ h)⟩, ?_⟩
    refine (continuousOn_const (c := (0:E'))).congr ?_
    rintro ⟨x', y'⟩ ⟨-, -, hy'⟩
    simp [hk0 y' hy']

lemma continuous_section {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y → Z} {s : Set X} (hf : ContinuousOn (fun q : X × Y => f q.1 q.2) (s ×ˢ univ))
    {p : X} (hp : p ∈ s) : Continuous (f p) := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hp, mem_univ _⟩)

set_option maxHeartbeats 4000000 in
theorem stage1 (M c : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) {ρ : ℝ} (hρ : 0 < ρ)
    (hMc : ContDiffOn ℝ 3 M (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (hM0l : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (0, w) = w) (hM0r : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (w, 0) = w)
    (hMass : ∀ x y z, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      M (x, y) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (y, z) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (M (x, y), z) = M (x, M (y, z)))
    (hMinv : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (-x, x) = 0 ∧ M (x, -x) = 0)
    (hc : ContinuousOn c (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (hcoc : ∀ u v w, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      M (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (v, w) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      c (u, v) + c (M (u, v), w) = c (v, w) + c (u, M (v, w))) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∃ (β : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (c1 : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))), ContinuousOn β (ball (0:(EuclideanSpace ℝ (Fin d))) ρ') ∧
      ContDiffOn ℝ 2 c1 (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') ∧
      ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ', ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ', c (u, v) = β u + β v - β (M (u, v)) + c1 (u, v) := by
  have hB : IsOpen (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := isOpen_ball.prod isOpen_ball
  have h0ρ : (0:(EuclideanSpace ℝ (Fin d))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := mem_ball_self hρ
  have hM00 : M (0, 0) = 0 := hM0l 0 h0ρ
  have hMcont := hMc.continuousOn
  obtain ⟨ρ1, hρ1, hρ1ρ, hM1⟩ := small_of_cont M hρ hMcont hM00 hρ
  have hdiff : ∀ q ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, HasFDerivAt M (fderiv ℝ M q) q := fun q hq =>
    ((hMc.differentiableOn (by norm_num)).differentiableAt (hB.mem_nhds hq)).hasFDerivAt
  have hfd : ContDiffOn ℝ 2 (fderiv ℝ M) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := by
    exact hMc.fderiv_of_isOpen hB (by norm_num)
  let DL : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := fun q =>
    (fderiv ℝ M (-q.1, q.2)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  let DR : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := fun q =>
    (fderiv ℝ M (q.2, -q.1)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  have hpartL : ∀ p y, -p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      HasFDerivAt (fun y' => M (-p, y')) (DL (p, y)) y :=
    fun p y hp hy => (hdiff (-p, y) ⟨hp, hy⟩).comp y (hasFDerivAt_prodMk_right (-p) y)
  have hpartR : ∀ p y, y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → -p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      HasFDerivAt (fun y' => M (y', -p)) (DR (p, y)) y :=
    fun p y hy hp => (hdiff (y, -p) ⟨hy, hp⟩).comp y (hasFDerivAt_prodMk_left y (-p))
  have hDL0 : DL (0, 0) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 := hpartL 0 0 (by simpa using h0ρ) h0ρ
    have h2 : HasFDerivAt (fun y' : (EuclideanSpace ℝ (Fin d)) => M (-0, y')) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
      refine (hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with y hy
      simp [hM0l y hy]
    exact h1.unique h2
  have hDR0 : DR (0, 0) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 := hpartR 0 0 h0ρ (by simpa using h0ρ)
    have h2 : HasFDerivAt (fun y' : (EuclideanSpace ℝ (Fin d)) => M (y', -0)) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
      refine (hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with y hy
      simp [hM0r y hy]
    exact h1.unique h2
  have hDLc : ContDiffOn ℝ 2 DL (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := by
    have hneg : ContDiff ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (-q.1, q.2)) := contDiff_fst.neg.prodMk contDiff_snd
    refine ContDiffOn.clm_comp (hfd.comp hneg.contDiffOn ?_) contDiffOn_const
    intro q hq; exact ⟨neg_mem_ball0 hq.1, hq.2⟩
  have hDRc : ContDiffOn ℝ 2 DR (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := by
    have hneg : ContDiff ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (q.2, -q.1)) := contDiff_snd.prodMk contDiff_fst.neg
    refine ContDiffOn.clm_comp (hfd.comp hneg.contDiffOn ?_) contDiffOn_const
    intro q hq; exact ⟨hq.2, neg_mem_ball0 hq.1⟩
  have hdetsm := contDiff_det_euclidean d
  have hpos : ∃ η > 0, η ≤ ρ1 ∧ ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) η, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) η,
      0 < (DL (p, y)).det ∧ 0 < (DR (p, y)).det := by
    have h00 : ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ⟨h0ρ, h0ρ⟩
    have hcL : ContinuousAt (fun q => (DL q).det) (0, 0) :=
      hdetsm.continuous.continuousAt.comp (hDLc.continuousOn.continuousAt (hB.mem_nhds h00))
    have hcR : ContinuousAt (fun q => (DR q).det) (0, 0) :=
      hdetsm.continuous.continuousAt.comp (hDRc.continuousOn.continuousAt (hB.mem_nhds h00))
    have hvL : (DL (0, 0)).det = 1 := by rw [hDL0]; exact LinearMap.det_id
    have hvR : (DR (0, 0)).det = 1 := by rw [hDR0]; exact LinearMap.det_id
    have e1 := hcL.eventually (lt_mem_nhds (show (0:ℝ) < (DL (0, 0)).det by rw [hvL]; norm_num))
    have e2 := hcR.eventually (lt_mem_nhds (show (0:ℝ) < (DR (0, 0)).det by rw [hvR]; norm_num))
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (e1.and e2)
    refine ⟨min η ρ1, lt_min hη hρ1, min_le_right _ _, fun p hp y hy => ?_⟩
    have : (p, y) ∈ ball ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) η := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) hp, ball_subset_ball (min_le_left _ _) hy⟩
    exact hsub this
  obtain ⟨R, hR, hRρ1, hdetpos⟩ := hpos
  obtain ⟨ρ2, hρ2, hρ2ρ, hM2⟩ := small_of_cont M hρ hMcont hM00 (half_pos hR)
  set s0 := min ρ2 R with hs0
  have hs0pos : 0 < s0 := lt_min hρ2 hR
  obtain ⟨ρ4, hρ4, -, hM4⟩ := small_of_cont M hρ hMcont hM00 hs0pos
  set r4 := min ρ4 s0 with hr4
  have hr4pos : 0 < r4 := lt_min hρ4 hs0pos
  set δ := r4 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  -- radius inequalities
  have i1 : s0 ≤ ρ2 := min_le_left _ _
  have i2 : s0 ≤ R := min_le_right _ _
  have i3 : r4 ≤ ρ4 := min_le_left _ _
  have i4 : r4 ≤ s0 := min_le_right _ _
  have i5 : δ < r4 := by rw [hδ]; linarith
  have i6 : R ≤ ρ := hRρ1.trans hρ1ρ
  have i7 : R / 2 < ρ := by linarith
  have i8 : δ ≤ R / 2 := by linarith
  have bs : ∀ {a b : ℝ}, a ≤ b → ∀ {x : (EuclideanSpace ℝ (Fin d))}, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) a → x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) b :=
    fun h _ hx => ball_subset_ball h hx
  -- the bump
  let φb : ContDiffBump (0:(EuclideanSpace ℝ (Fin d))) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρb : (EuclideanSpace ℝ (Fin d)) → ℝ := φb.normed volume
  have hρb_supp : ∀ w, ρb w ≠ 0 → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ := fun w hw => by
    have : w ∈ Function.support ρb := hw
    rwa [φb.support_normed_eq] at this
  have hρb_int : ∫ w, ρb w = 1 := φb.integral_normed
  have hρb_cont : Continuous ρb := φb.continuous_normed
  have hρb_sm : ContDiff ℝ 2 ρb := φb.contDiff_normed
  have hρb0 : ∀ w, w ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) δ → ρb w = 0 := by
    intro w hw; by_contra h; exact hw (ball_subset_closedBall (hρb_supp w h))
  have hρb0' : ∀ w, w ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2) → ρb w = 0 := fun w hw =>
    hρb0 w (fun h => hw (closedBall_subset_closedBall i8 h))
  -- change of variables data
  let SL : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun p y => M (-p, y)
  let TL : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun p w => M (p, w)
  let SR : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun p y => M (y, -p)
  let TR : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun p w => M (w, p)
  have hSLd : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, HasFDerivAt (SL p) (DL (p, y)) y :=
    fun p hp y hy => hpartL p y (neg_mem_ball0 (bs (i2.trans i6) hp)) (bs i6 hy)
  have hSRd : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, HasFDerivAt (SR p) (DR (p, y)) y :=
    fun p hp y hy => hpartR p y (bs i6 hy) (neg_mem_ball0 (bs (i2.trans i6) hp))
  have hdetL : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, 0 < (fderiv ℝ (SL p) y).det := by
    intro p hp y hy
    rw [(hSLd p hp y hy).fderiv]
    exact (hdetpos p (bs i2 hp) y hy).1
  have hdetR : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, 0 < (fderiv ℝ (SR p) y).det := by
    intro p hp y hy
    rw [(hSRd p hp y hy).fderiv]
    exact (hdetpos p (bs i2 hp) y hy).2
  have hpρ : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := fun p hp => bs (i2.trans i6) hp
  have hpρ1 : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 := fun p hp => bs (i2.trans hRρ1) hp
  have hwρ2 : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ, w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ2 := fun w hw => bs (by linarith) hw
  have hR2ρ : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2), x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := fun x hx => bs (by linarith) hx
  have hSTL : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ, TL p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) ∧ SL p (TL p w) = w := by
    intro p hp w hw
    have hT : TL p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) := hM2 p (bs i1 hp) w (hwρ2 w hw)
    refine ⟨hT, ?_⟩
    show M (-p, M (p, w)) = w
    have hwρ : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := bs (by linarith) hw
    rw [← hMass (-p) p w (neg_mem_ball0 (hpρ p hp)) (hpρ p hp) hwρ
      (by rw [(hMinv p (hpρ p hp)).1]; exact h0ρ) (hR2ρ _ hT), (hMinv p (hpρ p hp)).1, hM0l w hwρ]
  have hTSL : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, TL p (SL p y) = y := by
    intro p hp y hy
    show M (p, M (-p, y)) = y
    have hyρ : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := bs i6 hy
    rw [← hMass p (-p) y (hpρ p hp) (neg_mem_ball0 (hpρ p hp)) hyρ
      (by rw [(hMinv p (hpρ p hp)).2]; exact h0ρ)
      (hM1 _ (neg_mem_ball0 (hpρ1 p hp)) y (bs hRρ1 hy)), (hMinv p (hpρ p hp)).2, hM0l y hyρ]
  have hSTR : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) δ, TR p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) ∧ SR p (TR p w) = w := by
    intro p hp w hw
    have hT : TR p w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) := hM2 w (hwρ2 w hw) p (bs i1 hp)
    refine ⟨hT, ?_⟩
    show M (M (w, p), -p) = w
    have hwρ : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := bs (by linarith) hw
    rw [hMass w p (-p) hwρ (hpρ p hp) (neg_mem_ball0 (hpρ p hp)) (hR2ρ _ hT)
      (by rw [(hMinv p (hpρ p hp)).2]; exact h0ρ), (hMinv p (hpρ p hp)).2, hM0r w hwρ]
  have hTSR : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) R, TR p (SR p y) = y := by
    intro p hp y hy
    show M (M (y, -p), p) = y
    have hyρ : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := bs i6 hy
    rw [hMass y (-p) p hyρ (neg_mem_ball0 (hpρ p hp)) (hpρ p hp)
      (hM1 y (bs hRρ1 hy) _ (neg_mem_ball0 (hpρ1 p hp)))
      (by rw [(hMinv p (hpρ p hp)).1]; exact h0ρ), (hMinv p (hpρ p hp)).1, hM0r y hyρ]
  have hinjL : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, InjOn (SL p) (ball (0:(EuclideanSpace ℝ (Fin d))) R) := by
    intro p hp y1 hy1 y2 hy2 h
    rw [← hTSL p hp y1 hy1, ← hTSL p hp y2 hy2, h]
  have hinjR : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, InjOn (SR p) (ball (0:(EuclideanSpace ℝ (Fin d))) R) := by
    intro p hp y1 hy1 y2 hy2 h
    rw [← hTSR p hp y1 hy1, ← hTSR p hp y2 hy2, h]
  let K := cvK SL ρb R
  let K' := cvK SR ρb R
  have hK0 : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y, y ∉ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) → K p y = 0 :=
    fun p hp y hy => cvK_eq_zero SL TL ρb hρb_supp (fun p hp y hy _ => hTSL p hp y hy)
      (fun p hp w hw => (hSTL p hp w hw).1) p hp y hy
  have hK0' : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y, y ∉ ball (0:(EuclideanSpace ℝ (Fin d))) (R / 2) → K' p y = 0 :=
    fun p hp y hy => cvK_eq_zero SR TR ρb hρb_supp (fun p hp y hy _ => hTSR p hp y hy)
      (fun p hp w hw => (hSTR p hp w hw).1) p hp y hy
  have hMc2 : ContDiffOn ℝ 2 M (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := hMc.of_le (by norm_num)
  have hsub0 : ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) R ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ :=
    fun q hq => ⟨hpρ _ hq.1, bs i6 hq.2⟩
  have hKsm : ContDiffOn ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => K q.1 q.2) (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ univ) := by
    refine cvK_contDiffOn SL ρb (fun p hp y hy => hK0 p hp y hy) hR ?_
    have hm : ContDiff ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (-q.1, q.2)) := contDiff_fst.neg.prodMk contDiff_snd
    have hmap : MapsTo (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (-q.1, q.2)) (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) R)
        (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := fun q hq => ⟨neg_mem_ball0 (hpρ _ hq.1), bs i6 hq.2⟩
    refine (((contDiff_infty.1 hdetsm 2).comp_contDiffOn (hDLc.mono hsub0)).mul
      (hρb_sm.comp_contDiffOn (hMc2.comp hm.contDiffOn hmap))).congr ?_
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    simp only [Function.comp_apply]
    rw [(hSLd p hp y hy).fderiv]
  have hKsm' : ContDiffOn ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => K' q.1 q.2) (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ univ) := by
    refine cvK_contDiffOn SR ρb (fun p hp y hy => hK0' p hp y hy) hR ?_
    have hm : ContDiff ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (q.2, -q.1)) := contDiff_snd.prodMk contDiff_fst.neg
    have hmap : MapsTo (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => (q.2, -q.1)) (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) R)
        (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := fun q hq => ⟨bs i6 hq.2, neg_mem_ball0 (hpρ _ hq.1)⟩
    refine (((contDiff_infty.1 hdetsm 2).comp_contDiffOn (hDRc.mono hsub0)).mul
      (hρb_sm.comp_contDiffOn (hMc2.comp hm.contDiffOn hmap))).congr ?_
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    simp only [Function.comp_apply]
    rw [(hSRd p hp y hy).fderiv]
  have hKcont : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, Continuous (K p) := by
    intro p hp
    exact continuous_section hKsm.continuousOn hp
  have hKcont' : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, Continuous (K' p) := by
    intro p hp
    exact continuous_section hKsm'.continuousOn hp
  have hKc0 : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2) → K p y = 0 :=
    fun p hp y hy => hK0 p hp y (fun h => hy (ball_subset_closedBall h))
  have hKc0' : ∀ p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ y, y ∉ closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2) → K' p y = 0 :=
    fun p hp y hy => hK0' p hp y (fun h => hy (ball_subset_closedBall h))
  -- first average
  obtain ⟨β, hβ⟩ : ∃ β : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ u, β u = ∫ w, ρb w • c (u, w) := ⟨_, fun _ => rfl⟩
  have hβc : ContinuousOn β (ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := by
    have hG : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => ρb q.2 • c (q.1, q.2)) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ univ) :=
      continuousOn_cut2 (r := δ) (ρ := ρ) (H := fun u w => c (u, w)) (by linarith) hρb_cont hρb0 hc isOpen_ball
    have hG0 : ContDiffOn ℝ ((0 : ℕ∞) : WithTop ℕ∞) (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => ρb q.2 • c (q.1, q.2))
        (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ univ) := contDiffOn_zero.2 hG
    have := contDiffOn_integral_param (n := 0) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun u w => ρb w • c (u, w)) (U := ball (0:(EuclideanSpace ℝ (Fin d))) ρ) (K := closedBall (0:(EuclideanSpace ℝ (Fin d))) δ) isOpen_ball
      (isCompact_closedBall _ _) (fun p y _ hy => by simp [hρb0 y hy]) hG0
    exact this.continuousOn.congr (fun u _ => hβ u)
  have hcu : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ContinuousOn (fun y => c (u, y)) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ) :=
    fun u hu => hc.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hu, hy⟩)
  obtain ⟨c1, hc1def⟩ : ∃ c1 : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ u v, c1 (u, v) = ∫ y, (K v y - ρb y) • c (u, y) :=
    ⟨fun q => ∫ y, (K q.2 y - ρb y) • c (q.1, y), fun _ _ => rfl⟩
  have hform1 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0,
      c (u, v) = β u + β v - β (M (u, v)) + c1 (u, v) := by
    intro u hu v hv
    have huρ := hpρ u hu
    have hvρ := hpρ v hv
    have huv : M (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := hM1 u (hpρ1 u hu) v (hpρ1 v hv)
    have hpt : ∀ w, ρb w • c (u, v) + ρb w • c (M (u, v), w) =
        ρb w • c (v, w) + ρb w • c (u, M (v, w)) := by
      intro w
      by_cases h : ρb w = 0
      · simp [h]
      have hw := hρb_supp w h
      rw [← smul_add, ← smul_add, hcoc u v w huρ hvρ (bs (by linarith) hw) huv
        (hM1 v (hpρ1 v hv) w (bs (by linarith) hw))]
    have I1 : Integrable (fun w => ρb w • c (u, v)) :=
      integrable_cut (r := δ) (ρ := ρ) (by linarith) hρb_cont hρb0 continuousOn_const
    have I2 : Integrable (fun w => ρb w • c (M (u, v), w)) :=
      integrable_cut (r := δ) (ρ := ρ) (by linarith) hρb_cont hρb0 (hcu _ huv)
    have I3 : Integrable (fun w => ρb w • c (v, w)) :=
      integrable_cut (r := δ) (ρ := ρ) (by linarith) hρb_cont hρb0 (hcu _ hvρ)
    have I4 : Integrable (fun w => ρb w • c (u, M (v, w))) := by
      refine integrable_cut (r := δ) (ρ := ρ1) (by linarith) hρb_cont hρb0 ?_
      refine (hcu u huρ).comp (hMcont.comp (continuousOn_const.prodMk continuousOn_id) ?_) ?_
      · intro w hw; exact ⟨hvρ, bs hρ1ρ hw⟩
      · intro w hw; exact hM1 v (hpρ1 v hv) w hw
    have hint := congrArg (fun f : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) => ∫ w, f w) (funext hpt)
    rw [integral_add I1 I2, integral_add I3 I4, integral_smul_const, hρb_int, one_smul] at hint
    have hcv : ∫ w, ρb w • c (u, M (v, w)) = ∫ y, K v y • c (u, y) :=
      cvK_formula SL TL ρb hρb_supp (fun p hp y hy => (hSLd p hp y hy).differentiableAt) hdetL hSTL
        (fun p hp y hy _ => hTSL p hp y hy) hinjL hR (fun y => c (u, y)) v hv
    have hc1 : c1 (u, v) = (∫ y, K v y • c (u, y)) - β u := by
      rw [hc1def]
      simp only [sub_smul]
      rw [integral_sub]
      · rw [hβ]
      · exact integrable_cut (r := R / 2) (ρ := ρ) i7 (hKcont v hv) (hKc0 v hv) (hcu u huρ)
      · exact integrable_cut (r := δ) (ρ := ρ) (by linarith) hρb_cont hρb0 (hcu u huρ)
    rw [hc1, ← hcv]
    rw [hβ (M (u, v)), hβ v]
    rw [← sub_eq_zero] at hint ⊢
    rw [← hint]; abel
  have hc1c : ContinuousOn c1 (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) s0) := by
    have hsub : ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) s0 ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ :=
      fun q hq => ⟨hpρ _ hq.1, hpρ _ hq.2⟩
    have h1 : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => c q - β q.1 - β q.2 + β (M q))
        (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) s0) := by
      refine (((hc.mono hsub).sub (hβc.comp continuousOn_fst (fun q hq => (hsub hq).1))).sub
        (hβc.comp continuousOn_snd (fun q hq => (hsub hq).2))).add
        (hβc.comp (hMcont.mono hsub) ?_)
      intro q hq; exact hM1 _ (hpρ1 _ hq.1) _ (hpρ1 _ hq.2)
    refine h1.congr ?_
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only
    rw [hform1 u hu v hv]; abel
  -- second average
  obtain ⟨β2, hβ2⟩ : ∃ β2 : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ v, β2 v = ∫ w, ρb w • c1 (w, v) := ⟨_, fun _ => rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ u v, Bf (u, v) = ∫ y, K' u y • c1 (y, v) :=
    ⟨fun q => ∫ y, K' q.1 y • c1 (y, q.2), fun _ _ => rfl⟩
  have hc1u : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0, ContinuousOn (fun y => c1 (y, v)) (ball (0:(EuclideanSpace ℝ (Fin d))) s0) :=
    fun v hv => hc1c.comp (continuousOn_id.prodMk continuousOn_const) (fun y hy => ⟨hy, hv⟩)
  have hr4s0 : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r4, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0 := fun x hx => bs i4 hx
  have hform2 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r4, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r4,
      c1 (u, v) = β2 u - β2 (M (u, v)) + Bf (u, v) := by
    intro u hu v hv
    have hus := hr4s0 u hu
    have hvs := hr4s0 v hv
    have huv : M (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0 := hM4 u (bs i3 hu) v (bs i3 hv)
    have hpt : ∀ w, ρb w • c1 (w, u) + ρb w • c1 (M (w, u), v) =
        ρb w • c1 (u, v) + ρb w • c1 (w, M (u, v)) := by
      intro w
      by_cases h : ρb w = 0
      · simp [h]
      have hw := hρb_supp w h
      have hwr4 : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r4 := bs i5.le hw
      have hws := hr4s0 w hwr4
      have hwu : M (w, u) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) s0 := hM4 w (bs i3 hwr4) u (bs i3 hu)
      rw [← smul_add, ← smul_add]
      congr 1
      have f1 := hform1 w hws u hus
      have f2 := hform1 _ hwu v hvs
      have f3 := hform1 u hus v hvs
      have f4 := hform1 w hws _ huv
      have hco := hcoc w u v (hpρ _ hws) (hpρ _ hus) (hpρ _ hvs) (hpρ _ hwu) (hpρ _ huv)
      have has := hMass w u v (hpρ _ hws) (hpρ _ hus) (hpρ _ hvs) (hpρ _ hwu) (hpρ _ huv)
      have g1 : c1 (w, u) = c (w, u) - β w - β u + β (M (w, u)) := by rw [f1]; abel
      have g2 : c1 (M (w, u), v) = c (M (w, u), v) - β (M (w, u)) - β v + β (M (M (w, u), v)) := by
        rw [f2]; abel
      have g3 : c1 (u, v) = c (u, v) - β u - β v + β (M (u, v)) := by rw [f3]; abel
      have g4 : c1 (w, M (u, v)) = c (w, M (u, v)) - β w - β (M (u, v)) + β (M (w, M (u, v))) := by
        rw [f4]; abel
      rw [g1, g2, g3, g4, has]
      have : c (w, u) - β w - β u + β (M (w, u)) +
          (c (M (w, u), v) - β (M (w, u)) - β v + β (M (w, M (u, v)))) =
          (c (w, u) + c (M (w, u), v)) - β w - β u - β v + β (M (w, M (u, v))) := by abel
      rw [this, hco]; abel
    have I1 : Integrable (fun w => ρb w • c1 (w, u)) :=
      integrable_cut (r := δ) (ρ := s0) (by linarith) hρb_cont hρb0 (hc1u u hus)
    have I2 : Integrable (fun w => ρb w • c1 (M (w, u), v)) := by
      refine integrable_cut (r := δ) (ρ := r4) (by linarith) hρb_cont hρb0 ?_
      refine (hc1u v hvs).comp (hMcont.comp (continuousOn_id.prodMk continuousOn_const) ?_) ?_
      · intro w hw; exact ⟨hpρ _ (hr4s0 w hw), hpρ _ hus⟩
      · intro w hw; exact hM4 w (bs i3 hw) u (bs i3 hu)
    have I3 : Integrable (fun w => ρb w • c1 (u, v)) :=
      integrable_cut (r := δ) (ρ := s0) (by linarith) hρb_cont hρb0 continuousOn_const
    have I4 : Integrable (fun w => ρb w • c1 (w, M (u, v))) :=
      integrable_cut (r := δ) (ρ := s0) (by linarith) hρb_cont hρb0 (hc1u _ huv)
    have hint := congrArg (fun f : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) => ∫ w, f w) (funext hpt)
    rw [integral_add I1 I2, integral_add I3 I4, integral_smul_const, hρb_int, one_smul] at hint
    have hcv : ∫ w, ρb w • c1 (M (w, u), v) = ∫ y, K' u y • c1 (y, v) :=
      cvK_formula SR TR ρb hρb_supp (fun p hp y hy => (hSRd p hp y hy).differentiableAt) hdetR hSTR
        (fun p hp y hy _ => hTSR p hp y hy) hinjR hR (fun y => c1 (y, v)) u hus
    rw [hcv] at hint
    rw [hBf, hβ2 u, hβ2 (M (u, v)), ← sub_eq_zero]
    rw [← sub_eq_zero] at hint
    rw [← neg_eq_zero, ← hint]; abel
  -- smoothness of the second averages through double integrals
  let cc : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := (closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2) ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2)).indicator c
  have hcc : LocallyIntegrable cc ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := locallyIntegrable_cut i7 hc
  have hKbox : IsCompact (closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2) ×ˢ closedBall (0:(EuclideanSpace ℝ (Fin d))) (R / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hβ2sm : ContDiffOn ℝ 2 β2 (ball (0:(EuclideanSpace ℝ (Fin d))) s0) := by
    have hk : ContDiffOn ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) => ρb q.2.1 * (K q.1 q.2.2 - ρb q.2.2))
        (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ univ) := by
      refine (hρb_sm.comp_contDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn).mul
        ((hKsm.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn ?_).sub
          (hρb_sm.comp_contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn))
      intro q hq; exact ⟨hq.1, mem_univ _⟩
    have h := contDiffOn_integral_kernel_smul (n := 2) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume)
      cc hcc (fun v Y => ρb Y.1 * (K v Y.2 - ρb Y.2)) isOpen_ball hKbox ?_ hk
    · refine h.congr ?_
      intro v hv
      rw [hβ2]
      simp only [hc1def]
      exact fubini_cut i7 hρb_cont hρb0' ((hKcont v hv).sub hρb_cont)
        (fun y hy => by simp [hKc0 v hv y hy, hρb0' y hy]) hc
    · intro v Y hv hY
      simp only [mem_prod, not_and_or] at hY
      rcases hY with h | h
      · simp [hρb0' _ h]
      · simp [hKc0 v hv _ h, hρb0' _ h]
  have hBsm : ContDiffOn ℝ 2 Bf (ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) s0) := by
    have hk : ContDiffOn ℝ 2 (fun q : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) × ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) => K' q.1.1 q.2.1 * (K q.1.2 q.2.2 - ρb q.2.2))
        ((ball (0:(EuclideanSpace ℝ (Fin d))) s0 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) s0) ×ˢ univ) := by
      refine (hKsm'.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_fst.comp contDiff_snd)).contDiffOn ?_).mul
        ((hKsm.comp ((contDiff_snd.comp contDiff_fst).prodMk
          (contDiff_snd.comp contDiff_snd)).contDiffOn ?_).sub
          (hρb_sm.comp_contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn))
      · intro q hq; exact ⟨hq.1.1, mem_univ _⟩
      · intro q hq; exact ⟨hq.1.2, mem_univ _⟩
    have h := contDiffOn_integral_kernel_smul (n := 2) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume)
      cc hcc (fun (p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (Y : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) => K' p.1 Y.1 * (K p.2 Y.2 - ρb Y.2))
      (isOpen_ball.prod isOpen_ball) hKbox ?_ hk
    · refine h.congr ?_
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [hBf]
      simp only [hc1def]
      exact fubini_cut i7 (hKcont' u hu) (hKc0' u hu) ((hKcont v hv).sub hρb_cont)
        (fun y hy => by simp [hKc0 v hv y hy, hρb0' y hy]) hc
    · rintro ⟨u, v⟩ Y ⟨hu, hv⟩ hY
      simp only [mem_prod, not_and_or] at hY
      rcases hY with h | h
      · simp [hKc0' u hu _ h]
      · simp [hKc0 v hv _ h, hρb0' _ h]
  refine ⟨r4, hr4pos, (i4.trans i2).trans i6, β, c1, hβc.mono (fun x hx => hpρ _ (hr4s0 x hx)), ?_,
    fun u hu v hv => hform1 u (hr4s0 u hu) v (hr4s0 v hv)⟩
  have hsub4 : ball (0:(EuclideanSpace ℝ (Fin d))) r4 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) r4 ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ :=
    fun q hq => ⟨hpρ _ (hr4s0 _ hq.1), hpρ _ (hr4s0 _ hq.2)⟩
  have h1 : ContDiffOn ℝ 2 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => β2 q.1 - β2 (M q) + Bf q) (ball (0:(EuclideanSpace ℝ (Fin d))) r4 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) r4) := by
    refine ((hβ2sm.comp contDiffOn_fst (fun q hq => hr4s0 _ hq.1)).sub
      (hβ2sm.comp (hMc2.mono hsub4) (fun q hq => hM4 _ (bs i3 hq.1) _ (bs i3 hq.2)))).add
      (hBsm.mono (fun q hq => ⟨hr4s0 _ hq.1, hr4s0 _ hq.2⟩))
  refine h1.congr ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  exact hform2 u hu v hv

end stage1main

end OMAH5B
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff

namespace OMAH5B

lemma contDiffOn_one_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E}
    (hs : IsOpen s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  have h : ContDiffOn ℝ (0 + 1) f s := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr (fun x hx => (hf x hx).fderiv)
  simpa using h

/-- a map vanishing on both axes near `0` has zero derivative at `0` -/
lemma fderiv_zero_of_axes {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × E → F} {L : E × E →L[ℝ] F}
    (hf : HasFDerivAt f L 0) (h1 : ∀ᶠ x in 𝓝 (0:E), f (x, 0) = 0)
    (h2 : ∀ᶠ y in 𝓝 (0:E), f (0, y) = 0) : L = 0 := by
  have hf' : HasFDerivAt f L ((0:E), (0:E)) := hf
  have hl : L.comp (ContinuousLinearMap.inl ℝ E E) = 0 := by
    have a := HasFDerivAt.comp (f := fun x : E => (x, (0:E))) (0:E) hf' (hasFDerivAt_prodMk_left (0:E) (0:E))
    have b : HasFDerivAt (fun x : E => f (x, 0)) (0 : E →L[ℝ] F) 0 :=
      (hasFDerivAt_const (0:F) (0:E)).congr_of_eventuallyEq h1
    exact a.unique b
  have hr : L.comp (ContinuousLinearMap.inr ℝ E E) = 0 := by
    have a := HasFDerivAt.comp (f := fun y : E => ((0:E), y)) (0:E) hf' (hasFDerivAt_prodMk_right (0:E) (0:E))
    have b : HasFDerivAt (fun y : E => f (0, y)) (0 : E →L[ℝ] F) 0 :=
      (hasFDerivAt_const (0:F) (0:E)).congr_of_eventuallyEq h2
    exact a.unique b
  refine ContinuousLinearMap.prod_ext ?_ ?_
  · rw [hl, ContinuousLinearMap.zero_comp]
  · rw [hr, ContinuousLinearMap.zero_comp]

section stage2

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem stage2 (M c : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) {ρ : ℝ} (hρ : 0 < ρ)
    (hMc : ContDiffOn ℝ 3 M (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (hM0l : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (0, w) = w) (hM0r : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (w, 0) = w)
    (hMass : ∀ x y z, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      M (x, y) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (y, z) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (M (x, y), z) = M (x, M (y, z)))
    (hMinv : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (-x, x) = 0 ∧ M (x, -x) = 0)
    (hM2 : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, M (x, x) = (2:ℝ) • x)
    (hc : ContinuousOn c (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (hcoc : ∀ u v w, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      M (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → M (v, w) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      c (u, v) + c (M (u, v), w) = c (v, w) + c (u, M (v, w)))
    (hcuu : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, c (u, u) = 0)
    (hc0 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, c (u, 0) = 0 ∧ c (0, u) = 0) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∃ b : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ContinuousOn b (ball (0:(EuclideanSpace ℝ (Fin d))) ρ') ∧
      (∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ', (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' → b ((2:ℝ) • x) = (2:ℝ) • b x) ∧
      ContDiffOn ℝ 1 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => c p - (b p.1 + b p.2 - b (M p))) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') := by
  obtain ⟨ρ1, hρ1, hρ1ρ, β0, c10, hβc0, hc1sm0, hform0⟩ :=
    stage1 M c hρ hMc hM0l hM0r hMass hMinv hc hcoc
  have bs : ∀ {a b : ℝ}, a ≤ b → ∀ {x : (EuclideanSpace ℝ (Fin d))}, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) a → x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) b :=
    fun h _ hx => ball_subset_ball h hx
  have h01 : (0:(EuclideanSpace ℝ (Fin d))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 := mem_ball_self hρ1
  -- normalize `β 0 = 0`
  obtain ⟨β, hβ⟩ : ∃ β : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ u, β u = β0 u - β0 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ q, c1 q = c10 q + β0 0 := ⟨_, fun _ => rfl⟩
  have hβc : ContinuousOn β (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) :=
    (hβc0.sub continuousOn_const).congr (fun u _ => hβ u)
  have hc1sm : ContDiffOn ℝ 2 c1 (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) :=
    (hc1sm0.add contDiffOn_const).congr (fun q _ => hc1 q)
  have hform : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1,
      c (u, v) = β u + β v - β (M (u, v)) + c1 (u, v) := by
    intro u hu v hv
    rw [hform0 u hu v hv, hβ, hβ, hβ, hc1]; abel
  have hρ1' : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := fun x hx => bs hρ1ρ hx
  have hβ00 : β 0 = 0 := by rw [hβ, sub_self]
  have hc1x0 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, c1 (u, 0) = 0 := by
    intro u hu
    have h := hform u hu 0 h01
    rw [(hc0 u (hρ1' u hu)).1, hM0r u (hρ1' u hu), hβ00] at h
    have e : β u + 0 - β u + c1 (u, 0) = c1 (u, 0) := by abel
    rw [e] at h; exact h.symm
  have hc10y : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, c1 (0, v) = 0 := by
    intro v hv
    have h := hform 0 h01 v hv
    rw [(hc0 v (hρ1' v hv)).2, hM0l v (hρ1' v hv), hβ00] at h
    have e : 0 + β v - β v + c1 (0, v) = c1 (0, v) := by abel
    rw [e] at h; exact h.symm
  -- the diagonal `g`
  let g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun u => c1 (u, u)
  have hdiag : ContDiff ℝ 2 (fun u : (EuclideanSpace ℝ (Fin d)) => (u, u)) := contDiff_id.prodMk contDiff_id
  have hgsm : ContDiffOn ℝ 2 g (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) :=
    hc1sm.comp hdiag.contDiffOn (fun u hu => ⟨hu, hu⟩)
  have hB1 : IsOpen (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) := isOpen_ball.prod isOpen_ball
  have hc1d : HasFDerivAt c1 (fderiv ℝ c1 0) 0 :=
    ((hc1sm.differentiableOn (by norm_num)).differentiableAt
      (hB1.mem_nhds (show ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ∈ _ from ⟨h01, h01⟩))).hasFDerivAt
  have hDc1 : fderiv ℝ c1 0 = 0 := by
    refine fderiv_zero_of_axes hc1d ?_ ?_
    · filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ1] with x hx using hc1x0 x hx
    · filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ1] with y hy using hc10y y hy
  have hgdiff : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hgsm.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
  have hg0 : g 0 = 0 := hc1x0 0 h01
  have hDg0 : fderiv ℝ g 0 = 0 := by
    have a := HasFDerivAt.comp (f := fun x : (EuclideanSpace ℝ (Fin d)) => (x, x)) (0:(EuclideanSpace ℝ (Fin d))) hc1d ((hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).prodMk (hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))))
    rw [hDc1] at a
    simp only [ContinuousLinearMap.zero_comp] at a
    exact (hgdiff 0 h01).unique a
  -- second derivative bound on the closed ball of radius `r`
  set r := ρ1 / 2 with hr
  have hrpos : 0 < r := by positivity
  have hrρ1 : r < ρ1 := by rw [hr]; linarith
  have hcb : closedBall (0:(EuclideanSpace ℝ (Fin d))) r ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 := closedBall_subset_ball hrρ1
  have hfg1 : ContDiffOn ℝ 1 (fderiv ℝ g) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) :=
    hgsm.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hfg2c : ContinuousOn (fderiv ℝ (fderiv ℝ g)) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) :=
    hfg1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).exists_bound_of_continuousOn (E := (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (hfg2c.mono hcb)
  have hfgd : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x := fun x hx =>
    ((hfg1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
  have hDgb : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) r, ‖fderiv ℝ g x‖ ≤ C2 * ‖x‖ := by
    intro x hx
    have := (convex_closedBall (0:(EuclideanSpace ℝ (Fin d))) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ g) (f' := fderiv ℝ (fderiv ℝ g))
      (fun y hy => (hfgd y (hcb hy)).hasFDerivWithinAt) hC2 (mem_closedBall_self hrpos.le) hx
    simpa [hDg0] using this
  have hgb : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) r, ‖g x‖ ≤ C2 * ‖x‖ * ‖x‖ := by
    intro x hx
    have hsub : closedBall (0:(EuclideanSpace ℝ (Fin d))) ‖x‖ ⊆ closedBall (0:(EuclideanSpace ℝ (Fin d))) r :=
      closedBall_subset_closedBall (by simpa using hx)
    have := (convex_closedBall (0:(EuclideanSpace ℝ (Fin d))) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := g) (f' := fderiv ℝ g) (C := C2 * ‖x‖)
      (fun y hy => (hgdiff y (hcb (hsub hy))).hasFDerivWithinAt)
      (fun y hy => (hDgb y (hsub hy)).trans (by
        have : ‖y‖ ≤ ‖x‖ := by simpa using hy
        have hC2nn : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0 (mem_closedBall_self hrpos.le))
        exact mul_le_mul_of_nonneg_left this hC2nn))
      (mem_closedBall_self (norm_nonneg x)) (show x ∈ closedBall (0:(EuclideanSpace ℝ (Fin d))) ‖x‖ by simp)
    simpa [hg0] using this
  have hC2nn : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0 (mem_closedBall_self hrpos.le))
  -- the series `q`
  let sc : ℕ → ℝ := fun j => ((2:ℝ) ^ (j + 1))⁻¹
  have hsc_pos : ∀ j, 0 < sc j := fun j => by positivity
  have hsc_le : ∀ j, sc j ≤ 1 / 2 := by
    intro j
    simp only [sc]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 2 : ℝ)⁻¹ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hscx : ∀ j, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, sc j • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r := by
    intro j x hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hsc_pos j).le]
    rw [mem_ball_zero_iff] at hx
    nlinarith [hsc_le j, hsc_pos j, norm_nonneg x]
  let f : ℕ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun j x => (2:ℝ) ^ j • g (sc j • x)
  let f' : ℕ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun j x =>
    (2:ℝ) ^ j • ((fderiv ℝ g (sc j • x)).comp (sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
  have hfd : ∀ j, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, HasFDerivAt (f j) (f' j x) x := by
    intro j x hx
    have h1 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => sc j • x) (sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).const_smul (sc j)
    have h2 := (hgdiff _ (bs hrρ1.le (hscx j x hx))).comp x h1
    exact h2.const_smul ((2:ℝ) ^ j)
  have h2sc : ∀ j, (2:ℝ) ^ j * sc j = 1 / 2 := by
    intro j; simp only [sc]; rw [pow_succ]; field_simp
  let u : ℕ → ℝ := fun j => C2 * r * (1 / 2) ^ j
  have hu : Summable u := summable_geometric_two.mul_left _
  have hf'b : ∀ j, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, ‖f' j x‖ ≤ u j := by
    intro j x hx
    have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
    simp only [f', u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (sc j • x)) (sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    have h2 : ‖sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ sc j := by
      rw [norm_smul, Real.norm_of_nonneg (hsc_pos j).le]
      exact mul_le_of_le_one_right (hsc_pos j).le ContinuousLinearMap.norm_id_le
    have h3 := hDgb _ (ball_subset_closedBall (hscx j x hx))
    rw [norm_smul, Real.norm_of_nonneg (hsc_pos j).le] at h3
    have h4 : ‖fderiv ℝ g (sc j • x)‖ * ‖sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ C2 * (sc j * ‖x‖) * sc j :=
      mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    have h5 : (2:ℝ) ^ j * (C2 * (sc j * ‖x‖) * sc j) = C2 * ‖x‖ * (1 / 2) * sc j := by
      rw [← h2sc j]; ring
    have h6 : sc j ≤ (1 / 2) ^ j := by
      simp only [sc]; rw [pow_succ, one_div, inv_pow, mul_inv]
      have : (2:ℝ)⁻¹ ≤ 1 := by norm_num
      have h0 : (0:ℝ) ≤ ((2:ℝ) ^ j)⁻¹ := by positivity
      nlinarith
    calc (2:ℝ) ^ j * ‖(fderiv ℝ g (sc j • x)).comp (sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))‖
        ≤ (2:ℝ) ^ j * (C2 * (sc j * ‖x‖) * sc j) :=
          mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity)
      _ = C2 * ‖x‖ * (1 / 2) * sc j := h5
      _ ≤ C2 * r * (1 / 2) ^ j := by
          have : C2 * ‖x‖ * (1 / 2) ≤ C2 * r := by nlinarith [norm_nonneg x]
          calc C2 * ‖x‖ * (1 / 2) * sc j ≤ C2 * r * sc j :=
                mul_le_mul_of_nonneg_right this (hsc_pos j).le
            _ ≤ C2 * r * (1 / 2) ^ j := mul_le_mul_of_nonneg_left h6 (by positivity)
  have hfsum : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, Summable (fun j => f j x) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun j => C2 * ‖x‖ * ‖x‖ * (1 / 2) ^ j)
      (summable_geometric_two.mul_left _) (fun j => ?_)
    simp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 := hgb _ (ball_subset_closedBall (hscx j x hx))
    rw [norm_smul, Real.norm_of_nonneg (hsc_pos j).le] at h3
    have h7 : (2:ℝ) ^ j * (C2 * (sc j * ‖x‖) * (sc j * ‖x‖)) = C2 * ‖x‖ * ‖x‖ * ((1 / 2) * sc j) := by
      rw [← h2sc j]; ring
    have h6 : (1 / 2) * sc j ≤ (1 / 2) ^ j := by
      have := hsc_le j
      have h8 : sc j ≤ (1 / 2) ^ j := by
        simp only [sc]; rw [pow_succ, one_div, inv_pow, mul_inv]
        have : (2:ℝ)⁻¹ ≤ 1 := by norm_num
        have h0 : (0:ℝ) ≤ ((2:ℝ) ^ j)⁻¹ := by positivity
        nlinarith
      nlinarith [hsc_pos j]
    calc (2:ℝ) ^ j * ‖g (sc j • x)‖ ≤ (2:ℝ) ^ j * (C2 * (sc j * ‖x‖) * (sc j * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C2 * ‖x‖ * ‖x‖ * ((1 / 2) * sc j) := h7
      _ ≤ C2 * ‖x‖ * ‖x‖ * (1 / 2) ^ j := mul_le_mul_of_nonneg_left h6 (by positivity)
  obtain ⟨q, hq⟩ : ∃ q : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ x, q x = ∑' j, f j x := ⟨_, fun _ => rfl⟩
  have hqd : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, HasFDerivAt q (∑' j, f' j x) x := by
    intro x hx
    have := hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0:(EuclideanSpace ℝ (Fin d))) r).isPreconnected
      hfd hf'b (mem_ball_self hrpos) (by simp [f, hg0]) hx
    exact this.congr_of_eventuallyEq (Eventually.of_forall (fun y => hq y))
  have hf'c : ∀ j, ContinuousOn (f' j) (ball (0:(EuclideanSpace ℝ (Fin d))) r) := by
    intro j
    have hfgc : ContinuousOn (fderiv ℝ g) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ1) := hfg1.continuousOn
    show ContinuousOn (fun x : (EuclideanSpace ℝ (Fin d)) => (2:ℝ) ^ j • ((fderiv ℝ g (sc j • x)).comp (sc j • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) (ball (0:(EuclideanSpace ℝ (Fin d))) r)
    exact (ContinuousOn.clm_comp (hfgc.comp (continuous_const_smul (sc j)).continuousOn
      (fun x hx => bs hrρ1.le (hscx j x hx))) continuousOn_const).const_smul ((2:ℝ) ^ j)
  have hq1 : ContDiffOn ℝ 1 q (ball (0:(EuclideanSpace ℝ (Fin d))) r) :=
    contDiffOn_one_of_hasFDerivAt isOpen_ball hqd (continuousOn_tsum hf'c hu hf'b)
  -- doubling identities
  have hqdouble : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r, (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r → q ((2:ℝ) • x) = g x + (2:ℝ) • q x := by
    intro x hx h2x
    rw [hq, hq, (hfsum _ h2x).tsum_eq_zero_add, ← (hfsum x hx).tsum_const_smul]
    congr 1
    · simp only [f, pow_zero, one_smul, sc, zero_add, pow_one, smul_smul]
      norm_num
    · congr 1
      funext j
      simp only [f, sc, smul_smul]
      congr 1
      · ring
      · congr 1; congr 1; rw [pow_succ (2:ℝ) (j + 1)]; field_simp
  have hβdouble : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1, (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ1 →
      β ((2:ℝ) • x) = (2:ℝ) • β x + g x := by
    intro x hx h2x
    have h := hform x hx x hx
    rw [hcuu x (hρ1' x hx), hM2 x (hρ1' x hx)] at h
    have e : β ((2:ℝ) • x) = β x + β x + c1 (x, x) - (β x + β x - β ((2:ℝ) • x) + c1 (x, x)) := by abel
    rw [e, ← h, sub_zero, two_smul]
  -- the final radius
  obtain ⟨r2, hr2, -, hMr2⟩ := small_of_cont M hρ hMc.continuousOn (hM0l 0 (mem_ball_self hρ)) hrpos
  set ρ' := min r2 r with hρ'
  have hρ'pos : 0 < ρ' := lt_min hr2 hrpos
  have hρ'r : ρ' ≤ r := min_le_right _ _
  have hρ'r2 : ρ' ≤ r2 := min_le_left _ _
  refine ⟨ρ', hρ'pos, (hρ'r.trans hrρ1.le).trans hρ1ρ, fun x => β x - q x, ?_, ?_, ?_⟩
  · exact (hβc.mono (fun x hx => bs (hρ'r.trans hrρ1.le) hx)).sub
      (hq1.continuousOn.mono (fun x hx => bs hρ'r hx))
  · intro x hx h2x
    have hxr := bs hρ'r hx
    have h2xr := bs hρ'r h2x
    simp only
    rw [hβdouble x (bs hrρ1.le hxr) (bs hrρ1.le h2xr), hqdouble x hxr h2xr, smul_sub]
    abel
  · have hsub : ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := fun p hp =>
      ⟨bs ((hρ'r.trans hrρ1.le).trans hρ1ρ) hp.1, bs ((hρ'r.trans hrρ1.le).trans hρ1ρ) hp.2⟩
    have hMmap : MapsTo M (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') (ball (0:(EuclideanSpace ℝ (Fin d))) r) := fun p hp => by
      have := hMr2 p.1 (bs hρ'r2 hp.1) p.2 (bs hρ'r2 hp.2); simpa using this
    have h1 : ContDiffOn ℝ 1 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => c1 p + (q p.1 + q p.2 - q (M p)))
        (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') := by
      refine ((hc1sm.of_le (by norm_num)).mono (fun p hp => ⟨bs (hρ'r.trans hrρ1.le) hp.1,
        bs (hρ'r.trans hrρ1.le) hp.2⟩)).add ?_
      refine ((hq1.comp contDiffOn_fst (fun p hp => bs hρ'r hp.1)).add
        (hq1.comp contDiffOn_snd (fun p hp => bs hρ'r hp.2))).sub
        (hq1.comp ((hMc.of_le (by norm_num)).mono hsub) hMmap)
    refine h1.congr ?_
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only
    rw [hform u (bs (hρ'r.trans hrρ1.le) hu) v (bs (hρ'r.trans hrρ1.le) hv)]
    abel

end stage2

end OMAH5B
open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

section p3

variable {d : ℕ}

/-- the block operator `(x, y) ↦ (-A x + y, 0)` -/
noncomputable def blockN (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) :=
  (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp ((-A).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) +
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

/-- `∫₀¹ exp (-r A) dr` written without integrals -/
noncomputable def phiA (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    ((NormedSpace.exp (blockN A)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

lemma blockN_inr (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
    (blockN A).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) = ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  ext x <;> simp [blockN]

lemma blockN_inl (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
    (blockN A).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) = (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp (-A) := by
  ext x <;> simp [blockN]

lemma alg_zero_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X : 𝔸) :
    (0:ℝ) • X = 0 := zero_smul ℝ X

lemma alg_one_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (X : 𝔸) :
    (1:ℝ) • X = X := one_smul ℝ X

lemma alg_neg_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (r : ℝ) (X : 𝔸) :
    (-r) • X = r • (-X) := by rw [neg_smul, smul_neg]

/-- the derivative identity used to compute `D₂μ(-s, s)` -/
lemma phiA_char (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (W : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (hW0 : W 0 = 0)
    (hW : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt W (NormedSpace.exp ((-r) • A)) r) : W 1 = phiA A := by
  let N := blockN A
  let Φ : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun r => (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    ((NormedSpace.exp (r • N)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  let Ψ : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun r => (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    ((NormedSpace.exp (r • N)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  have hE : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • N)) (NormedSpace.exp (r • N) * N) r :=
    fun r => hasDerivAt_exp_smul_const N r
  have hpost : ∀ (j : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) r, HasDerivAt
      (fun r : ℝ => (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp ((NormedSpace.exp (r • N)).comp j))
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp ((NormedSpace.exp (r • N) * N).comp j)) r := by
    intro j r
    have h1 := (hE r).clm_comp (hasDerivAt_const r j)
    have h2 := (hasDerivAt_const r (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).clm_comp h1
    convert h2 using 1
    simp
  have hΦ : ∀ r, HasDerivAt Φ (Ψ r) r := by
    intro r
    have := hpost (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) r
    convert this using 1
    simp only [Ψ]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, blockN_inr]
  have hΨ : ∀ r, HasDerivAt Ψ (-((Ψ r).comp A)) r := by
    intro r
    have := hpost (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) r
    convert this using 1
    simp only [Ψ]
    conv_rhs => rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, blockN_inl]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
  have hE1 : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A)) (A * NormedSpace.exp (r • A)) r :=
    fun r => hasDerivAt_exp_smul_const' A r
  have hE2 : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-A))) ((-A) * NormedSpace.exp (r • (-A))) r :=
    fun r => hasDerivAt_exp_smul_const' (-A) r
  have hE1' : ∀ r, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A)) (NormedSpace.exp (r • A) * A) r :=
    fun r => hasDerivAt_exp_smul_const A r
  have e0N : (0:ℝ) • N = 0 := zero_smul ℝ N
  have e0A : (0:ℝ) • A = 0 := zero_smul ℝ A
  have e0A' : (0:ℝ) • (-A) = 0 := zero_smul ℝ (-A)
  have e1N : (1:ℝ) • N = N := one_smul ℝ N
  -- `Ψ r ∘ exp (r A) = 1`
  have hΘ : ∀ r, (Ψ r).comp (NormedSpace.exp (r • A)) = 1 := by
    intro r
    have hd : ∀ r, HasDerivAt (fun r => (Ψ r).comp (NormedSpace.exp (r • A))) 0 r := by
      intro r
      have h1 := (hΨ r).clm_comp (hE1 r)
      convert h1 using 1
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
      abel
    have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) r 0
    simp only at hc
    rw [hc]
    simp only [Ψ, e0N, e0A, NormedSpace.exp_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  -- `exp (r A) ∘ exp (-r A) = 1`
  have hΘ2 : ∀ r : ℝ, (NormedSpace.exp (r • A)).comp (NormedSpace.exp (r • (-A))) = 1 := by
    intro r
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • A)).comp (NormedSpace.exp (r • (-A)))) 0 r := by
      intro r
      have h1 := (hE1' r).clm_comp (hE2 r)
      convert h1 using 1
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_assoc]
      abel
    have hc := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) r 0
    simp only at hc
    rw [hc]
    simp only [e0A, e0A', NormedSpace.exp_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  have hΨe : ∀ r, Ψ r = NormedSpace.exp ((-r) • A) := by
    intro r
    have e : (-r) • A = r • (-A) := (neg_smul r A).trans (smul_neg r A).symm
    rw [e]
    calc Ψ r = (Ψ r).comp ((NormedSpace.exp (r • A)).comp (NormedSpace.exp (r • (-A)))) := by
          rw [hΘ2 r]; rfl
      _ = NormedSpace.exp (r • (-A)) := by
          rw [← ContinuousLinearMap.comp_assoc, hΘ r]; rfl
  -- compare `W` and `Φ` on `[0, 1]`
  have hG : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => W r - Φ r) 0 r := by
    intro r hr
    have := (hW r hr).sub (hΦ r)
    rwa [hΨe r, sub_self] at this
  have hc := constant_of_has_deriv_right_zero (f := fun r => W r - Φ r) (a := 0) (b := 1)
    (fun r hr => (hG r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hG r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, e0N, NormedSpace.exp_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  rw [hW0, hΦ0, sub_zero, sub_eq_zero] at hc
  rw [hc]
  show (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp ((NormedSpace.exp ((1:ℝ) • N)).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) = phiA A
  rw [e1N]
  rfl

end p3

end OMAH5B
open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

lemma hasFDerivAt_comp_of_eq' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {g' : F →L[ℝ] G} {f' : E →L[ℝ] F} {x : E} {y : F}
    (hg : HasFDerivAt g g' y) (hf : HasFDerivAt f f' x) (h : f x = y) :
    HasFDerivAt (fun z => g (f z)) (g'.comp f') x := by
  subst h; exact hg.comp x hf

section p3b

variable {d : ℕ}

lemma analyticAt_phiA (ad : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) (z : (EuclideanSpace ℝ (Fin d))) :
    AnalyticAt ℝ (fun s => phiA (ad s)) z := by
  let Linl : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] (((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))) :=
    (ContinuousLinearMap.compL ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
      ((ContinuousLinearMap.compL ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  let N0 : ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  have hN : ∀ s, blockN (ad s) = Linl (-(ad s)) + N0 := by
    intro s
    rfl
  let Lpost : (((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))).flip (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  have h1 : AnalyticAt ℝ (fun s => Linl (-(ad s)) + N0) z :=
    ((Linl.comp (-ad)).analyticAt z).add analyticAt_const
  have h2 : AnalyticAt ℝ (fun s => NormedSpace.exp (Linl (-(ad s)) + N0)) z :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h1
  have h3 := (Lpost.analyticAt _).comp h2
  refine h3.congr (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, phiA, hN]
  rfl

set_option maxHeartbeats 4000000 in
theorem analytic_of_C1 (μ : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (ad : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) {ρ : ℝ} (hρ : 0 < ρ)
    (hC1 : ContDiffOn ℝ 1 μ (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ))
    (h0l : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (0, x) = x) (h0r : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (x, 0) = x)
    (hI1 : ∀ s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ r ∈ Icc (-2:ℝ) 2, ∀ h ∈ Icc (-2:ℝ) 2,
      μ (-((r + h) • s), (r + h) • (s + x)) =
        μ (NormedSpace.exp ((-h) • ad s) (μ (-(r • s), r • (s + x))), μ (-(h • s), h • (s + x))))
    (hI2a : ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (z, μ (-z, z + x)) = z + x)
    (hI2b : ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (-z, μ (z, x)) = x)
    (hI3 : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (x, z) = -μ (-z, -x))
    (hI4 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ t ∈ Icc (-2:ℝ) 2, ∀ h ∈ Icc (-2:ℝ) 2,
      μ ((t + h) • u, (t + h) • v) = μ (h • u, μ (μ (t • u, t • v), h • v))) :
    AnalyticAt ℝ μ 0 := by
  have hB : IsOpen (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) := isOpen_ball.prod isOpen_ball
  have h0ρ : (0:(EuclideanSpace ℝ (Fin d))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := mem_ball_self hρ
  have h00 : ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ⟨h0ρ, h0ρ⟩
  have hdiff : ∀ q ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, HasFDerivAt μ (fderiv ℝ μ q) q := fun q hq =>
    ((hC1.differentiableOn (by norm_num)).differentiableAt (hB.mem_nhds hq)).hasFDerivAt
  have hfc : ContinuousOn (fderiv ℝ μ) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ) :=
    hC1.continuousOn_fderiv_of_isOpen hB le_rfl
  obtain ⟨D2, hD2def⟩ : ∃ D2 : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))),
      ∀ q, D2 q = (fderiv ℝ μ q).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) := ⟨_, fun _ => rfl⟩
  have hD2 : ∀ x y, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      HasFDerivAt (fun y' => μ (x, y')) (D2 (x, y)) y := by
    intro x y hx hy
    rw [hD2def]
    exact HasFDerivAt.comp (f := fun y' : (EuclideanSpace ℝ (Fin d)) => (x, y')) y (hdiff (x, y) ⟨hx, hy⟩)
      (hasFDerivAt_prodMk_right x y)
  have hD1 : ∀ x y, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ →
      HasFDerivAt (fun x' => μ (x', y)) ((fderiv ℝ μ (x, y)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) x := by
    intro x y hx hy
    exact HasFDerivAt.comp (f := fun x' : (EuclideanSpace ℝ (Fin d)) => (x', y)) x (hdiff (x, y) ⟨hx, hy⟩)
      (hasFDerivAt_prodMk_left x y)
  have hneg : ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, μ (-z, z) = 0 := by
    intro z hz
    have := hI2b z hz 0 h0ρ
    rwa [h0r z hz] at this
  have hnb : ∀ {r : ℝ} {p : (EuclideanSpace ℝ (Fin d))}, p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r → -p ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r := fun hp => by simpa using hp
  have hfsplit : ∀ q ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, ∀ a b : (EuclideanSpace ℝ (Fin d)),
      fderiv ℝ μ q (a, b) = (fderiv ℝ μ q).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) a + D2 q b := by
    intro q _ a b
    have e : ((a, b) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) = (a, 0) + (0, b) := by simp
    rw [e, map_add, hD2def]
    rfl
  -- derivatives at the origin and on the axes
  have hD2y0 : ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ, D2 (0, y) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    intro y hy
    have h1 := hD2 0 y h0ρ hy
    have h2 : HasFDerivAt (fun y' : (EuclideanSpace ℝ (Fin d)) => μ (0, y')) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := by
      refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      exact h0l y' hy'
    exact h1.unique h2
  have hD1y : ∀ y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ,
      (fderiv ℝ μ (0, y)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) = D2 (-y, 0) := by
    intro y hy
    have h1 := hD1 0 y h0ρ hy
    have h2 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (-y, -x)) ((D2 (-y, 0)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) 0 :=
      hasFDerivAt_comp_of_eq' (hD2 (-y) 0 (hnb hy) h0ρ) ((hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).neg) (by simp)
    have h3 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (x, y)) (-((D2 (-y, 0)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) 0 := by
      refine h2.neg.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with x hx
      exact hI3 x hx y hy
    rw [h1.unique h3]
    simp
  have hF00 : ∀ a b : (EuclideanSpace ℝ (Fin d)), fderiv ℝ μ (0, 0) (a, b) = a + b := by
    intro a b
    rw [hfsplit (0, 0) ⟨h0ρ, h0ρ⟩, hD1y 0 h0ρ, hD2y0 0 h0ρ]
    have : D2 (-0, 0) = D2 (0, 0) := by rw [neg_zero]
    rw [this, hD2y0 0 h0ρ]
    rfl
  -- Step G: `D₂μ(-s, s) = phiA (ad s)`
  have hG : ∀ s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 4), D2 (-s, s) = phiA (ad s) := by
    intro s hs
    have hsn : ‖s‖ < ρ / 4 := mem_ball_zero_iff.1 hs
    have hrs : ∀ r ∈ Icc (-2:ℝ) 2, r • s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 2) := by
      intro r hr
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have : |r| ≤ 2 := abs_le.2 hr
      nlinarith [norm_nonneg s, abs_nonneg r]
    have hρ2 : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 2), x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := fun x hx =>
      ball_subset_ball (by linarith) hx
    have hs' : s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ball_subset_ball (by linarith) hs
    let W : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun r =>
      (fderiv ℝ μ (-(r • s), r • s)).comp (r • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have hψ : ∀ r ∈ Icc (-2:ℝ) 2, HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (-(r • s), r • (s + x))) (W r) 0 := by
      intro r hr
      have hg : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => ((-(r • s), r • (s + x)) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))))
          (r • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) 0 := by
        have h1 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => ((-(r • s), r • s) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) + (r • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) x)
            (r • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) 0 := (ContinuousLinearMap.hasFDerivAt _).const_add _
        convert h1 using 1
        funext x
        refine Prod.ext ?_ ?_ <;> simp [smul_add]
      exact hasFDerivAt_comp_of_eq' (hdiff _ ⟨hnb (hρ2 _ (hrs r hr)), hρ2 _ (hrs r hr)⟩) hg (by simp)
    have ei0 : (0:ℝ) • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) = 0 := zero_smul ℝ (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have ei1 : (1:ℝ) • ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := one_smul ℝ (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have es1 : (1:ℝ) • s = s := one_smul ℝ s
    have hW0 : W 0 = 0 := by
      simp only [W, ei0, ContinuousLinearMap.comp_zero]
    have hW1 : W 1 = D2 (-s, s) := by
      simp only [W, ei1, es1, hD2def]
    have hval : ∀ r ∈ Icc (-2:ℝ) 2, μ (-(r • s), r • (s + 0)) = 0 := by
      intro r hr
      rw [add_zero]; exact hneg _ (hρ2 _ (hrs r hr))
    have hfun : ∀ r ∈ Icc (-1:ℝ) 1, ∀ h ∈ Icc (-1:ℝ) 1,
        W (r + h) = (NormedSpace.exp ((-h) • ad s)).comp (W r) + W h := by
      intro r hr h hh
      have hr2 : r ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hh2 : h ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hrh2 : r + h ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hr.1, hh.1], by linarith [hr.2, hh.2]⟩
      set E := NormedSpace.exp ((-h) • ad s) with hE
      have hin : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => (E (μ (-(r • s), r • (s + x))), μ (-(h • s), h • (s + x))))
          ((E.comp (W r)).prod (W h)) 0 :=
        (E.hasFDerivAt.comp (0:(EuclideanSpace ℝ (Fin d))) (hψ r hr2)).prodMk (hψ h hh2)
      have hout := hasFDerivAt_comp_of_eq' (hdiff (0, 0) ⟨h0ρ, h0ρ⟩) hin
        (by simp only [hval r hr2, hval h hh2, map_zero])
      have hL := hψ (r + h) hrh2
      have hR : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (-((r + h) • s), (r + h) • (s + x)))
          ((fderiv ℝ μ (0, 0)).comp ((E.comp (W r)).prod (W h))) 0 := by
        refine hout.congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with x hx
        exact hI1 s hs' x hx r hr2 h hh2
      rw [hL.unique hR]
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hF00,
        ContinuousLinearMap.add_apply]
    have hWd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt W (NormedSpace.exp ((-r) • ad s)) r := by
      intro r hr
      rw [hasDerivAt_iff_tendsto_slope_zero]
      set Er := NormedSpace.exp ((-r) • ad s)
      have hr1 : r ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      have hpath : ContinuousAt (fun t : ℝ => ((-(t • s), t • s) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))) 0 := by fun_prop
      have hcont : ContinuousAt (fun t : ℝ => Er.comp ((fderiv ℝ μ (-(t • s), t • s)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))) 0 := by
        have h1 : ContinuousAt (fun t : ℝ => fderiv ℝ μ (-(t • s), t • s)) 0 :=
          ContinuousAt.comp_of_eq (f := fun t : ℝ => ((-(t • s), t • s) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))) (g := fderiv ℝ μ)
            (hfc.continuousAt (hB.mem_nhds h00)) hpath
            (show ((-((0:ℝ) • s), (0:ℝ) • s) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) = (0, 0) by simp)
        exact continuousAt_const.clm_comp (h1.clm_comp continuousAt_const)
      have hlim := hcont.tendsto
      have e0 : Er.comp ((fderiv ℝ μ (-((0:ℝ) • s), (0:ℝ) • s)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) = Er := by
        have : ((-((0:ℝ) • s), (0:ℝ) • s) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) = (0, 0) := by simp
        rw [this, ← hD2def, hD2y0 0 h0ρ]; rfl
      rw [e0] at hlim
      refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
      have hev : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ Icc (-1:ℝ) 1 ∧ t ≠ 0 := by
        refine (eventually_nhdsWithin_of_eventually_nhds ?_).and self_mem_nhdsWithin
        filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with t ht
        exact ht
      filter_upwards [hev] with t ht
      have := hfun t ht.1 r hr1
      rw [add_comm t r] at this
      rw [this, add_sub_cancel_right]
      simp only [W, ContinuousLinearMap.comp_smul, smul_smul, inv_mul_cancel₀ ht.2, one_smul]
      rfl
    have := phiA_char (ad s) W hW0 hWd
    rw [← hW1, this]
  -- inverses
  have hunit : ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 4), Ring.inverse (phiA (ad z)) = D2 (z, 0) := by
    intro z hz
    have hz' : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ball_subset_ball (by linarith) hz
    have hzz : z + 0 = z := add_zero z
    have hin1 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (-z, z + x)) (D2 (-z, z)) 0 :=
      hasFDerivAt_comp_of_eq' (hD2 (-z) z (hnb hz') hz') ((hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).const_add z)
        (by simp)
    have hA : (D2 (z, 0)).comp (D2 (-z, z)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      have h1 := hasFDerivAt_comp_of_eq' (hD2 z 0 hz' h0ρ) hin1
        (show μ (-z, z + 0) = 0 by rw [hzz, hneg z hz'])
      have h2 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (z, μ (-z, z + x))) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
        refine ((hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).const_add z).congr_of_eventuallyEq ?_
        · filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with x hx
          exact hI2a z hz' x hx
      have h3 := h1.unique h2
      simpa using h3
    have hB2 : (D2 (-z, z)).comp (D2 (z, 0)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      have h1 := hasFDerivAt_comp_of_eq' (hD2 (-z) z (hnb hz') hz') (hD2 z 0 hz' h0ρ)
        (by rw [h0r z hz'])
      have h2 : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin d)) => μ (-z, μ (z, x))) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
        refine (hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ] with x hx
        exact hI2b z hz' x hx
      exact h1.unique h2
    let u : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))ˣ := ⟨D2 (-z, z), D2 (z, 0), hB2, hA⟩
    rw [← hG z hz]
    exact Ring.inverse_unit u
  -- the analytic vector field
  let Lfst : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.compL ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  let Lsnd : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.compL ℝ ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  let F : (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := fun z =>
    Lfst (Ring.inverse (phiA (ad (-z)))) + Lsnd (Ring.inverse (phiA (ad z)))
  have hphi0 : phiA (ad 0) = ((1 : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))ˣ) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := by
    rw [← hG 0 (mem_ball_self (by linarith)), neg_zero, hD2y0 0 h0ρ]; rfl
  have hFan : AnalyticAt ℝ F 0 := by
    have hinv := analyticAt_inverse (𝕜 := ℝ) (1 : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))ˣ)
    have a1 : AnalyticAt ℝ (fun z : (EuclideanSpace ℝ (Fin d)) => Ring.inverse (phiA (ad z))) 0 :=
      AnalyticAt.comp_of_eq hinv (analyticAt_phiA ad 0) hphi0
    have a2 : AnalyticAt ℝ (fun z : (EuclideanSpace ℝ (Fin d)) => Ring.inverse (phiA (ad (-z)))) 0 := by
      have := AnalyticAt.comp_of_eq a1 (analyticAt_id.neg (x := (0:(EuclideanSpace ℝ (Fin d))))) (by simp)
      exact this
    exact ((Lfst.analyticAt _).comp a2).add ((Lsnd.analyticAt _).comp a1)
  -- the radial ODE
  have hcont0 : ContinuousAt μ (0, 0) := hC1.continuousOn.continuousAt (hB.mem_nhds h00)
  have hμ00 : μ (0, 0) = 0 := h0l 0 h0ρ
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (hcont0.preimage_mem_nhds (ball_mem_nhds (μ (0, 0)) (by linarith : (0:ℝ) < ρ / 4)))
  rw [hμ00] at hηsub
  set rv := min η ρ / 4 with hrv
  have hrvpos : 0 < rv := by positivity
  have hrvη : rv ≤ η / 4 := by rw [hrv]; have := min_le_left η ρ; linarith
  have hrvρ : rv ≤ ρ / 4 := by rw [hrv]; have := min_le_right η ρ; linarith
  refine OMAH5Ode.analyticAt_of_radial_ode (X := (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) (Z := (EuclideanSpace ℝ (Fin d))) (F := F) (z_fn := μ) hrvpos hFan
    hμ00 ?_ ?_
  · refine hC1.continuousOn.mono ?_
    intro p hp
    rw [← ball_prod_same] at hp
    exact ⟨ball_subset_ball (by linarith) hp.1, ball_subset_ball (by linarith) hp.2⟩
  intro p hp t ht
  rw [← ball_prod_same] at hp
  obtain ⟨hu, hv⟩ := hp
  set u := p.1
  set v := p.2
  have ht2 : t ∈ Icc (-2:ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htabs : |t| ≤ 1.5 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
  have hsm : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) rv, t • w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) η ∧ t • w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := by
    intro w hw
    have hw' : ‖w‖ < rv := mem_ball_zero_iff.1 hw
    have : ‖t • w‖ < 2 * rv := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg w, abs_nonneg t]
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  have huρ : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ball_subset_ball (by linarith) hu
  have hvρ : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ball_subset_ball (by linarith) hv
  set y := μ (t • u, t • v) with hy
  have hy4 : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 4) := by
    have : ((t • u, t • v) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) ∈ ball ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) η := by
      rw [← ball_prod_same]; exact ⟨(hsm u hu).1, (hsm v hv).1⟩
    exact hηsub this
  have hyρ : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ := ball_subset_ball (by linarith) hy4
  have hny4 : -y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (ρ / 4) := hnb hy4
  -- derivative of `Γ h = μ (h • u, μ (y, h • v))` at `0`
  have hinner : HasDerivAt (fun h : ℝ => μ (y, h • v)) (D2 (y, 0) v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => h • v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hD2 y 0 hyρ h0ρ) h1 (by simp)
  have hpair : HasDerivAt (fun h : ℝ => ((h • u, μ (y, h • v)) : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)))) (u, D2 (y, 0) v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => h • u) u 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const u
    exact h1.prodMk hinner
  have hΓ : HasDerivAt (fun h : ℝ => μ (h • u, μ (y, h • v))) (fderiv ℝ μ (0, y) (u, D2 (y, 0) v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hdiff (0, y) ⟨h0ρ, hyρ⟩) hpair
      (by simp only [zero_smul]; rw [h0r y hyρ])
  have hval : fderiv ℝ μ (0, y) (u, D2 (y, 0) v) = F y p := by
    rw [hfsplit (0, y) ⟨h0ρ, hyρ⟩, hD1y y hyρ, hD2y0 y hyρ]
    simp only [F, Lfst, Lsnd, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
    rw [hunit (-y) hny4, hunit y hy4]
  rw [hval] at hΓ
  have hΓ' : HasDerivAt (fun s : ℝ => μ ((s - t) • u, μ (y, (s - t) • v))) (F y p) t :=
    HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  refine hΓ'.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by linarith [ht.1] : t - 1 < t) (by linarith : t < t + 1)] with s hs
  have hst : s - t ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := hI4 u huρ v hvρ t ht2 (s - t) hst
  rw [add_sub_cancel] at this
  exact this

end p3b

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

/-- the data of hypothesis `H2` -/
structure Ctx (d : ℕ) (H : Type) [Group H] [TopologicalSpace H] where
  φ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin d))
  r : ℝ
  hr : 0 < r
  h1 : (1 : H) ∈ φ.source
  hφ1 : φ 1 = 0
  hball : ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ φ.target
  hpar : ∀ (v : EuclideanSpace ℝ (Fin d)) (s t : ℝ),
    s • v ∈ ball 0 r → t • v ∈ ball 0 r → (s + t) • v ∈ ball 0 r →
    φ.symm ((s + t) • v) = φ.symm (s • v) * φ.symm (t • v)
  hT : ∀ u v : EuclideanSpace ℝ (Fin d),
    u ∈ ball 0 r → v ∈ ball 0 r → u + v ∈ ball 0 r →
    Tendsto (fun k : ℕ => (φ.symm ((k : ℝ)⁻¹ • u) * φ.symm ((k : ℝ)⁻¹ • v)) ^ k) atTop
      (𝓝 (φ.symm (u + v)))

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable (C : Ctx d H)

/-- the inverse chart -/
noncomputable def E : (EuclideanSpace ℝ (Fin d)) → H := C.φ.symm

lemma E_zero : C.E 0 = 1 := by
  simp only [E]; rw [← C.hφ1, C.φ.left_inv C.h1]

lemma E_mem {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.E x ∈ C.φ.source :=
  C.φ.map_target (C.hball hx)

lemma φ_E {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.φ (C.E x) = x :=
  C.φ.right_inv (C.hball hx)

lemma E_φ {g : H} (hg : g ∈ C.φ.source) : C.E (C.φ g) = g := C.φ.left_inv hg

lemma E_inj {x y : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (h : C.E x = C.E y) :
    x = y := by
  rw [← C.φ_E hx, ← C.φ_E hy, h]

lemma E_contAt {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : ContinuousAt C.E x :=
  C.φ.continuousAt_symm (C.hball hx)

lemma E_contOn : ContinuousOn C.E (ball (0:(EuclideanSpace ℝ (Fin d))) C.r) := fun _ hx =>
  (C.E_contAt hx).continuousWithinAt

lemma E_add {v : (EuclideanSpace ℝ (Fin d))} {s t : ℝ} (hs : s • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (ht : t • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r)
    (hst : (s + t) • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.E ((s + t) • v) = C.E (s • v) * C.E (t • v) :=
  C.hpar v s t hs ht hst

lemma norm_mono_ball {x : (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : b • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    a • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
  rw [mem_ball_zero_iff, norm_smul] at hx ⊢
  rw [Real.norm_of_nonneg ha]
  rw [Real.norm_of_nonneg (ha.trans hab)] at hx
  nlinarith [norm_nonneg x]

lemma E_nat (x : (EuclideanSpace ℝ (Fin d))) : ∀ n : ℕ, ((n : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r → C.E ((n : ℝ) • x) = C.E x ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [C.E_zero]
  | succ n ih =>
    intro h
    have hn : ((n : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
      C.norm_mono_ball (by positivity) (by push_cast; linarith) h
    have h1 : ((1 : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
      C.norm_mono_ball (by norm_num) (by push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) h
    have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [e] at h ⊢
    rw [C.E_add hn h1 h, ih hn, one_smul, pow_succ]

lemma E_neg {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.E (-x) = (C.E x)⁻¹ := by
  have h1 : ((-1 : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by simpa using hx
  have h2 : ((1 : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by simpa using hx
  have h3 : ((-1 + 1 : ℝ) • x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by simp [C.hr]
  have := C.E_add h1 h2 h3
  simp only [neg_add_cancel, zero_smul, C.E_zero, neg_smul, one_smul] at this
  exact eq_inv_of_mul_eq_one_left this.symm

/-- Trotter along the powers of two -/
lemma hT2 {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (huv : u + v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    Tendsto (fun n : ℕ => (C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) ^ (2 ^ n)) atTop
      (𝓝 (C.E (u + v))) := by
  have := (C.hT u v hu hv huv).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  refine this.congr (fun n => ?_)
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  rfl

lemma pow2_smul_mem {x : (EuclideanSpace ℝ (Fin d))} {n : ℕ} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : ((2:ℝ) ^ n)⁻¹ • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
  C.norm_mono_ball (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (by simpa using hx)

/-- `E (2^n x) = E x ^ (2^n)` -/
lemma E_pow2 (x : (EuclideanSpace ℝ (Fin d))) (n : ℕ) (h : ((2:ℝ) ^ n) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    C.E (((2:ℝ) ^ n) • x) = C.E x ^ (2 ^ n) := by
  have := C.E_nat x (2 ^ n) (by simpa using h)
  simpa using this

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable (C : Ctx d H)

lemma half_ball {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)) : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
  ball_subset_ball (by linarith [C.hr]) hx

lemma two_half_ball {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)) : (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_two]; linarith

lemma add_half_ball {x y : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)) (hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)) :
    x + y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
  rw [mem_ball_zero_iff] at hx hy ⊢
  linarith [norm_add_le x y]

lemma E_two {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (h2 : (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    C.E ((2:ℝ) • x) = C.E x * C.E x := by
  have h1 : (1:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by simpa using hx
  have := C.E_add (s := 1) (t := 1) h1 h1 (by rw [show (1:ℝ) + 1 = 2 by norm_num]; exact h2)
  norm_num at this
  exact this

lemma conj_good_exists (g : H) : ∃ ε > 0, ε ≤ C.r ∧ ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε,
    g * C.E v * g⁻¹ ∈ C.φ.source ∧ C.φ (g * C.E v * g⁻¹) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) := by
  have hU : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) ∈ 𝓝 (1:H) :=
    (C.φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨C.h1, by
      simp only [mem_preimage, C.hφ1]; exact mem_ball_self (by linarith [C.hr])⟩
  have hc : ContinuousAt (fun v => g * C.E v * g⁻¹) 0 :=
    (continuousAt_const.mul (C.E_contAt (mem_ball_self C.hr))).mul continuousAt_const
  have hU' : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) ∈ 𝓝 (g * C.E 0 * g⁻¹) := by
    rw [C.E_zero, mul_one, mul_inv_cancel]; exact hU
  have hpre := hc.preimage_mem_nhds hU'
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨min ε C.r, lt_min hε C.hr, min_le_right _ _, fun v hv => ?_⟩
  exact hsub (ball_subset_ball (min_le_left _ _) hv)

lemma conj_linear (g : H) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ C.r)
    (hgood : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε,
      g * C.E v * g⁻¹ ∈ C.φ.source ∧ C.φ (g * C.E v * g⁻¹) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)) :
    ∃ A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)), ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε,
      g * C.E v * g⁻¹ = C.E (A v) ∧ A v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) := by
  obtain ⟨f, hfdef⟩ : ∃ f : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ v, f v = C.φ (g * C.E v * g⁻¹) := ⟨_, fun _ => rfl⟩
  have hEf : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε, C.E (f v) = g * C.E v * g⁻¹ := fun v hv => by
    rw [hfdef]; exact C.E_φ (hgood v hv).1
  have hfr : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε, f v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) := fun v hv => by
    rw [hfdef]; exact (hgood v hv).2
  have hεR : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε, v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := fun v hv => ball_subset_ball hεr hv
  have hdbl : ∀ v, v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε → (2:ℝ) • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε → f ((2:ℝ) • v) = (2:ℝ) • f v := by
    intro v hv h2v
    apply C.E_inj (C.half_ball (hfr _ h2v)) (C.two_half_ball (hfr v hv))
    rw [hEf _ h2v, C.E_two (C.half_ball (hfr v hv)) (C.two_half_ball (hfr v hv)), hEf v hv,
      C.E_two (hεR v hv) (hεR _ h2v)]
    group
  have hhalf : ∀ n : ℕ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε, f (((2:ℝ) ^ n)⁻¹ • v) = ((2:ℝ) ^ n)⁻¹ • f v := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      have hw : ((2:ℝ) ^ (n + 1))⁻¹ • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [mem_ball_zero_iff] at hv
        have : ((2:ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg v]
      have h2w : (2:ℝ) • (((2:ℝ) ^ (n + 1))⁻¹ • v) = ((2:ℝ) ^ n)⁻¹ • v := by
        rw [smul_smul, pow_succ]; congr 1; field_simp
      have hn : ((2:ℝ) ^ n)⁻¹ • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [mem_ball_zero_iff] at hv
        have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg v]
      have := hdbl _ hw (by rw [h2w]; exact hn)
      rw [h2w, ih v hv] at this
      have e : f (((2:ℝ) ^ (n + 1))⁻¹ • v) = (2:ℝ)⁻¹ • (((2:ℝ) ^ n)⁻¹ • f v) := by
        rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
      rw [e, smul_smul, pow_succ, mul_inv]
      ring_nf
  have hadd : ∀ u v, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε → u + v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε →
      f (u + v) = f u + f v := by
    intro u v hu hv huv
    have h1 := C.hT2 (hεR u hu) (hεR v hv) (hεR _ huv)
    have hconj : Continuous (fun x : H => g * x * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h2 := (hconj.tendsto _).comp h1
    have h3 : ∀ n : ℕ, (fun x : H => g * x * g⁻¹)
        ((C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) ^ (2 ^ n)) =
        (C.E (((2:ℝ) ^ n)⁻¹ • f u) * C.E (((2:ℝ) ^ n)⁻¹ • f v)) ^ (2 ^ n) := by
      intro n
      have hun : ((2:ℝ) ^ n)⁻¹ • u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [mem_ball_zero_iff] at hu
        have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg u]
      have hvn : ((2:ℝ) ^ n)⁻¹ • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [mem_ball_zero_iff] at hv
        have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg v]
      simp only
      rw [← conj_pow]
      congr 1
      have e : g * (C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) * g⁻¹ =
          (g * C.E (((2:ℝ) ^ n)⁻¹ • u) * g⁻¹) * (g * C.E (((2:ℝ) ^ n)⁻¹ • v) * g⁻¹) := by group
      rw [e, ← hEf _ hun, ← hEf _ hvn, hhalf n u hu, hhalf n v hv]
    have h2' : Tendsto (fun n : ℕ => (C.E (((2:ℝ) ^ n)⁻¹ • f u) * C.E (((2:ℝ) ^ n)⁻¹ • f v)) ^ (2 ^ n))
        atTop (𝓝 (g * C.E (u + v) * g⁻¹)) := h2.congr h3
    have h4 := C.hT2 (C.half_ball (hfr u hu)) (C.half_ball (hfr v hv))
      (C.add_half_ball (hfr u hu) (hfr v hv))
    have := tendsto_nhds_unique h2' h4
    rw [← hEf _ huv] at this
    exact C.E_inj (C.half_ball (hfr _ huv)) (C.add_half_ball (hfr u hu) (hfr v hv)) this
  have hcont : ContinuousOn f (ball (0:(EuclideanSpace ℝ (Fin d))) ε) := by
    have h1 : ContinuousOn (fun v => g * C.E v * g⁻¹) (ball (0:(EuclideanSpace ℝ (Fin d))) ε) :=
      (continuousOn_const.mul (C.E_contOn.mono (ball_subset_ball hεr))).mul continuousOn_const
    refine (C.φ.continuousOn.comp h1 (fun v hv => (hgood v hv).1)).congr ?_
    intro v _; exact hfdef v
  obtain ⟨A, hA⟩ := exists_clm_of_local_additive f hε hcont hadd
  refine ⟨A, fun v hv => ⟨?_, ?_⟩⟩
  · rw [← hA v hv, hEf v hv]
  · rw [← hA v hv]; exact hfr v hv

lemma Ad_exists (g : H) : ∃ A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)), ∀ᶠ v in 𝓝 (0:(EuclideanSpace ℝ (Fin d))), g * C.E v * g⁻¹ = C.E (A v) := by
  obtain ⟨ε, hε, hεr, hgood⟩ := C.conj_good_exists g
  obtain ⟨A, hA⟩ := C.conj_linear g hε hεr hgood
  exact ⟨A, Filter.mem_of_superset (ball_mem_nhds 0 hε) (fun v hv => (hA v hv).1)⟩

/-- the adjoint action -/
noncomputable def Ad (g : H) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := Classical.choose (C.Ad_exists g)

lemma Ad_spec (g : H) : ∀ᶠ v in 𝓝 (0:(EuclideanSpace ℝ (Fin d))), g * C.E v * g⁻¹ = C.E (C.Ad g v) :=
  Classical.choose_spec (C.Ad_exists g)

lemma clm_tendsto_zero (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) : Tendsto A (𝓝 (0:(EuclideanSpace ℝ (Fin d)))) (𝓝 0) := by
  simpa using A.continuous.tendsto (0:(EuclideanSpace ℝ (Fin d)))

lemma Ad_unique {g : H} {A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))} (hA : ∀ᶠ v in 𝓝 (0:(EuclideanSpace ℝ (Fin d))), g * C.E v * g⁻¹ = C.E (A v)) :
    C.Ad g = A := by
  apply clm_eq_of_eventually
  filter_upwards [hA, C.Ad_spec g, clm_tendsto_zero A (ball_mem_nhds 0 C.hr),
    clm_tendsto_zero (C.Ad g) (ball_mem_nhds 0 C.hr)] with v h1 h2 h3 h4
  exact C.E_inj h4 h3 (h2.symm.trans h1)

lemma Ad_mul (g h : H) : C.Ad (g * h) = C.Ad g * C.Ad h := by
  apply C.Ad_unique
  filter_upwards [C.Ad_spec h, (clm_tendsto_zero (C.Ad h)).eventually (C.Ad_spec g)] with v h1 h2
  calc (g * h) * C.E v * (g * h)⁻¹ = g * (h * C.E v * h⁻¹) * g⁻¹ := by group
    _ = g * C.E (C.Ad h v) * g⁻¹ := by rw [h1]
    _ = C.E (C.Ad g (C.Ad h v)) := h2
    _ = C.E ((C.Ad g * C.Ad h) v) := rfl

lemma Ad_one : C.Ad 1 = 1 := C.Ad_unique (Eventually.of_forall fun v => by simp)

lemma Ad_uniform : ∃ W ∈ 𝓝 (1:H), ∃ ε > 0, ε ≤ C.r ∧ ∀ g ∈ W, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε,
    g * C.E v * g⁻¹ = C.E (C.Ad g v) ∧ C.Ad g v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) := by
  have hU : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) ∈ 𝓝 (1:H) :=
    (C.φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨C.h1, by
      simp only [mem_preimage, C.hφ1]; exact mem_ball_self (by linarith [C.hr])⟩
  have hc : ContinuousAt (fun p : H × (EuclideanSpace ℝ (Fin d)) => p.1 * C.E p.2 * p.1⁻¹) (1, 0) :=
    (continuousAt_fst.mul ((C.E_contAt (mem_ball_self C.hr)).comp (f := Prod.snd)
      (x := ((1:H), (0:(EuclideanSpace ℝ (Fin d))))) continuousAt_snd)).mul
      continuousAt_fst.inv
  have hU' : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) ∈ 𝓝 ((1:H) * C.E 0 * (1:H)⁻¹) := by
    simp only [C.E_zero, mul_one, inv_one]; exact hU
  have hpre := hc.preimage_mem_nhds hU'
  obtain ⟨W, hW, S, hS, hsub⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨W, hW, min ε C.r, lt_min hε C.hr, min_le_right _ _, fun g hg => ?_⟩
  have hgood : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (min ε C.r),
      g * C.E v * g⁻¹ ∈ C.φ.source ∧ C.φ (g * C.E v * g⁻¹) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2) := fun v hv =>
    hsub (mk_mem_prod hg (hεS (ball_subset_ball (min_le_left _ _) hv)))
  obtain ⟨A, hA⟩ := C.conj_linear g (lt_min hε C.hr) (min_le_right _ _) hgood
  have hAd : C.Ad g = A :=
    C.Ad_unique (Filter.mem_of_superset (ball_mem_nhds 0 (lt_min hε C.hr)) (fun v hv => (hA v hv).1))
  intro v hv
  rw [hAd]
  exact hA v hv

lemma Ad_contAt_one : ContinuousAt C.Ad 1 := by
  obtain ⟨W, hW, ε, hε, hεr, hWε⟩ := C.Ad_uniform
  rw [continuousAt_clm_apply]
  intro y
  set η : ℝ := ε / (2 * (‖y‖ + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hηy : η • y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hηpos.le, hη]
    have h1 : ‖y‖ < ‖y‖ + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  have hmem : (1:H) * C.E (η • y) * (1:H)⁻¹ ∈ C.φ.source := by
    simpa using C.E_mem (ball_subset_ball hεr hηy)
  have hc1 : ContinuousAt (fun g : H => g * C.E (η • y) * g⁻¹) 1 :=
    (continuousAt_id.mul continuousAt_const).mul continuousAt_id.inv
  have h2 : ContinuousAt (fun g : H => C.φ (g * C.E (η • y) * g⁻¹)) 1 :=
    ContinuousAt.comp_of_eq (C.φ.continuousAt hmem) hc1 (by simp)
  have hcont : ContinuousAt (fun g : H => η⁻¹ • C.φ (g * C.E (η • y) * g⁻¹)) 1 :=
    h2.const_smul η⁻¹
  refine hcont.congr ?_
  filter_upwards [hW] with g hg
  have h := (hWε g hg _ hηy)
  rw [h.1, C.φ_E (C.half_ball h.2), map_smul, smul_smul, inv_mul_cancel₀ hηpos.ne', one_smul]

lemma Ad_contAt (g : H) : ContinuousAt C.Ad g := by
  have e : C.Ad = fun x => C.Ad g * C.Ad (g⁻¹ * x) := by
    funext x; rw [← C.Ad_mul, mul_inv_cancel_left]
  rw [e]
  exact continuousAt_const.mul (ContinuousAt.comp_of_eq C.Ad_contAt_one
    (continuousAt_const.mul continuousAt_id) (by simp))

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

section explog

variable {d : ℕ}

lemma exp_hasStrict : HasStrictFDerivAt (NormedSpace.exp : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))))
    ((ContinuousLinearEquiv.refl ℝ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) :
      ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) 0 :=
  hasStrictFDerivAt_exp_zero (𝕂 := ℝ)

/-- `exp` as a local homeomorphism near `0` -/
noncomputable def expPH : OpenPartialHomeomorph ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :=
  (exp_hasStrict (d := d)).toOpenPartialHomeomorph NormedSpace.exp

lemma expPH_coe : ((expPH (d := d) : OpenPartialHomeomorph ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) :
    ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) = NormedSpace.exp := rfl

lemma expPH_zero_mem : (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ∈ (expPH (d := d)).source :=
  (exp_hasStrict (d := d)).mem_toOpenPartialHomeomorph_source

lemma expPH_one_mem : (1 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ∈ (expPH (d := d)).target := by
  have := (exp_hasStrict (d := d)).image_mem_toOpenPartialHomeomorph_target
  rwa [NormedSpace.exp_zero] at this

lemma log_one : (expPH (d := d)).symm (1 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) = 0 := by
  have := (expPH (d := d)).left_inv (expPH_zero_mem (d := d))
  rw [expPH_coe, NormedSpace.exp_zero] at this
  exact this

lemma log_hasFDerivAt : HasFDerivAt (expPH (d := d)).symm (ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))))
    (1 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := by
  have h := ((exp_hasStrict (d := d)).to_localInverse).hasFDerivAt
  rw [NormedSpace.exp_zero] at h
  exact h

lemma log_contDiffAt : ContDiffAt ℝ 3 (expPH (d := d)).symm (1 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := by
  have hf : ContDiffAt ℝ 3 (NormedSpace.exp : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))).contDiffAt
  have hf' : HasFDerivAt (NormedSpace.exp : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))))
      ((ContinuousLinearEquiv.refl ℝ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) :
        ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) 0 := (exp_hasStrict (d := d)).hasFDerivAt
  have h := hf.to_localInverse hf' (by norm_num)
  rw [NormedSpace.exp_zero] at h
  exact h

/-- the Lie product formula along powers of two -/
lemma lie_product (A B : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n : ℕ => (NormedSpace.exp (((2:ℝ) ^ n)⁻¹ • A) * NormedSpace.exp (((2:ℝ) ^ n)⁻¹ • B)) ^ (2 ^ n))
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  letI : NormedAlgebra ℚ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := NormedAlgebra.restrictScalars ℚ ℝ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))
  let P := expPH (d := d)
  let γ : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun t => (NormedSpace.exp (t • A)).comp (NormedSpace.exp (t • B))
  have e0A : (0:ℝ) • A = 0 := zero_smul ℝ A
  have e0B : (0:ℝ) • B = 0 := zero_smul ℝ B
  have hEA : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (NormedSpace.exp ((0:ℝ) • A) * A) 0 :=
    hasDerivAt_exp_smul_const A 0
  have hEB : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0:ℝ) • B) * B) 0 :=
    hasDerivAt_exp_smul_const B 0
  have hγ0 : γ 0 = 1 := by
    simp only [γ, e0A, e0B, NormedSpace.exp_zero]; rfl
  have hγ : HasDerivAt γ (A + B) 0 := by
    have h1 := hEA.clm_comp hEB
    convert h1 using 1
    simp only [e0A, e0B, NormedSpace.exp_zero, one_mul]
    rfl
  have hγc : ContinuousAt γ 0 := hγ.continuousAt
  let F : ℝ → (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := fun t => P.symm (γ t)
  have hF : HasDerivAt F (A + B) 0 := by
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (log_hasFDerivAt (d := d)) hγ hγ0.symm
  have hF0 : F 0 = 0 := by simp only [F, hγ0]; exact log_one (d := d)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hF)
  have htn : Tendsto (fun n : ℕ => ((2:ℝ) ^ n)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by simp⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h1 := hslope.comp htn
  -- `2^n • F (2^-n) → A + B`
  have h2 : Tendsto (fun n : ℕ => ((2:ℝ) ^ n) • F (((2:ℝ) ^ n)⁻¹)) atTop (𝓝 (A + B)) := by
    refine h1.congr (fun n => ?_)
    simp only [Function.comp_apply, zero_add, hF0, sub_zero, inv_inv]
  have h3 := ((NormedSpace.exp_continuous (𝔸 := (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))).tendsto _).comp h2
  have hγt : ∀ᶠ n : ℕ in atTop, γ (((2:ℝ) ^ n)⁻¹) ∈ P.target := by
    have : Tendsto (fun n : ℕ => γ (((2:ℝ) ^ n)⁻¹)) atTop (𝓝 1) := by
      rw [← hγ0]
      exact hγc.tendsto.comp (tendsto_nhdsWithin_iff.1 htn).1
    exact this (P.open_target.mem_nhds (expPH_one_mem (d := d)))
  refine h3.congr' ?_
  filter_upwards [hγt] with n hn
  simp only [Function.comp_apply]
  have hexpF : NormedSpace.exp (F (((2:ℝ) ^ n)⁻¹)) = γ (((2:ℝ) ^ n)⁻¹) := P.right_inv hn
  have e : ((2:ℝ) ^ n) • F (((2:ℝ) ^ n)⁻¹) = (2 ^ n : ℕ) • F (((2:ℝ) ^ n)⁻¹) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl
  rw [e, NormedSpace.exp_nsmul, hexpF]
  rfl

end explog

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable (C : Ctx d H)

/-- `Ad` as a monoid homomorphism -/
noncomputable def AdH : H →* ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) where
  toFun := C.Ad
  map_one' := C.Ad_one
  map_mul' := C.Ad_mul

theorem ad_exists : ∃ ad : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))), ∃ ρa > 0, ρa ≤ C.r ∧
    ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, C.Ad (C.E v) = NormedSpace.exp (ad v) := by
  letI : NormedAlgebra ℚ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := NormedAlgebra.restrictScalars ℚ ℝ ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))
  let P := expPH (d := d)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 P.open_source 0 (expPH_zero_mem (d := d))
  have h0r := mem_ball_self (x := (0:(EuclideanSpace ℝ (Fin d)))) C.hr
  have haC : ContinuousAt (fun v => C.Ad (C.E v)) 0 := (C.Ad_contAt _).comp (C.E_contAt h0r)
  have ha0 : C.Ad (C.E 0) = 1 := by rw [C.E_zero, C.Ad_one]
  have hlogc : ContinuousAt P.symm 1 := P.continuousAt_symm (expPH_one_mem (d := d))
  have hℓc : ContinuousAt (fun v => P.symm (C.Ad (C.E v))) 0 :=
    ContinuousAt.comp_of_eq hlogc haC ha0
  have hℓ0 : P.symm (C.Ad (C.E 0)) = 0 := by rw [ha0]; exact log_one (d := d)
  have hev1 : ∀ᶠ v in 𝓝 (0:(EuclideanSpace ℝ (Fin d))), C.Ad (C.E v) ∈ P.target :=
    haC (show P.target ∈ 𝓝 (C.Ad (C.E 0)) by rw [ha0]; exact P.open_target.mem_nhds (expPH_one_mem (d := d)))
  have hev2 : ∀ᶠ v in 𝓝 (0:(EuclideanSpace ℝ (Fin d))), P.symm (C.Ad (C.E v)) ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) :=
    hℓc (show ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) ∈ 𝓝 (P.symm (C.Ad (C.E 0))) by
      rw [hℓ0]; exact ball_mem_nhds _ (by linarith))
  obtain ⟨ρ0, hρ0, hsub⟩ := Metric.mem_nhds_iff.1 (hev1.and hev2)
  set ρa := min ρ0 C.r with hρa
  have hρapos : 0 < ρa := lt_min hρ0 C.hr
  have hρar : ρa ≤ C.r := min_le_right _ _
  have hgood : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, C.Ad (C.E v) ∈ P.target ∧
      P.symm (C.Ad (C.E v)) ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) := fun v hv =>
    hsub (ball_subset_ball (min_le_left _ _) hv)
  have hρR : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := fun v hv => ball_subset_ball hρar hv
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))), ∀ v, ℓ v = P.symm (C.Ad (C.E v)) := ⟨_, fun _ => rfl⟩
  have hexpℓ : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, NormedSpace.exp (ℓ v) = C.Ad (C.E v) := fun v hv => by
    rw [hℓ]; exact P.right_inv (hgood v hv).1
  have hℓs : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, ℓ v ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) := fun v hv => by
    rw [hℓ]; exact (hgood v hv).2
  have hsrc : ∀ X ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ, X ∈ P.source := fun X hX => hδsub hX
  have hhalfδ : ∀ X ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2), X ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ := fun X hX =>
    ball_subset_ball (by linarith) hX
  have hsumδ : ∀ X Y, X ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) → Y ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (δ / 2) →
      X + Y ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ := by
    intro X Y hX hY
    rw [mem_ball_zero_iff] at hX hY ⊢
    linarith [norm_add_le X Y]
  have hinj : ∀ X Y, X ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ → Y ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ →
      NormedSpace.exp X = NormedSpace.exp Y → X = Y := fun X Y hX hY h =>
    P.injOn (hsrc X hX) (hsrc Y hY) h
  have hAdE : ∀ (s t : ℝ) (v : (EuclideanSpace ℝ (Fin d))), s • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r → t • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r →
      (s + t) • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r →
      C.Ad (C.E ((s + t) • v)) = C.Ad (C.E (s • v)) * C.Ad (C.E (t • v)) := by
    intro s t v hs ht hst
    rw [C.E_add hs ht hst, C.Ad_mul]
  -- doubling
  have hdbl : ∀ v, v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa → (2:ℝ) • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa → ℓ ((2:ℝ) • v) = (2:ℝ) • ℓ v := by
    intro v hv h2v
    have e2 : (2:ℝ) • ℓ v = ℓ v + ℓ v := two_smul ℝ (ℓ v)
    apply hinj _ _ (hhalfδ _ (hℓs _ h2v)) (by rw [e2]; exact hsumδ _ _ (hℓs v hv) (hℓs v hv))
    rw [hexpℓ _ h2v, e2, NormedSpace.exp_add_of_commute (Commute.refl _), hexpℓ v hv]
    have h1 : (1:ℝ) • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by simpa using hρR v hv
    have := hAdE 1 1 v h1 h1 (by rw [show (1:ℝ) + 1 = 2 by norm_num]; exact hρR _ h2v)
    rw [show (1:ℝ) + 1 = 2 by norm_num, one_smul] at this
    exact this
  have hsmall : ∀ n : ℕ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, ((2:ℝ) ^ n)⁻¹ • v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa := by
    intro n v hv
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [mem_ball_zero_iff] at hv
    have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    nlinarith [norm_nonneg v]
  have hhalf : ∀ n : ℕ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, ℓ (((2:ℝ) ^ n)⁻¹ • v) = ((2:ℝ) ^ n)⁻¹ • ℓ v := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      have hw := hsmall (n + 1) v hv
      have h2w : (2:ℝ) • (((2:ℝ) ^ (n + 1))⁻¹ • v) = ((2:ℝ) ^ n)⁻¹ • v := by
        rw [smul_smul, pow_succ]; congr 1; field_simp
      have := hdbl _ hw (by rw [h2w]; exact hsmall n v hv)
      rw [h2w, ih v hv] at this
      have e : ℓ (((2:ℝ) ^ (n + 1))⁻¹ • v) = (2:ℝ)⁻¹ • (((2:ℝ) ^ n)⁻¹ • ℓ v) := by
        rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
      rw [e, smul_smul, pow_succ, mul_inv]
      ring_nf
  -- additivity
  have hadd : ∀ u v, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa → u + v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa →
      ℓ (u + v) = ℓ u + ℓ v := by
    intro u v hu hv huv
    have h1 := C.hT2 (hρR u hu) (hρR v hv) (hρR _ huv)
    have h2 := (C.Ad_contAt (C.E (u + v))).tendsto.comp h1
    have h3 : ∀ n : ℕ, (C.Ad ∘ fun n : ℕ => (C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) ^ (2 ^ n)) n =
        (NormedSpace.exp (((2:ℝ) ^ n)⁻¹ • ℓ u) * NormedSpace.exp (((2:ℝ) ^ n)⁻¹ • ℓ v)) ^ (2 ^ n) := by
      intro n
      simp only [Function.comp_apply]
      have hm := map_pow C.AdH (C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) (2 ^ n)
      rw [map_mul] at hm
      change C.Ad _ = _
      change C.Ad _ = (C.Ad _ * C.Ad _) ^ (2 ^ n) at hm
      rw [hm, ← hexpℓ _ (hsmall n u hu), ← hexpℓ _ (hsmall n v hv), hhalf n u hu, hhalf n v hv]
    have h4 := lie_product (ℓ u) (ℓ v)
    have := tendsto_nhds_unique (h2.congr h3) h4
    rw [← hexpℓ _ huv] at this
    exact hinj _ _ (hhalfδ _ (hℓs _ huv)) (hsumδ _ _ (hℓs u hu) (hℓs v hv)) this
  have hcont : ContinuousOn ℓ (ball (0:(EuclideanSpace ℝ (Fin d))) ρa) := by
    intro v hv
    have hc : ContinuousAt (fun v => P.symm (C.Ad (C.E v))) v :=
      ContinuousAt.comp_of_eq (P.continuousAt_symm (hgood v hv).1)
        ((C.Ad_contAt _).comp (C.E_contAt (hρR v hv))) rfl
    exact (hc.congr (Eventually.of_forall fun w => (hℓ w).symm)).continuousWithinAt
  obtain ⟨ad, had⟩ := exists_clm_of_local_additive ℓ hρapos hcont hadd
  refine ⟨ad, ρa, hρapos, hρar, fun v hv => ?_⟩
  rw [← had v hv, hexpℓ v hv]

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

section linalg

variable {d : ℕ}

lemma lam_exists (ad : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) :
    ∃ lam : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] (EuclideanSpace ℝ (Fin d)), ∀ w, ad (lam (ad w)) = ad w := by
  let f : (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := ad.toLinearMap
  haveI : Module.Free ℝ (LinearMap.range f) := Module.Free.of_divisionRing ℝ (LinearMap.range f)
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let lamL : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d)) := g.comp (Submodule.projectionOnto (LinearMap.range f) q hq)
  refine ⟨LinearMap.toContinuousLinearMap lamL, fun w => ?_⟩
  have hmem : ad w ∈ LinearMap.range f := ⟨w, rfl⟩
  have h1 : Submodule.projectionOnto (LinearMap.range f) q hq (ad w) = ⟨ad w, hmem⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨ad w, hmem⟩
  have h2 := congrArg (fun T => ((T ⟨ad w, hmem⟩ : LinearMap.range f) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) hg
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  show ad (g (Submodule.projectionOnto (LinearMap.range f) q hq (ad w))) = ad w
  rw [h1]
  exact h2

end linalg

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- all the auxiliary data -/
structure World (C : Ctx d H) where
  ad : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))
  ρa : ℝ
  hρa : 0 < ρa
  hρar : ρa ≤ C.r
  had : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρa, C.Ad (C.E v) = NormedSpace.exp (ad v)
  lam : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) →L[ℝ] (EuclideanSpace ℝ (Fin d))
  hlam : ∀ w, ad (lam (ad w)) = ad w
  W : Set H
  hW : W ∈ 𝓝 (1:H)
  εW : ℝ
  hεW : 0 < εW
  hεWr : εW ≤ C.r
  hWconj : ∀ g ∈ W, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) εW,
    g * C.E v * g⁻¹ = C.E (C.Ad g v) ∧ C.Ad g v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 2)
  ρW : ℝ
  hρW : 0 < ρW
  hρWE : ∀ z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρW, C.E z ∈ W
  δ : ℝ
  hδ : 0 < δ
  hδsub : ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) δ ⊆ (expPH (d := d)).source

variable (C : Ctx d H)

lemma world_exists : Nonempty (World C) := by
  obtain ⟨ad, ρa, hρa, hρar, had⟩ := C.ad_exists
  obtain ⟨lam, hlam⟩ := lam_exists ad
  obtain ⟨W, hW, εW, hεW, hεWr, hWconj⟩ := C.Ad_uniform
  have hEc : ContinuousAt C.E 0 := C.E_contAt (mem_ball_self C.hr)
  have hpre : C.E ⁻¹' W ∈ 𝓝 (0:(EuclideanSpace ℝ (Fin d))) := hEc.preimage_mem_nhds (by rw [C.E_zero]; exact hW)
  obtain ⟨ρW, hρW, hρWsub⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 (expPH (d := d)).open_source 0 expPH_zero_mem
  exact ⟨⟨ad, ρa, hρa, hρar, had, lam, hlam, W, hW, εW, hεW, hεWr,
    fun g hg v hv => hWconj g hg v hv, ρW, hρW, fun z hz => hρWsub hz, δ, hδ, hδsub⟩⟩

variable {C}
variable (Wd : World C)

namespace World

/-- the master radius -/
noncomputable def Rg : ℝ :=
  min (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1)) / 2

lemma Rg_pos : 0 < Wd.Rg := by
  unfold Rg
  have := C.hr; have := Wd.hρa; have := Wd.hεW; have := Wd.hρW; have := Wd.hδ
  have : 0 < Wd.δ / (‖Wd.ad‖ + 1) := by positivity
  positivity

lemma Rg_le_r : Wd.Rg ≤ C.r / 2 := by
  unfold Rg
  have h := min_le_left (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1))
  have h2 := min_le_left (min C.r Wd.ρa) (min Wd.εW Wd.ρW)
  have h3 := min_le_left C.r Wd.ρa
  linarith

lemma Rg_le_ρa : Wd.Rg ≤ Wd.ρa := by
  unfold Rg
  have h := min_le_left (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1))
  have h2 := min_le_left (min C.r Wd.ρa) (min Wd.εW Wd.ρW)
  have h3 := min_le_right C.r Wd.ρa
  have : 0 < Wd.ρa := Wd.hρa
  linarith

lemma Rg_le_εW : Wd.Rg ≤ Wd.εW := by
  unfold Rg
  have h := min_le_left (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1))
  have h2 := min_le_right (min C.r Wd.ρa) (min Wd.εW Wd.ρW)
  have h3 := min_le_left Wd.εW Wd.ρW
  have : 0 < Wd.εW := Wd.hεW
  linarith

lemma Rg_le_ρW : Wd.Rg ≤ Wd.ρW := by
  unfold Rg
  have h := min_le_left (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1))
  have h2 := min_le_right (min C.r Wd.ρa) (min Wd.εW Wd.ρW)
  have h3 := min_le_right Wd.εW Wd.ρW
  have : 0 < Wd.ρW := Wd.hρW
  linarith

lemma ad_small {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) : Wd.ad x ∈ ball (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) Wd.δ := by
  have hR : Wd.Rg ≤ Wd.δ / (‖Wd.ad‖ + 1) := by
    unfold Rg
    have h := min_le_right (min (min C.r Wd.ρa) (min Wd.εW Wd.ρW)) (Wd.δ / (‖Wd.ad‖ + 1))
    have : 0 < Wd.δ / (‖Wd.ad‖ + 1) := by have := Wd.hδ; positivity
    linarith
  rw [mem_ball_zero_iff] at hx ⊢
  have h1 := Wd.ad.le_opNorm x
  have h2 : ‖x‖ < Wd.δ / (‖Wd.ad‖ + 1) := lt_of_lt_of_le hx hR
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [norm_nonneg Wd.ad, norm_nonneg x]

lemma mem_r {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
  ball_subset_ball (by linarith [Wd.Rg_le_r, C.hr]) hx

lemma mem_ρa {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.ρa :=
  ball_subset_ball Wd.Rg_le_ρa hx

/-- conjugation by `E z` for small `z` -/
lemma conj_E {z v : (EuclideanSpace ℝ (Fin d))} (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) :
    C.E z * C.E v * (C.E z)⁻¹ = C.E (NormedSpace.exp (Wd.ad z) v) := by
  have hg : C.E z ∈ Wd.W := Wd.hρWE z (ball_subset_ball Wd.Rg_le_ρW hz)
  rw [(Wd.hWconj _ hg v (ball_subset_ball Wd.Rg_le_εW hv)).1, Wd.had z (Wd.mem_ρa hz)]

lemma smul_mem_Rg {x : (EuclideanSpace ℝ (Fin d))} {t : ℝ} (ht : |t| ≤ 1) (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) :
    t • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg := by
  rw [mem_ball_zero_iff] at hx
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg t]

/-- central elements -/
lemma central_comm {z y : (EuclideanSpace ℝ (Fin d))} (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) (hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg)
    (hz0 : Wd.ad z = 0) : Commute (C.E z) (C.E y) := by
  have := Wd.conj_E hz hy
  rw [hz0, NormedSpace.exp_zero] at this
  have h2 : C.E z * C.E y = C.E y * C.E z := by
    calc C.E z * C.E y = (C.E z * C.E y * (C.E z)⁻¹) * C.E z := by group
      _ = C.E y * C.E z := by rw [this]; rfl
  exact h2

lemma central_shift {z y : (EuclideanSpace ℝ (Fin d))} (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) (hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg)
    (hzy : z + y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (hz0 : Wd.ad z = 0) : C.E z * C.E y = C.E (z + y) := by
  have h1 := C.hT2 (Wd.mem_r hz) (Wd.mem_r hy) hzy
  have h2 : ∀ n : ℕ, (C.E (((2:ℝ) ^ n)⁻¹ • z) * C.E (((2:ℝ) ^ n)⁻¹ • y)) ^ (2 ^ n) = C.E z * C.E y := by
    intro n
    have hn : |((2:ℝ) ^ n)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hzn := Wd.smul_mem_Rg hn hz
    have hyn := Wd.smul_mem_Rg hn hy
    have hc : Commute (C.E (((2:ℝ) ^ n)⁻¹ • z)) (C.E (((2:ℝ) ^ n)⁻¹ • y)) :=
      Wd.central_comm hzn hyn (by rw [map_smul, hz0]; exact smul_zero (A := (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (((2:ℝ) ^ n)⁻¹))
    have hz' : ((2:ℝ) ^ n) • (((2:ℝ) ^ n)⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have hy' : ((2:ℝ) ^ n) • (((2:ℝ) ^ n)⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hc.mul_pow, ← C.E_pow2 _ n (by rw [hz']; exact Wd.mem_r hz),
      ← C.E_pow2 _ n (by rw [hy']; exact Wd.mem_r hy), hz', hy']
  have h3 : Tendsto (fun n : ℕ => (C.E (((2:ℝ) ^ n)⁻¹ • z) * C.E (((2:ℝ) ^ n)⁻¹ • y)) ^ (2 ^ n)) atTop
      (𝓝 (C.E z * C.E y)) := by
    simp only [h2]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h3 h1

end World

/-- the group law read in the chart -/
noncomputable def mu (p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) := C.φ (C.E p.1 * C.E p.2)

lemma mu_small {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, κ ≤ ε ∧ ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ,
    C.E u * C.E v ∈ C.φ.source ∧ C.mu (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ε := by
  have hU : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) ε ∈ 𝓝 (1:H) :=
    (C.φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨C.h1, by
      simp only [mem_preimage, C.hφ1]; exact mem_ball_self hε⟩
  have h0r := mem_ball_self (x := (0:(EuclideanSpace ℝ (Fin d)))) C.hr
  have hc : ContinuousAt (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => C.E p.1 * C.E p.2) (0, 0) :=
    ((C.E_contAt h0r).comp (f := Prod.fst) (x := ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d))))) continuousAt_fst).mul
      ((C.E_contAt h0r).comp (f := Prod.snd) (x := ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d))))) continuousAt_snd)
  have hU' : C.φ.source ∩ C.φ ⁻¹' ball (0:(EuclideanSpace ℝ (Fin d))) ε ∈ 𝓝 (C.E 0 * C.E 0) := by
    rw [C.E_zero, mul_one]; exact hU
  have hpre := hc.preimage_mem_nhds hU'
  obtain ⟨κ, hκ, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨min κ ε, lt_min hκ hε, min_le_right _ _, fun u hu v hv => ?_⟩
  have : (u, v) ∈ ball ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) κ := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hu, ball_subset_ball (min_le_left _ _) hv⟩
  exact hsub this

lemma E_mu {u v : (EuclideanSpace ℝ (Fin d))} (h : C.E u * C.E v ∈ C.φ.source) : C.E (C.mu (u, v)) = C.E u * C.E v :=
  C.E_φ h

lemma mu_cont {κ : ℝ} (hκr : κ ≤ C.r) (hgood : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ,
    C.E u * C.E v ∈ C.φ.source) : ContinuousOn C.mu (ball (0:(EuclideanSpace ℝ (Fin d))) κ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) κ) := by
  have h1 : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => C.E p.1 * C.E p.2) (ball (0:(EuclideanSpace ℝ (Fin d))) κ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) κ) :=
    ((C.E_contOn.mono (ball_subset_ball hκr)).comp continuousOn_fst (fun p hp => hp.1)).mul
      ((C.E_contOn.mono (ball_subset_ball hκr)).comp continuousOn_snd (fun p hp => hp.2))
  exact C.φ.continuousOn.comp h1 (fun p hp => hgood p.1 hp.1 p.2 hp.2)

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {C : Ctx d H} (Wd : World C)

namespace World

/-- the smooth part of the group law -/
noncomputable def Mf (p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) :=
  p.1 + p.2 + Wd.lam ((expPH (d := d)).symm (NormedSpace.exp (Wd.ad p.1) * NormedSpace.exp (Wd.ad p.2))
    - Wd.ad p.1 - Wd.ad p.2)

/-- the projection `λ ∘ ad` -/
noncomputable def Pr : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) := Wd.lam.comp Wd.ad

/-- the central part of the group law -/
noncomputable def cf (p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) := C.mu p - Wd.Mf p

lemma ad_Pr (x : (EuclideanSpace ℝ (Fin d))) : Wd.ad (Wd.Pr x) = Wd.ad x := Wd.hlam x

lemma Pr_idem (x : (EuclideanSpace ℝ (Fin d))) : Wd.Pr (Wd.Pr x) = Wd.Pr x := by
  show Wd.lam (Wd.ad (Wd.lam (Wd.ad x))) = Wd.lam (Wd.ad x)
  rw [Wd.hlam]

lemma ad_Q (x : (EuclideanSpace ℝ (Fin d))) : Wd.ad (x - Wd.Pr x) = 0 := by
  rw [map_sub, ad_Pr, sub_self]

lemma Pr_Q (x : (EuclideanSpace ℝ (Fin d))) : Wd.Pr (x - Wd.Pr x) = 0 := by
  rw [map_sub, Pr_idem, sub_self]

/-- a good radius -/
def Good (κ : ℝ) : Prop := κ ≤ Wd.Rg / 4 ∧ ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ,
    C.E u * C.E v ∈ C.φ.source ∧ C.mu (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg

lemma κ_Rg {κ : ℝ} (hg : Wd.Good κ) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg :=
  ball_subset_ball (by linarith [Wd.Rg_pos, hg.1]) hx

lemma κ_r {κ : ℝ} (hg : Wd.Good κ) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r :=
  Wd.mem_r (Wd.κ_Rg hg hx)

lemma log_formula {κ : ℝ} (hg : Wd.Good κ) {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) :
    (expPH (d := d)).symm (NormedSpace.exp (Wd.ad u) * NormedSpace.exp (Wd.ad v)) = Wd.ad (C.mu (u, v)) := by
  have hm := (hg.2 u hu v hv).2
  have h1 : NormedSpace.exp (Wd.ad (C.mu (u, v))) = NormedSpace.exp (Wd.ad u) * NormedSpace.exp (Wd.ad v) := by
    rw [← Wd.had _ (Wd.mem_ρa hm), ← Wd.had _ (Wd.mem_ρa (Wd.κ_Rg hg hu)),
      ← Wd.had _ (Wd.mem_ρa (Wd.κ_Rg hg hv)), C.E_mu (hg.2 u hu v hv).1, C.Ad_mul]
  rw [← h1]
  exact (expPH (d := d)).left_inv (Wd.hδsub (Wd.ad_small hm))

lemma M_formula {κ : ℝ} (hg : Wd.Good κ) {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) :
    Wd.Mf (u, v) = u + v + Wd.Pr (C.mu (u, v) - u - v) := by
  simp only [Mf]
  rw [Wd.log_formula hg hu hv]
  simp only [Pr, ContinuousLinearMap.comp_apply, map_sub]

lemma c_formula {κ : ℝ} (hg : Wd.Good κ) {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) :
    Wd.cf (u, v) = (C.mu (u, v) - u - v) - Wd.Pr (C.mu (u, v) - u - v) := by
  simp only [cf]
  rw [Wd.M_formula hg hu hv]
  abel

lemma ad_cf {κ : ℝ} (hg : Wd.Good κ) {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) : Wd.ad (Wd.cf (u, v)) = 0 := by
  rw [Wd.c_formula hg hu hv, ad_Q]

lemma Pr_cf {κ : ℝ} (hg : Wd.Good κ) {u v : (EuclideanSpace ℝ (Fin d))} (hu : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hv : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) : Wd.Pr (Wd.cf (u, v)) = 0 := by
  rw [Wd.c_formula hg hu hv, Pr_Q]

lemma mu_assoc {κ : ℝ} (hg : Wd.Good κ) {x y z : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hy : y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ)
    (hxy : C.mu (x, y) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hyz : C.mu (y, z) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) :
    C.mu (C.mu (x, y), z) = C.mu (x, C.mu (y, z)) := by
  show C.φ (C.E (C.mu (x, y)) * C.E z) = C.φ (C.E x * C.E (C.mu (y, z)))
  rw [C.E_mu (hg.2 x hx y hy).1, C.E_mu (hg.2 y hy z hz).1, mul_assoc]

/-- left shift by a central element -/
lemma mu_shift_left {κ : ℝ} (hg : Wd.Good κ) {m w z : (EuclideanSpace ℝ (Fin d))} (hm : m ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hw : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ)
    (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) (hz0 : Wd.ad z = 0) (hmz : m + z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r)
    (hmwz : C.mu (m, w) + z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    C.mu (m + z, w) = C.mu (m, w) + z := by
  have h1 : C.E (m + z) = C.E z * C.E m := by
    rw [add_comm] at hmz ⊢
    exact (Wd.central_shift hz (Wd.κ_Rg hg hm) hmz hz0).symm
  have h2 : C.E z * C.E (C.mu (m, w)) = C.E (C.mu (m, w) + z) := by
    rw [add_comm] at hmwz ⊢
    exact Wd.central_shift hz (hg.2 m hm w hw).2 hmwz hz0
  show C.φ (C.E (m + z) * C.E w) = _
  rw [h1, mul_assoc, ← C.E_mu (hg.2 m hm w hw).1, h2, C.φ_E hmwz]

/-- right shift by a central element -/
lemma mu_shift_right {κ : ℝ} (hg : Wd.Good κ) {m w z : (EuclideanSpace ℝ (Fin d))} (hm : m ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) (hw : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ)
    (hz : z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg) (hz0 : Wd.ad z = 0) (hwz : w + z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r)
    (hmwz : C.mu (m, w) + z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    C.mu (m, w + z) = C.mu (m, w) + z := by
  have h1 : C.E (w + z) = C.E w * C.E z := by
    rw [add_comm] at hwz ⊢
    rw [← Wd.central_shift hz (Wd.κ_Rg hg hw) hwz hz0]
    exact (Wd.central_comm hz (Wd.κ_Rg hg hw) hz0)
  have h2 : C.E (C.mu (m, w)) * C.E z = C.E (C.mu (m, w) + z) := by
    rw [add_comm] at hmwz ⊢
    rw [← Wd.central_shift hz (hg.2 m hm w hw).2 hmwz hz0]
    exact (Wd.central_comm hz (hg.2 m hm w hw).2 hz0).symm
  show C.φ (C.E m * C.E (w + z)) = _
  rw [h1, ← mul_assoc, ← C.E_mu (hg.2 m hm w hw).1, h2, C.φ_E hmwz]

lemma mu_zero_left {w : (EuclideanSpace ℝ (Fin d))} (hw : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.mu (0, w) = w := by
  show C.φ (C.E 0 * C.E w) = w
  rw [C.E_zero, one_mul, C.φ_E hw]

lemma mu_zero_right {w : (EuclideanSpace ℝ (Fin d))} (hw : w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.mu (w, 0) = w := by
  show C.φ (C.E w * C.E 0) = w
  rw [C.E_zero, mul_one, C.φ_E hw]

lemma mu_neg_self {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.mu (-x, x) = 0 := by
  show C.φ (C.E (-x) * C.E x) = 0
  rw [C.E_neg hx, inv_mul_cancel, C.hφ1]

lemma mu_self_neg {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) : C.mu (x, -x) = 0 := by
  show C.φ (C.E x * C.E (-x)) = 0
  rw [C.E_neg hx, mul_inv_cancel, C.hφ1]

lemma mu_two {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) (h2x : (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r) :
    C.mu (x, x) = (2:ℝ) • x := by
  show C.φ (C.E x * C.E x) = _
  rw [← C.E_two hx h2x, C.φ_E h2x]


end World

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {C : Ctx d H} (Wd : World C)

namespace World

lemma good_exists : ∃ κ > 0, Wd.Good κ := by
  obtain ⟨κ0, hκ0, hκ0R, hκ0g⟩ := C.mu_small Wd.Rg_pos
  refine ⟨min κ0 (Wd.Rg / 4), lt_min hκ0 (by linarith [Wd.Rg_pos]), min_le_right _ _, ?_⟩
  intro u hu v hv
  exact hκ0g u (ball_subset_ball (min_le_left _ _) hu) v (ball_subset_ball (min_le_left _ _) hv)

lemma good_mono {κ κ' : ℝ} (hg : Wd.Good κ) (h : κ' ≤ κ) : Wd.Good κ' :=
  ⟨h.trans hg.1, fun u hu v hv => hg.2 u (ball_subset_ball h hu) v (ball_subset_ball h hv)⟩

lemma exp_contDiff : ContDiff ℝ 3 (NormedSpace.exp : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) :=
  contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt

lemma Mf_smooth : ∃ ρ3 > 0, ContDiffOn ℝ 3 Wd.Mf (ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3) := by
  obtain ⟨U, hU, hUs⟩ := (log_contDiffAt (d := d)).contDiffOn (m := 3) le_rfl (by simp)
  let G : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) := fun p => NormedSpace.exp (Wd.ad p.1) * NormedSpace.exp (Wd.ad p.2)
  have hGs : ContDiff ℝ 3 G := by
    have h1 : ContDiff ℝ 3 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => NormedSpace.exp (Wd.ad p.1)) :=
      (exp_contDiff (d := d)).comp (Wd.ad.contDiff.comp contDiff_fst)
    have h2 : ContDiff ℝ 3 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => NormedSpace.exp (Wd.ad p.2)) :=
      (exp_contDiff (d := d)).comp (Wd.ad.contDiff.comp contDiff_snd)
    exact h1.mul h2
  have hG0 : G (0, 0) = 1 := by simp [G]
  have hpre : G ⁻¹' U ∈ 𝓝 ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) :=
    hGs.continuous.continuousAt.preimage_mem_nhds (by rw [hG0]; exact hU)
  obtain ⟨ρ3, hρ3, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨ρ3, hρ3, ?_⟩
  have hlogG : ContDiffOn ℝ 3 (fun p => (expPH (d := d)).symm (G p)) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3) :=
    hUs.comp hGs.contDiffOn (fun p hp => hsub (by rw [← ball_prod_same]; exact hp))
  have h1 : ContDiffOn ℝ 3 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => p.1 + p.2 +
      Wd.lam ((expPH (d := d)).symm (G p) - Wd.ad p.1 - Wd.ad p.2)) (ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3) := by
    refine (contDiffOn_fst.add contDiffOn_snd).add ?_
    refine Wd.lam.contDiff.comp_contDiffOn ?_
    exact (hlogG.sub (Wd.ad.contDiff.comp contDiff_fst).contDiffOn).sub
      (Wd.ad.contDiff.comp contDiff_snd).contDiffOn
  exact h1

theorem decomp : ∃ κ > 0, Wd.Good κ ∧ ∃ ρS > 0, ρS ≤ κ ∧
    ContDiffOn ℝ 3 Wd.Mf (ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS) ∧
    (∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, C.mu (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ) ∧
    ∃ ρ' > 0, ρ' ≤ ρS ∧ ∃ b : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ContinuousOn b (ball (0:(EuclideanSpace ℝ (Fin d))) ρ') ∧
      (∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ', (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' → b ((2:ℝ) • x) = (2:ℝ) • b x) ∧
      ContDiffOn ℝ 1 (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => Wd.cf p - (b p.1 + b p.2 - b (Wd.Mf p)))
        (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') := by
  obtain ⟨κ, hκ, hg⟩ := Wd.good_exists
  obtain ⟨κ2, hκ2, hκ2κ, hκ2g⟩ := C.mu_small hκ
  obtain ⟨ρ3, hρ3, hMs⟩ := Wd.Mf_smooth
  set ρS := min κ2 ρ3 with hρS
  have hρSpos : 0 < ρS := lt_min hκ2 hρ3
  have hρSκ : ρS ≤ κ := (min_le_left _ _).trans hκ2κ
  have hMc : ContDiffOn ℝ 3 Wd.Mf (ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS) :=
    hMs.mono (prod_mono (ball_subset_ball (min_le_right _ _)) (ball_subset_ball (min_le_right _ _)))
  have hκb : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun x hx => ball_subset_ball hρSκ hx
  have hmuκ : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, C.mu (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun u hu v hv =>
    (hκ2g u (ball_subset_ball (min_le_left _ _) hu) v (ball_subset_ball (min_le_left _ _) hv)).2
  have hr : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := fun x hx => Wd.κ_r hg hx
  have hRg : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg := fun x hx => Wd.κ_Rg hg hx
  have hκRg : κ ≤ Wd.Rg / 4 := hg.1
  have hRgr : Wd.Rg ≤ C.r / 2 := Wd.Rg_le_r
  have hRgpos := Wd.Rg_pos
  -- the identities for `Mf`
  have hM0l : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (0, w) = w := by
    intro w hw
    rw [Wd.M_formula hg (mem_ball_self hκ) (hκb w hw), mu_zero_left (C := C) (hr w (hκb w hw))]
    simp
  have hM0r : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (w, 0) = w := by
    intro w hw
    rw [Wd.M_formula hg (hκb w hw) (mem_ball_self hκ), mu_zero_right (C := C) (hr w (hκb w hw))]
    simp
  have hMinv : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (-x, x) = 0 ∧ Wd.Mf (x, -x) = 0 := by
    intro x hx
    have hx' := hκb x hx
    have hnx : -x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := by simpa using hx'
    constructor
    · rw [Wd.M_formula hg hnx hx', mu_neg_self (C := C) (hr x hx')]; simp
    · rw [Wd.M_formula hg hx' hnx, mu_self_neg (C := C) (hr x hx')]; simp
  have h2r : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, (2:ℝ) • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_two]; linarith
  have hM2 : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (x, x) = (2:ℝ) • x := by
    intro x hx
    have hx' := hκb x hx
    rw [Wd.M_formula hg hx' hx', mu_two (C := C) (hr x hx') (h2r x hx'), two_smul]
    simp
  -- the central part
  have hcf_small : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ →
      -Wd.cf (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg ∧ Wd.ad (-Wd.cf (u, v)) = 0 := by
    intro u hu v hv hM
    refine ⟨?_, by rw [map_neg, Wd.ad_cf hg (hκb u hu) (hκb v hv), neg_zero]⟩
    have h1 := hmuκ u hu v hv
    rw [mem_ball_zero_iff] at h1 hM ⊢
    simp only [cf, neg_sub]
    calc ‖Wd.Mf (u, v) - C.mu (u, v)‖ ≤ ‖Wd.Mf (u, v)‖ + ‖C.mu (u, v)‖ := norm_sub_le _ _
      _ < Wd.Rg := by linarith
  have hsum_r : ∀ y z : (EuclideanSpace ℝ (Fin d)), y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg → z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg → y + z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
    intro y z hy hz
    rw [mem_ball_zero_iff] at hy hz ⊢
    linarith [norm_add_le y z]
  -- shifting the first argument of `mu` by `-cf`
  have hshiftL : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ,
      Wd.Mf (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ →
      C.mu (Wd.Mf (u, v), w) = C.mu (C.mu (u, v), w) - Wd.cf (u, v) := by
    intro u hu v hv w hw hM
    obtain ⟨hs1, hs2⟩ := hcf_small u hu v hv hM
    have e : Wd.Mf (u, v) = C.mu (u, v) + -Wd.cf (u, v) := by simp [cf]
    rw [e, Wd.mu_shift_left hg (hmuκ u hu v hv) hw hs1 hs2 (by rw [← e]; exact hr _ hM)
      (hsum_r _ _ (hg.2 _ (hmuκ u hu v hv) w hw).2 hs1), sub_eq_add_neg]
  have hshiftR : ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ,
      Wd.Mf (v, w) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ →
      C.mu (u, Wd.Mf (v, w)) = C.mu (u, C.mu (v, w)) - Wd.cf (v, w) := by
    intro v hv w hw u hu hM
    obtain ⟨hs1, hs2⟩ := hcf_small v hv w hw hM
    have e : Wd.Mf (v, w) = C.mu (v, w) + -Wd.cf (v, w) := by simp [cf]
    rw [e, Wd.mu_shift_right hg hu (hmuκ v hv w hw) hs1 hs2 (by rw [← e]; exact hr _ hM)
      (hsum_r _ _ (hg.2 u hu _ (hmuκ v hv w hw)).2 hs1), sub_eq_add_neg]
  have hMass : ∀ x y z, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → y ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → z ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS →
      Wd.Mf (x, y) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → Wd.Mf (y, z) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS →
      Wd.Mf (Wd.Mf (x, y), z) = Wd.Mf (x, Wd.Mf (y, z)) := by
    intro x y z hx hy hz hxy hyz
    have hx' := hκb x hx; have hy' := hκb y hy; have hz' := hκb z hz
    have hT := Wd.mu_assoc hg hx' hy' hz' (hmuκ x hx y hy) (hmuκ y hy z hz)
    rw [Wd.M_formula hg (hκb _ hxy) hz', Wd.M_formula hg hx' (hκb _ hyz),
      hshiftL x hx y hy z hz' (hκb _ hxy), hshiftR y hy z hz x hx' (hκb _ hyz), hT,
      Wd.c_formula hg hx' hy', Wd.c_formula hg hy' hz',
      Wd.M_formula hg hx' hy', Wd.M_formula hg hy' hz']
    simp only [map_sub, map_add, Pr_idem]
    abel
  have hmucont : ContinuousOn C.mu (ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS) := by
    refine (C.mu_cont (κ := ρS) (hρSκ.trans (by linarith)) ?_)
    intro u hu v hv; exact (hg.2 u (hκb u hu) v (hκb v hv)).1
  have hc : ContinuousOn Wd.cf (ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS) :=
    hmucont.sub hMc.continuousOn
  have hcoc : ∀ u v w, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS →
      Wd.Mf (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS → Wd.Mf (v, w) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS →
      Wd.cf (u, v) + Wd.cf (Wd.Mf (u, v), w) = Wd.cf (v, w) + Wd.cf (u, Wd.Mf (v, w)) := by
    intro u v w hu hv hw huv hvw
    have hu' := hκb u hu; have hv' := hκb v hv; have hw' := hκb w hw
    have hT := Wd.mu_assoc hg hu' hv' hw' (hmuκ u hu v hv) (hmuκ v hv w hw)
    have e1 : Wd.cf (Wd.Mf (u, v), w) = (C.mu (Wd.Mf (u, v), w) - Wd.Mf (u, v) - w) -
        Wd.Pr (C.mu (Wd.Mf (u, v), w) - Wd.Mf (u, v) - w) := Wd.c_formula hg (hκb _ huv) hw'
    have e2 : Wd.cf (u, Wd.Mf (v, w)) = (C.mu (u, Wd.Mf (v, w)) - u - Wd.Mf (v, w)) -
        Wd.Pr (C.mu (u, Wd.Mf (v, w)) - u - Wd.Mf (v, w)) := Wd.c_formula hg hu' (hκb _ hvw)
    rw [e1, e2, hshiftL u hu v hv w hw' (hκb _ huv), hshiftR v hv w hw u hu' (hκb _ hvw), hT]
    have f1 : Wd.Mf (u, v) = C.mu (u, v) - Wd.cf (u, v) := by simp [cf]
    have f2 : Wd.Mf (v, w) = C.mu (v, w) - Wd.cf (v, w) := by simp [cf]
    rw [f1, f2, Wd.c_formula hg hu' hv', Wd.c_formula hg hv' hw']
    simp only [map_sub, map_add, Pr_idem]
    abel
  have hcuu : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.cf (u, u) = 0 := by
    intro u hu
    simp only [cf]
    rw [hM2 u hu, mu_two (C := C) (hr u (hκb u hu)) (h2r u (hκb u hu)), sub_self]
  have hc0 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.cf (u, 0) = 0 ∧ Wd.cf (0, u) = 0 := by
    intro u hu
    simp only [cf]
    rw [hM0r u hu, hM0l u hu, mu_zero_right (C := C) (hr u (hκb u hu)), mu_zero_left (C := C) (hr u (hκb u hu)),
      sub_self]
    exact ⟨rfl, rfl⟩
  obtain ⟨ρ', hρ', hρ'S, b, hbc, hb2, hΦ⟩ := stage2 Wd.Mf Wd.cf hρSpos hMc hM0l hM0r hMass hMinv hM2
    hc hcoc hcuu hc0
  exact ⟨κ, hκ, hg, ρS, hρSpos, hρSκ, hMc, hmuκ, ρ', hρ', hρ'S, b, hbc, hb2, hΦ⟩

end World

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

lemma lim_pow2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} (hf : HasFDerivAt f L 0) (hf0 : f 0 = 0) (p : E) :
    Tendsto (fun n : ℕ => ((2:ℝ) ^ n) • f (((2:ℝ) ^ n)⁻¹ • p)) atTop (𝓝 (L p)) := by
  have hc : Tendsto (fun n : ℕ => ‖(2:ℝ) ^ n‖) atTop atTop := by
    simp only [norm_pow, Real.norm_two]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have := hf.lim p hc
  refine this.congr (fun n => ?_)
  simp [hf0]

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable {C : Ctx d H} (Wd : World C)

namespace World

set_option maxHeartbeats 4000000 in
theorem mu_C1 : ∃ κ > 0, Wd.Good κ ∧ ∃ ρC > 0, ρC ≤ κ ∧
    ContDiffOn ℝ 1 C.mu (ball (0:(EuclideanSpace ℝ (Fin d))) ρC ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρC) := by
  obtain ⟨κ, hκ, hg, ρS, hρS, hρSκ, hMc, hmuκ, ρ', hρ', hρ'S, b, hbc, hb2, hΦ⟩ := Wd.decomp
  have hκb : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun x hx => ball_subset_ball hρSκ hx
  have hρ'b : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ', x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS := fun x hx => ball_subset_ball hρ'S hx
  have hr : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := fun x hx => Wd.κ_r hg hx
  have h0 : (0:(EuclideanSpace ℝ (Fin d))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' := mem_ball_self hρ'
  have hM0l : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (0, w) = w := by
    intro w hw
    rw [Wd.M_formula hg (mem_ball_self hκ) (hκb w hw), mu_zero_left (C := C) (hr w (hκb w hw))]
    simp
  have hM0r : ∀ w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.Mf (w, 0) = w := by
    intro w hw
    rw [Wd.M_formula hg (hκb w hw) (mem_ball_self hκ), mu_zero_right (C := C) (hr w (hκb w hw))]
    simp
  have hc0 : ∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS, Wd.cf (u, 0) = 0 ∧ Wd.cf (0, u) = 0 := by
    intro u hu
    simp only [cf]
    rw [hM0r u hu, hM0l u hu, mu_zero_right (C := C) (hr u (hκb u hu)),
      mu_zero_left (C := C) (hr u (hκb u hu)), sub_self]
    exact ⟨rfl, rfl⟩
  have hb0 : b 0 = 0 := by
    have := hb2 0 h0 (by simpa using h0)
    rw [smul_zero, two_smul] at this
    exact (add_eq_left.mp this.symm)
  -- the derivative of `Mf` at the origin
  have hBS : IsOpen (ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS) := isOpen_ball.prod isOpen_ball
  have h00S : ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS := ⟨mem_ball_self hρS, mem_ball_self hρS⟩
  have hMd : HasFDerivAt Wd.Mf (fderiv ℝ Wd.Mf ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d))))) ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) :=
    ((hMc.differentiableOn (by norm_num)).differentiableAt (hBS.mem_nhds h00S)).hasFDerivAt
  have hMd0 : fderiv ℝ Wd.Mf ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) + ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
    have hg' : HasFDerivAt (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => Wd.Mf p - (p.1 + p.2))
        (fderiv ℝ Wd.Mf ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) - (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) + ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) 0 :=
      hMd.sub (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) + ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).hasFDerivAt
    have := fderiv_zero_of_axes hg'
      (by filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρS] with x hx; simp [hM0r x hx])
      (by filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρS] with y hy; simp [hM0l y hy])
    exact sub_eq_zero.1 this
  have hM00 : Wd.Mf 0 = 0 := hM0l 0 (mem_ball_self hρS)
  -- the remainder `Φ`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)), ∀ p, Φ p = Wd.cf p - (b p.1 + b p.2 - b (Wd.Mf p)) :=
    ⟨_, fun _ => rfl⟩
  have hΦc : ContDiffOn ℝ 1 Φ (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') := hΦ.congr (fun p _ => hΦdef p)
  have hB' : IsOpen (ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ') := isOpen_ball.prod isOpen_ball
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d))))) ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) :=
    ((hΦc.differentiableOn (by norm_num)).differentiableAt
      (hB'.mem_nhds (show ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' from ⟨h0, h0⟩))).hasFDerivAt
  have hΦd0 : fderiv ℝ Φ ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) = 0 := by
    refine fderiv_zero_of_axes hΦd ?_ ?_
    · filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ'] with x hx
      rw [hΦdef, (hc0 x (hρ'b x hx)).1, hM0r x (hρ'b x hx), hb0]; simp
    · filter_upwards [ball_mem_nhds (0:(EuclideanSpace ℝ (Fin d))) hρ'] with y hy
      rw [hΦdef, (hc0 y (hρ'b y hy)).2, hM0l y (hρ'b y hy), hb0]; simp
  have hΦ00 : Φ 0 = 0 := by
    show Φ ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) = 0
    rw [hΦdef, (hc0 0 (mem_ball_self hρS)).1, hM0r 0 (mem_ball_self hρS), hb0]; simp
  -- iterated doubling of `b`
  have hbpow : ∀ n : ℕ, ∀ w, w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' → ((2:ℝ) ^ n) • w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' →
      b (((2:ℝ) ^ n) • w) = ((2:ℝ) ^ n) • b w := by
    intro n
    induction n with
    | zero => intro w _ _; simp
    | succ n ih =>
      intro w hw hnw
      have hmid : ((2:ℝ) ^ n) • w ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' := by
        rw [mem_ball_zero_iff] at hnw ⊢
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnw ⊢
        have : (2:ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [norm_nonneg w]
      have e : ((2:ℝ) ^ (n + 1)) • w = (2:ℝ) • (((2:ℝ) ^ n) • w) := by
        rw [smul_smul, pow_succ, mul_comm]
      rw [e] at hnw ⊢
      rw [hb2 _ hmid hnw, ih w hw hmid, smul_smul, pow_succ, mul_comm]
  -- smallness of `b`
  have hbcont0 : ContinuousAt b 0 := hbc.continuousAt (isOpen_ball.mem_nhds h0)
  obtain ⟨ηb, hηb, hηbsub⟩ := Metric.mem_nhds_iff.1 (hbcont0.preimage_mem_nhds
    (show ball (0:(EuclideanSpace ℝ (Fin d))) (C.r / 8) ∈ 𝓝 (b 0) by rw [hb0]; exact ball_mem_nhds _ (by linarith [C.hr])))
  set ρT := min (min (ρ' / 4) (ηb / 2)) (C.r / 8) with hρT
  have hρTpos : 0 < ρT := by have := C.hr; positivity
  have hρT1 : ρT ≤ ρ' / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρT2 : ρT ≤ ηb / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρT3 : ρT ≤ C.r / 8 := min_le_right _ _
  have hTρ' : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' := fun x hx =>
    ball_subset_ball (by linarith) hx
  have hbsmall : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT, ‖b x‖ < C.r / 8 := by
    intro x hx
    have : x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ηb := ball_subset_ball (by linarith) hx
    simpa using hηbsub this
  -- additivity of `b` from the product formula
  have hadd : ∀ u v, u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT → v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT → u + v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT →
      b (u + v) = b u + b v := by
    intro u v hu hv huv
    set L := u + v + b u + b v - b (u + v) with hL
    have hLr : L ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := by
      rw [mem_ball_zero_iff]
      have h1 := hbsmall u hu; have h2 := hbsmall v hv; have h3 := hbsmall _ huv
      have h4 : ‖u + v‖ < C.r / 8 := by rw [← mem_ball_zero_iff]; exact ball_subset_ball hρT3 huv
      calc ‖L‖ ≤ ‖u + v‖ + ‖b u‖ + ‖b v‖ + ‖b (u + v)‖ := by
            rw [hL]
            calc ‖u + v + b u + b v - b (u + v)‖ ≤ ‖u + v + b u + b v‖ + ‖b (u + v)‖ := norm_sub_le _ _
              _ ≤ ‖u + v + b u‖ + ‖b v‖ + ‖b (u + v)‖ := by gcongr; exact norm_add_le _ _
              _ ≤ ‖u + v‖ + ‖b u‖ + ‖b v‖ + ‖b (u + v)‖ := by gcongr; exact norm_add_le _ _
        _ < C.r := by linarith
    set p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) := (u, v)
    have hMlim := lim_pow2 hMd hM00 p
    rw [hMd0] at hMlim
    have hMlim' : Tendsto (fun n : ℕ => ((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p)) atTop (𝓝 (u + v)) := by
      simpa [p] using hMlim
    have hΦlim := lim_pow2 hΦd hΦ00 p
    rw [hΦd0] at hΦlim
    have hΦlim' : Tendsto (fun n : ℕ => ((2:ℝ) ^ n) • Φ (((2:ℝ) ^ n)⁻¹ • p)) atTop (𝓝 0) := by
      simpa using hΦlim
    have huvρ' : u + v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' := hTρ' _ huv
    have hbM : Tendsto (fun n : ℕ => b (((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p))) atTop (𝓝 (b (u + v))) :=
      (hbc.continuousAt (isOpen_ball.mem_nhds huvρ')).tendsto.comp hMlim'
    have hev1 : ∀ᶠ n : ℕ in atTop, ((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' :=
      hMlim' (isOpen_ball.mem_nhds huvρ')
    have hsc : ∀ n : ℕ, ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT, ((2:ℝ) ^ n)⁻¹ • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT := by
      intro n x hx
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      nlinarith [norm_nonneg x]
    have hinvmul : ∀ n : ℕ, ∀ x : (EuclideanSpace ℝ (Fin d)), ((2:ℝ) ^ n) • (((2:ℝ) ^ n)⁻¹ • x) = x := by
      intro n x; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    -- the identity for `2^n • mu`
    have hid : ∀ᶠ n : ℕ in atTop, ((2:ℝ) ^ n) • C.mu (((2:ℝ) ^ n)⁻¹ • p) =
        ((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p) + b u + b v
          - b (((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p)) + ((2:ℝ) ^ n) • Φ (((2:ℝ) ^ n)⁻¹ • p) := by
      filter_upwards [hev1] with n hn
      have hpn : ((2:ℝ) ^ n)⁻¹ • p = (((2:ℝ) ^ n)⁻¹ • u, ((2:ℝ) ^ n)⁻¹ • v) := rfl
      have hun := hsc n u hu
      have hvn := hsc n v hv
      have hMn : Wd.Mf (((2:ℝ) ^ n)⁻¹ • p) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' := by
        have e : Wd.Mf (((2:ℝ) ^ n)⁻¹ • p) =
            ((2:ℝ) ^ n)⁻¹ • (((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p)) := by
          rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [e]
        rw [mem_ball_zero_iff] at hn ⊢
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ((2:ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith [norm_nonneg (((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p))]
      have e1 : C.mu (((2:ℝ) ^ n)⁻¹ • p) = Wd.Mf (((2:ℝ) ^ n)⁻¹ • p) + Wd.cf (((2:ℝ) ^ n)⁻¹ • p) := by
        simp [cf]
      have e2 : Wd.cf (((2:ℝ) ^ n)⁻¹ • p) = Φ (((2:ℝ) ^ n)⁻¹ • p) +
          (b (((2:ℝ) ^ n)⁻¹ • u) + b (((2:ℝ) ^ n)⁻¹ • v) - b (Wd.Mf (((2:ℝ) ^ n)⁻¹ • p))) := by
        rw [hΦdef, hpn]; abel
      have hbu : ((2:ℝ) ^ n) • b (((2:ℝ) ^ n)⁻¹ • u) = b u := by
        have := hbpow n _ (hTρ' _ hun) (by rw [hinvmul]; exact hTρ' _ hu)
        rw [hinvmul] at this; exact this.symm
      have hbv : ((2:ℝ) ^ n) • b (((2:ℝ) ^ n)⁻¹ • v) = b v := by
        have := hbpow n _ (hTρ' _ hvn) (by rw [hinvmul]; exact hTρ' _ hv)
        rw [hinvmul] at this; exact this.symm
      have hbm : ((2:ℝ) ^ n) • b (Wd.Mf (((2:ℝ) ^ n)⁻¹ • p)) = b (((2:ℝ) ^ n) • Wd.Mf (((2:ℝ) ^ n)⁻¹ • p)) :=
        (hbpow n _ hMn hn).symm
      rw [e1, e2, smul_add, smul_add, smul_sub, smul_add, hbu, hbv, hbm]
      abel
    have hmulim : Tendsto (fun n : ℕ => ((2:ℝ) ^ n) • C.mu (((2:ℝ) ^ n)⁻¹ • p)) atTop (𝓝 L) := by
      have h := ((((hMlim'.add_const (b u)).add_const (b v)).sub hbM).add hΦlim')
      rw [add_zero] at h
      exact h.congr' (EventuallyEq.symm hid)
    have hκT : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun x hx =>
      hκb _ (hρ'b _ (hTρ' _ hx))
    have hEev : ∀ᶠ n : ℕ in atTop, C.E (((2:ℝ) ^ n) • C.mu (((2:ℝ) ^ n)⁻¹ • p)) =
        (C.E (((2:ℝ) ^ n)⁻¹ • u) * C.E (((2:ℝ) ^ n)⁻¹ • v)) ^ (2 ^ n) := by
      filter_upwards [hmulim (isOpen_ball.mem_nhds hLr)] with n hn
      rw [C.E_pow2 _ n hn]
      congr 1
      exact C.E_mu (hg.2 _ (hκT _ (hsc n u hu)) _ (hκT _ (hsc n v hv))).1
    have h1 := C.hT2 (hr u (hκT u hu)) (hr v (hκT v hv)) (hr _ (hκT _ huv))
    have h2 := (C.E_contAt hLr).tendsto.comp hmulim
    have h3 := tendsto_nhds_unique (h2.congr' hEev) h1
    have hLe := C.E_inj hLr (hr _ (hκT _ huv)) h3
    have h' : b u + b v - b (u + v) = 0 := by
      have := congrArg (fun x => x - (u + v)) hLe
      simp only [sub_self] at this
      rw [← this, hL]; abel
    exact (sub_eq_zero.1 h').symm
  obtain ⟨Bl, hBl⟩ := exists_clm_of_local_additive b hρTpos (hbc.mono (fun x hx => hTρ' x hx)) hadd
  obtain ⟨ηM, hηM, hηMS, hMsmall⟩ := small_of_cont Wd.Mf hρS hMc.continuousOn
    (hM0l 0 (mem_ball_self hρS)) hρTpos
  refine ⟨κ, hκ, hg, min ηM ρT, lt_min hηM hρTpos, ?_, ?_⟩
  · have : ρT ≤ κ := by linarith
    exact (min_le_right _ _).trans this
  have hsubT : ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρ' :=
    fun q hq => ⟨hTρ' _ (ball_subset_ball (min_le_right _ _) hq.1),
      hTρ' _ (ball_subset_ball (min_le_right _ _) hq.2)⟩
  have hsubS : ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ⊆ ball (0:(EuclideanSpace ℝ (Fin d))) ρS ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) ρS :=
    fun q hq => ⟨ball_subset_ball ((min_le_left _ _).trans hηMS) hq.1,
      ball_subset_ball ((min_le_left _ _).trans hηMS) hq.2⟩
  have hM1 : ContDiffOn ℝ 1 Wd.Mf (ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT)) :=
    (hMc.of_le (by norm_num)).mono hsubS
  have h1 : ContDiffOn ℝ 1 (fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => Wd.Mf q + Φ q + (Bl q.1 + Bl q.2 - Bl (Wd.Mf q)))
      (ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT) ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) (min ηM ρT)) :=
    (hM1.add (hΦc.mono hsubT)).add (((Bl.contDiff.comp_contDiffOn contDiffOn_fst).add
      (Bl.contDiff.comp_contDiffOn contDiffOn_snd)).sub (Bl.contDiff.comp_contDiffOn hM1))
  refine h1.congr ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have huT : u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT := ball_subset_ball (min_le_right _ _) hu
  have hvT : v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT := ball_subset_ball (min_le_right _ _) hv
  have hMT : Wd.Mf (u, v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρT :=
    hMsmall u (ball_subset_ball (min_le_left _ _) hu) v (ball_subset_ball (min_le_left _ _) hv)
  simp only
  rw [← hBl u huT, ← hBl v hvT, ← hBl _ hMT, hΦdef]
  simp only [cf]
  abel

end World

end Ctx

end OMAH5B

open Filter Set Topology Metric
open scoped ContDiff

namespace OMAH5B

namespace Ctx

variable {d : ℕ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

lemma smul_mem_of {ρ3 a : ℝ} {t : ℝ} {x : (EuclideanSpace ℝ (Fin d))} (ht : |t| ≤ a) (hx : ‖x‖ < ρ3) (ha : 0 ≤ a) :
    ‖t • x‖ ≤ a * ρ3 := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ht hx.le (norm_nonneg _) ha

set_option maxHeartbeats 4000000 in
theorem final (C : Ctx d H) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ C.r ∧
    (∀ u ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r₀, ∀ v ∈ ball (0:(EuclideanSpace ℝ (Fin d))) r₀,
      C.φ.symm u * C.φ.symm v ∈ C.φ.source ∧ C.φ (C.φ.symm u * C.φ.symm v) ∈ ball 0 C.r) ∧
    ContDiffOn ℝ ω (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => C.φ (C.φ.symm p.1 * C.φ.symm p.2))
      (ball (0:(EuclideanSpace ℝ (Fin d))) r₀ ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) r₀) := by
  obtain ⟨Wd⟩ := C.world_exists
  obtain ⟨κ, hκ, hg, ρC, hρC, hρCκ, hC1⟩ := Wd.mu_C1
  obtain ⟨κ3, hκ3, hκ3κ, hκ3g⟩ := C.mu_small hκ
  set ρ3 := min ρC κ3 / 16 with hρ3
  have hρ3pos : 0 < ρ3 := by positivity
  have hρ3C : ρ3 ≤ ρC := by have := min_le_left ρC κ3; rw [hρ3]; linarith
  have hρ3κ3 : 16 * ρ3 ≤ κ3 := by have := min_le_right ρC κ3; rw [hρ3]; linarith
  have hκr : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := fun x hx => Wd.κ_r hg hx
  have hκRg : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg := fun x hx => Wd.κ_Rg hg hx
  have h3κ : ∀ x : (EuclideanSpace ℝ (Fin d)), ‖x‖ < κ3 → x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun x hx =>
    ball_subset_ball hκ3κ (mem_ball_zero_iff.2 hx)
  -- memberships of the small vectors
  have hm : ∀ (t : ℝ) (x : (EuclideanSpace ℝ (Fin d))), |t| ≤ 4 → ‖x‖ < 2 * ρ3 → t • x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := by
    intro t x ht hx
    apply h3κ
    have := smul_mem_of ht hx (by norm_num)
    linarith
  have hsx : ∀ s x : (EuclideanSpace ℝ (Fin d)), s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 → x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 → ‖s + x‖ < 2 * ρ3 := by
    intro s x hs hx
    rw [mem_ball_zero_iff] at hs hx
    linarith [norm_add_le s x]
  have hs1 : ∀ s : (EuclideanSpace ℝ (Fin d)), s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 → ‖s‖ < 2 * ρ3 := by
    intro s hs; rw [mem_ball_zero_iff] at hs; linarith
  have hns : ∀ s : (EuclideanSpace ℝ (Fin d)), s ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3 → ‖-s‖ < 2 * ρ3 := by
    intro s hs; rw [norm_neg]; exact hs1 s hs
  have habs : ∀ t ∈ Icc (-2:ℝ) 2, |t| ≤ 4 := fun t ht => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have habs2 : ∀ t ∈ Icc (-2:ℝ) 2, ∀ h ∈ Icc (-2:ℝ) 2, |t + h| ≤ 4 := fun t ht h hh => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hh.1, hh.2]
  have hsrc : ∀ a b : (EuclideanSpace ℝ (Fin d)), a ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ → b ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ → C.E a * C.E b ∈ C.φ.source :=
    fun a b ha hb => (hg.2 a ha b hb).1
  have hmuRg : ∀ a b : (EuclideanSpace ℝ (Fin d)), a ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ → b ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ → C.mu (a, b) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) Wd.Rg :=
    fun a b ha hb => (hg.2 a ha b hb).2
  have hneg_mem : ∀ {a : ℝ} {x : (EuclideanSpace ℝ (Fin d))}, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) a → -x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) a := fun hx => by simpa using hx
  have hρ3κ : ∀ x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) ρ3, x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := fun x hx => by
    have h1 := hm 1 x (by norm_num) (hs1 x hx); simpa using h1
  have han := analytic_of_C1 C.mu Wd.ad hρ3pos
    (hC1.mono (prod_mono (ball_subset_ball hρ3C) (ball_subset_ball hρ3C)))
    (fun x hx => World.mu_zero_left (C := C) (hκr x (hρ3κ x hx)))
    (fun x hx => World.mu_zero_right (C := C) (hκr x (hρ3κ x hx)))
    ?hI1 ?hI2a ?hI2b ?hI3 ?hI4
  case hI1 =>
    intro s hs x hx r hr h hh
    have hrs := hm r s (habs r hr) (hs1 s hs)
    have hhs := hm h s (habs h hh) (hs1 s hs)
    have hrsx := hm r (s + x) (habs r hr) (hsx s x hs hx)
    have hhsx := hm h (s + x) (habs h hh) (hsx s x hs hx)
    have hrhsx := hm (r + h) (s + x) (habs2 r hr h hh) (hsx s x hs hx)
    have hhns := hm h (-s) (habs h hh) (hns s hs)
    have hrns := hm r (-s) (habs r hr) (hns s hs)
    have hhrns := hm (h + r) (-s) (by rw [add_comm]; exact habs2 r hr h hh) (hns s hs)
    show C.φ (C.E (-((r + h) • s)) * C.E ((r + h) • (s + x))) =
      C.φ (C.E (NormedSpace.exp ((-h) • Wd.ad s) (C.mu (-(r • s), r • (s + x)))) *
        C.E (C.mu (-(h • s), h • (s + x))))
    congr 1
    have hconj := Wd.conj_E (hκRg _ (hneg_mem hhs)) (hmuRg _ _ (hneg_mem hrs) hrsx)
    have had : Wd.ad (-(h • s)) = (-h) • Wd.ad s := by
      rw [map_neg, map_smul]; exact (neg_smul h (Wd.ad s)).symm
    rw [had] at hconj
    rw [← hconj, C.E_mu (hsrc _ _ (hneg_mem hrs) hrsx), C.E_mu (hsrc _ _ (hneg_mem hhs) hhsx)]
    have e1 : -((r + h) • s) = (h + r) • (-s) := by rw [smul_neg, add_comm]
    rw [e1, C.E_add (hκr _ hhns) (hκr _ hrns) (hκr _ hhrns),
      C.E_add (hκr _ hrsx) (hκr _ hhsx) (hκr _ hrhsx), smul_neg, smul_neg]
    group
  case hI2a =>
    intro z hz x hx
    have hz' := hρ3κ z hz
    have hzx : z + x ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := h3κ _ (by linarith [hsx z x hz hx])
    show C.φ (C.E z * C.E (C.mu (-z, z + x))) = z + x
    rw [C.E_mu (hsrc _ _ (hneg_mem hz') hzx), ← mul_assoc, C.E_neg (hκr z hz'), mul_inv_cancel,
      one_mul, C.φ_E (hκr _ hzx)]
  case hI2b =>
    intro z hz x hx
    have hz' := hρ3κ z hz
    have hx' := hρ3κ x hx
    show C.φ (C.E (-z) * C.E (C.mu (z, x))) = x
    rw [C.E_mu (hsrc _ _ hz' hx'), ← mul_assoc, C.E_neg (hκr z hz'), inv_mul_cancel,
      one_mul, C.φ_E (hκr _ hx')]
  case hI3 =>
    intro x hx z hz
    have hz' := hρ3κ z hz
    have hx' := hρ3κ x hx
    have hm' := hmuRg _ _ (hneg_mem hz') (hneg_mem hx')
    have hmr : C.mu (-z, -x) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) C.r := Wd.mem_r hm'
    have e : C.E (-C.mu (-z, -x)) = C.E x * C.E z := by
      rw [C.E_neg hmr, C.E_mu (hsrc _ _ (hneg_mem hz') (hneg_mem hx')), C.E_neg (hκr z hz'),
        C.E_neg (hκr x hx'), mul_inv_rev, inv_inv, inv_inv]
    show C.φ (C.E x * C.E z) = _
    rw [← e, C.φ_E (hneg_mem hmr)]
  case hI4 =>
    intro u hu v hv t ht h hh
    have htu := hm t u (habs t ht) (hs1 u hu)
    have htv := hm t v (habs t ht) (hs1 v hv)
    have hhu := hm h u (habs h hh) (hs1 u hu)
    have hhv := hm h v (habs h hh) (hs1 v hv)
    have hthu := hm (h + t) u (by rw [add_comm]; exact habs2 t ht h hh) (hs1 u hu)
    have hthv := hm (t + h) v (habs2 t ht h hh) (hs1 v hv)
    have htuv : C.mu (t • u, t • v) ∈ ball (0:(EuclideanSpace ℝ (Fin d))) κ := by
      have h1 : ‖t • u‖ < κ3 := by
        have := smul_mem_of (habs t ht) (hs1 u hu) (by norm_num); linarith
      have h2 : ‖t • v‖ < κ3 := by
        have := smul_mem_of (habs t ht) (hs1 v hv) (by norm_num); linarith
      exact (hκ3g _ (mem_ball_zero_iff.2 h1) _ (mem_ball_zero_iff.2 h2)).2
    show C.φ (C.E ((t + h) • u) * C.E ((t + h) • v)) =
      C.φ (C.E (h • u) * C.E (C.mu (C.mu (t • u, t • v), h • v)))
    congr 1
    rw [C.E_mu (hsrc _ _ htuv hhv), C.E_mu (hsrc _ _ htu htv)]
    have e1 : (t + h) • u = (h + t) • u := by rw [add_comm]
    rw [e1, C.E_add (hκr _ hhu) (hκr _ htu) (hκr _ hthu),
      C.E_add (hκr _ htv) (hκr _ hhv) (hκr _ hthv)]
    group
  obtain ⟨ε, hε, hAn⟩ := han.exists_ball_analyticOnNhd
  obtain ⟨κr, hκr0, -, hκrg⟩ := C.mu_small C.hr
  refine ⟨min (min ε κr) C.r, lt_min (lt_min hε hκr0) C.hr, min_le_right _ _, ?_, ?_⟩
  · intro u hu v hv
    exact hκrg u (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu)
      v (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hv)
  · have hsub : ball (0:(EuclideanSpace ℝ (Fin d))) (min (min ε κr) C.r) ×ˢ ball (0:(EuclideanSpace ℝ (Fin d))) (min (min ε κr) C.r) ⊆ ball (0 : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) ε := by
      intro p hp
      have : p ∈ ball ((0:(EuclideanSpace ℝ (Fin d))), (0:(EuclideanSpace ℝ (Fin d)))) ε := by
        rw [← ball_prod_same]
        exact ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp.1,
          ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp.2⟩
      exact this
    exact (hAn.mono hsub).contDiffOn (isOpen_ball.prod isOpen_ball).uniqueDiffOn

end Ctx

end OMAH5B

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H2_R2.H2 := by
  intro d H _ _ _ _ _ φ r hr h1 hφ1 hball hpar hT
  exact OMAH5B.Ctx.final ⟨φ, r, hr, h1, hφ1, hball, hpar, hT⟩

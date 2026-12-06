import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2
import Mathlib

-- Random orientation of a graph: each edge is oriented by an independent fair coin
-- (product measure on Sym2 (Fin n) -> Bool). Out-degrees into test sets and directed
-- 2-path counts are sums of independent indicators; Hoeffding (Mathlib,
-- HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun, hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero)
-- and a union bound give one orientation meeting all estimates. Only Mathlib is reused.

namespace OMAOrient
open MeasureTheory ProbabilityTheory Real Finset
open scoped Classical ENNReal NNReal

noncomputable def nu : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

lemma nu_single (b : Bool) : nu {b} = 2⁻¹ := by
  unfold nu
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma mean {K : Type} [Fintype K] (c : K → Bool) :
    ∫ r, (if ∀ k, r k = c k then (1:ℝ) else 0) ∂(Measure.infinitePi fun _ : K => nu)
      = (1/2:ℝ)^(Fintype.card K) := by
  have e : (fun r : K → Bool => if ∀ k, r k = c k then (1:ℝ) else 0)
      = (Set.pi (↑(Finset.univ : Finset K)) fun k => ({c k} : Set Bool)).indicator 1 := by
    ext r; simp [Set.indicator, Set.mem_pi]
  rw [e, integral_indicator_one (Set.toFinite _).measurableSet, measureReal_def,
    Measure.infinitePi_pi _ (fun k _ => measurableSet_singleton _)]
  simp [nu_single]

lemma tail {E Z K : Type} [Fintype E] [Fintype Z] [Fintype K] (f : Z × K → E)
    (hf : f.Injective) (c : Z → K → Bool) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : Fintype.card Z ≤ N) :
    (Measure.infinitePi fun _ : E => nu).real {ω | t ≤ |∑ z, ((if ∀ k, ω (f (z,k)) = c z k
      then (1:ℝ) else 0) - (1/2)^(Fintype.card K))|} ≤ 2 * exp (-t^2/((N:ℝ)/2)) := by
  set p : ℝ := (1/2)^(Fintype.card K)
  set Q := Measure.infinitePi fun _ : Z => Measure.infinitePi fun _ : K => nu
  let g : Z → (K → Bool) → ℝ := fun z r => if ∀ k, r k = c z k then (1:ℝ) else 0
  let T : (E → Bool) → (Z → K → Bool) := fun ω z k => ω (f (z,k))
  have hT : (Measure.infinitePi fun _ : E => nu).map T = Q := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : E => nu) hf
    have h2 := Measure.infinitePi_map_curry (fun (_ : Z) (_ : K) => nu)
    have : T = (MeasurableEquiv.curry Z K Bool) ∘ (fun ω p => ω (f p)) := by
      ext ω z k; rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
    exact h2
  let B : Set (Z → K → Bool) := {ψ | t ≤ |∑ z, (g z (ψ z) - p)|}
  have hset : {ω : E → Bool | t ≤ |∑ z, ((if ∀ k, ω (f (z,k)) = c z k
      then (1:ℝ) else 0) - p)|} = T ⁻¹' B := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet,
    hT, ← measureReal_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Z) with h0 | hpos
  · have : IsEmpty Z := Fintype.card_eq_zero_iff.mp h0
    have : B = ∅ := by
      ext ψ; simp [B, not_le.mpr ht]
    rw [this]; simp; positivity
  -- Hoeffding on Q
  have meanz (z : Z) : ∫ ψ, g z (ψ z) ∂Q = p := by
    have := integral_map (μ := Q) (φ := fun ψ : Z → K → Bool => ψ z)
      (f := g z) (measurable_pi_apply z).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    rw [← this, Measure.infinitePi_map_eval]
    exact mean (c z)
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have g01 (z : Z) (r : K → Bool) : g z r = 0 ∨ g z r = 1 := by
    simp only [g]; split_ifs <;> simp
  have sub (z : Z) : HasSubgaussianMGF (fun ψ : Z → K → Bool => g z (ψ z) - p) (1/4) Q := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := Q)
      (X := fun ψ : Z → K → Bool => g z (ψ z) - p) (a := -p) (b := 1 - p)
      (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun ψ => by
        rcases g01 z (ψ z) with h | h <;> simp only [h] <;> constructor <;> linarith)
      (by rw [integral_sub (Integrable.of_finite) (integrable_const _), meanz]; simp)
    have e : ((‖1 - p - -p‖₊ / 2) ^ 2 : ℝ≥0) = 1/4 := by
      have : (1 - p - -p) = 1 := by ring
      rw [this, nnnorm_one]; norm_num
    rwa [e] at h
  have ind1 := iIndepFun_infinitePi (P := fun _ : Z => Measure.infinitePi fun _ : K => nu)
    (X := fun z r => g z r - p) (fun z => measurable_of_finite _)
  have ind2 := iIndepFun_infinitePi (P := fun _ : Z => Measure.infinitePi fun _ : K => nu)
    (X := fun z r => -(g z r - p)) (fun z => measurable_of_finite _)
  have H1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind1 (c := fun _ => 1/4) (s := Finset.univ)
    (fun z _ => sub z) ht.le
  have H2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind2 (c := fun _ => 1/4) (s := Finset.univ)
    (fun z _ => (sub z).neg) ht.le
  have hc : ((∑ _z : Z, (1/4 : ℝ≥0) : ℝ≥0) : ℝ) = (Fintype.card Z : ℝ) / 4 := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  rw [hc] at H1 H2
  have hexp : exp (-t ^ 2 / (2 * ((Fintype.card Z : ℝ) / 4))) ≤ exp (-t^2/((N:ℝ)/2)) := by
    apply exp_le_exp.mpr
    have hZ : (0:ℝ) < Fintype.card Z := by exact_mod_cast hpos
    have hZN : (Fintype.card Z : ℝ) ≤ N := by exact_mod_cast hN
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hsub : B ⊆ {ψ | t ≤ ∑ z, (g z (ψ z) - p)} ∪ {ψ | t ≤ ∑ z, -(g z (ψ z) - p)} := by
    intro ψ hψ
    simp only [B, Set.mem_setOf_eq] at hψ
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
    rcases le_abs'.mp hψ with h | h
    · right; linarith
    · left; exact h
  calc Q.real B ≤ Q.real ({ψ | t ≤ ∑ z, (g z (ψ z) - p)} ∪ {ψ | t ≤ ∑ z, -(g z (ψ z) - p)}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ exp (-t^2/((N:ℝ)/2)) + exp (-t^2/((N:ℝ)/2)) := add_le_add (H1.trans hexp) (H2.trans hexp)
    _ = _ := by ring

lemma cnt {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] (q : ℝ) :
    ((S.filter P).card : ℝ) - S.card * q = ∑ v : S, ((if P v.1 then (1:ℝ) else 0) - q) := by
  rw [Finset.sum_sub_distrib, Finset.sum_coe_sort S (fun v => if P v then (1:ℝ) else 0),
    Finset.sum_boole]
  simp

variable {n : ℕ}

def dir (ω : Sym2 (Fin n) → Bool) (u v : Fin n) : Prop := ω s(u, v) = decide (u < v)

noncomputable def Dor (G : SimpleGraph (Fin n)) (ω : Sym2 (Fin n) → Bool) (u : Fin n) :
    Finset (Fin n) := univ.filter fun v => G.Adj u v ∧ dir ω u v

lemma mem_Dor (G : SimpleGraph (Fin n)) (ω : Sym2 (Fin n) → Bool) (u v : Fin n) :
    v ∈ Dor G ω u ↔ G.Adj u v ∧ dir ω u v := by
  unfold Dor; rw [Finset.mem_filter]; simp

lemma dir_xor (ω : Sym2 (Fin n) → Bool) {u v : Fin n} (h : u ≠ v) :
    dir ω u v ↔ ¬ dir ω v u := by
  unfold dir
  rw [Sym2.eq_swap]
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

lemma deg (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (u : Fin n) {t : ℝ} (ht : 0 < t) :
    (Measure.infinitePi fun _ : Sym2 (Fin n) => nu).real
      {ω | t ≤ |((Dor G ω u ∩ L).card : ℝ) - ((G.neighborFinset u ∩ L).card : ℝ) / 2|}
      ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  set S0 := G.neighborFinset u ∩ L
  have inj : Function.Injective (fun p : S0 × Unit => s(u, p.1.1)) := by
    rintro ⟨a, _⟩ ⟨b, _⟩ h
    have := Sym2.congr_right.mp h
    simp only [Prod.mk.injEq, and_true]
    exact Subtype.ext this
  have hN : Fintype.card S0 ≤ n := by
    simpa using Finset.card_le_univ S0
  have := tail (fun p : S0 × Unit => s(u, p.1.1)) inj (fun v _ => decide (u < v.1)) ht hN
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  have e : Dor G ω u ∩ L = S0.filter (fun v => ω s(u, v) = decide (u < v)) := by
    ext v; simp only [mem_Dor, S0, dir, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Finset.mem_filter_univ, Set.mem_setOf_eq]; tauto
  rw [e, div_eq_mul_inv, cnt]
  simp [Fintype.card_unit]

lemma codeg (G : SimpleGraph (Fin n)) (x y : Fin n) (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) :
    (Measure.infinitePi fun _ : Sym2 (Fin n) => nu).real
      {ω | t ≤ |((univ.filter fun z => z ∈ Dor G ω x ∧ y ∈ Dor G ω z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4|}
      ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  set S0 := G.neighborFinset x ∩ G.neighborFinset y
  let f : S0 × Bool → Sym2 (Fin n) := fun p => if p.2 then s(x, p.1.1) else s(p.1.1, y)
  have inj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, k⟩ ⟨⟨b, hb⟩, k'⟩ h
    simp only [S0, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
    have ax := ha.1.ne'; have ay := ha.2.ne'; have bx := hb.1.ne'; have b_y := hb.2.ne'
    cases k <;> cases k' <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at h
    · have := Sym2.congr_left.mp h; subst this; rfl
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 ax
      · exact absurd h2.symm hxy
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1.symm bx
      · exact absurd h1 hxy
    · have := Sym2.congr_right.mp h; subst this; rfl
  have hN : Fintype.card S0 ≤ n := by
    simpa using Finset.card_le_univ S0
  have := tail f inj (fun v k => if k then decide (x < v.1) else decide (v.1 < y)) ht hN
  refine le_trans (le_of_eq ?_) this
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  have e : (univ.filter fun z => z ∈ Dor G ω x ∧ y ∈ Dor G ω z) =
      S0.filter (fun z => ω s(z, y) = decide (z < y) ∧ ω s(x, z) = decide (x < z)) := by
    ext v; simp only [mem_Dor, S0, dir, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Finset.mem_filter_univ, Set.mem_setOf_eq, G.adj_comm y v]; tauto
  rw [e, div_eq_mul_inv, cnt]
  simp [f, Bool.forall_bool]
  norm_num

theorem main_orient :
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0≤t → ((n*Fintype.card I+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v,v∈D u → u∉D v) ∧
      (∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) ∧
      (∀ u i,|((D u ∩ L i).card:ℝ)-((G.neighborFinset u ∩ L i).card:ℝ)/2| < t) ∧
      ∀ x y,x≠y → |((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card:ℝ)/4| < t := by
  intro n I _ G L t ht0 hb
  have tpos (u : Fin n) : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    exfalso
    subst h
    have h1 : (1:ℝ) ≤ ((n*Fintype.card I+n*n:ℕ):ℝ) := by
      have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos u).ne'
      exact_mod_cast le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.le_add_left _ _)
    rw [show (-(0:ℝ)^2/((n:ℝ)/2)) = 0 by simp, exp_zero] at hb
    linarith
  set e := exp (-t^2/((n:ℝ)/2))
  set P := Measure.infinitePi fun _ : Sym2 (Fin n) => nu
  let A : Fin n × I → Set (Sym2 (Fin n) → Bool) := fun q =>
    {ω | t ≤ |((Dor G ω q.1 ∩ L q.2).card : ℝ) - ((G.neighborFinset q.1 ∩ L q.2).card : ℝ) / 2|}
  let B : Fin n × Fin n → Set (Sym2 (Fin n) → Bool) := fun q =>
    {ω | q.1 ≠ q.2 ∧ t ≤ |((univ.filter fun z => z ∈ Dor G ω q.1 ∧ q.2 ∈ Dor G ω z).card : ℝ) -
        ((G.neighborFinset q.1 ∩ G.neighborFinset q.2).card : ℝ) / 4|}
  have hA (q : Fin n × I) : P.real (A q) ≤ 2 * e := deg G (L q.2) q.1 (tpos q.1)
  have hB (q : Fin n × Fin n) : P.real (B q) ≤ 2 * e := by
    by_cases hq : q.1 = q.2
    · have : B q = ∅ := by ext ω; simp [B, hq]
      rw [this]; simp; positivity
    · refine le_trans (measureReal_mono ?_) (codeg G q.1 q.2 hq (tpos q.1))
      intro ω hω; exact hω.2
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ (⋃ q, A q) ∪ (⋃ q, B q) := by
    by_contra h
    push Not at h
    have hu : (⋃ q, A q) ∪ (⋃ q, B q) = Set.univ := Set.eq_univ_of_forall h
    have h1 : P.real Set.univ ≤ ∑ q, P.real (A q) + ∑ q, P.real (B q) := by
      rw [← hu]
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))
    have h2 : ∑ q, P.real (A q) + ∑ q, P.real (B q) ≤
        ((n*Fintype.card I+n*n:ℕ):ℝ)*2*e := by
      have s1 := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hA q)
      have s2 := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hB q)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul] at s1 s2
      push_cast at s1 s2 ⊢
      linarith
    have h3 : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [h3] at h1
    linarith
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  refine ⟨Dor G ω, ?_, ?_, ?_, ?_⟩
  · intro u v hv hu
    rw [mem_Dor] at hv hu
    exact (dir_xor ω (G.ne_of_adj hv.1)).mp hv.2 hu.2
  · intro u v
    rw [mem_Dor, mem_Dor]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
    · intro h
      by_cases hd : dir ω u v
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr ⟨h.symm, (dir_xor ω (G.ne_of_adj h).symm).mpr hd⟩
  · intro u i
    exact not_le.mp (hω.1 (u, i))
  · intro x y hxy
    have := hω.2 (x, y)
    simp only [B, Set.mem_setOf_eq, not_and, not_le] at this
    exact this hxy

end OMAOrient

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2.H2 :=
  OMAOrient.main_orient

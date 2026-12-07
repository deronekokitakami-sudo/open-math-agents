import OMAReductions.R_Erdos782_erdos_782_parts_ii_R1_H2_R1

-- Step Erdos782.erdos_782.parts.ii.R1.H2.R1.H2: hypothesis H2 of reduction Erdos782.erdos_782.parts.ii.R1.H2.R1
-- Uses only Mathlib (IsAntichain.sperner, pigeonhole, centralBinom recursion); no reused project proofs.

/-!
Binary density Hales-Jewett (DHJ(2)) by induction on the dimension: average over the
assignments y of M fresh coordinates, apply the induction hypothesis to the dense fibres,
pigeonhole the resulting subspaces, and use Sperner's theorem to find y ⊊ y' with the
same subspace; y' \ y is the new block.
-/

namespace OMA.DHJ2

open Finset

lemma cb_sq (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set c := m.centralBinom
    set c' := (m + 1).centralBinom
    have key : (m + 1) ^ 2 * (c' ^ 2 * (2 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      have e : (m + 1) ^ 2 * (c' ^ 2 * (2 * (m + 1) + 1))
          = 4 * (2 * m + 1) * (2 * m + 3) * (c ^ 2 * (2 * m + 1)) := by
        have : ((m + 1) * c') ^ 2 = (2 * (2 * m + 1) * c) ^ 2 := by rw [h]
        nlinarith [this]
      rw [e, pow_succ]
      have h1 : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      calc 4 * (2 * m + 1) * (2 * m + 3) * (c ^ 2 * (2 * m + 1))
          ≤ 4 * (4 * (m + 1) ^ 2) * 16 ^ m := by
            rw [mul_assoc 4]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) ih
        _ = (m + 1) ^ 2 * (16 ^ m * 16) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma choice_bound (A : ℕ) (_hA : 0 < A) :
    A * ((2 * A ^ 2).centralBinom + 1) ≤ 2 ^ (2 * (2 * A ^ 2)) := by
  set m := 2 * A ^ 2
  set c := m.centralBinom
  have hc : 0 < c := Nat.centralBinom_pos m
  have h1 := cb_sq m
  have h2 : (2 * A * c) ^ 2 ≤ (2 ^ (2 * m)) ^ 2 := by
    have : (2 ^ (2 * m)) ^ 2 = 16 ^ m := by
      rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul]; norm_num
    rw [this]
    calc (2 * A * c) ^ 2 = (4 * A ^ 2) * c ^ 2 := by ring
      _ ≤ (2 * m + 1) * c ^ 2 := by
          apply Nat.mul_le_mul_right; simp only [m]; omega
      _ = c ^ 2 * (2 * m + 1) := by ring
      _ ≤ 16 ^ m := h1
  have h3 : 2 * A * c ≤ 2 ^ (2 * m) := by
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2
  calc A * (c + 1) ≤ A * (2 * c) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * A * c := by ring
    _ ≤ _ := h3

variable {ι : Type} [DecidableEq ι]

def sec (S : Finset (Finset ι)) (U1 U2 y : Finset ι) : Finset (Finset ι) :=
  (S.filter (fun s => s ∩ U2 = y)).image (fun s => s ∩ U1)

lemma sec_sub (S : Finset (Finset ι)) (U1 U2 y : Finset ι) : sec S U1 U2 y ⊆ U1.powerset := by
  intro x hx
  simp only [sec, mem_image, mem_filter] at hx
  obtain ⟨s, -, rfl⟩ := hx
  exact mem_powerset.2 inter_subset_right

lemma split_eq {U U1 s : Finset ι} (hU1 : U1 ⊆ U) (hs : s ⊆ U) :
    s ∩ U1 ∪ s ∩ (U \ U1) = s := by
  rw [← inter_union_distrib_left, union_sdiff_of_subset hU1, inter_eq_left.2 hs]

lemma sec_mem {U U1 : Finset ι} {S : Finset (Finset ι)} (hS : S ⊆ U.powerset) (hU1 : U1 ⊆ U)
    {x y : Finset ι} (hx : x ∈ sec S U1 (U \ U1) y) : x ∪ y ∈ S := by
  simp only [sec, mem_image, mem_filter] at hx
  obtain ⟨s, ⟨hs, rfl⟩, rfl⟩ := hx
  rw [split_eq hU1 (mem_powerset.1 (hS hs))]
  exact hs

lemma sec_card_sum {U U1 : Finset ι} {S : Finset (Finset ι)} (hS : S ⊆ U.powerset)
    (hU1 : U1 ⊆ U) : #S = ∑ y ∈ (U \ U1).powerset, #(sec S U1 (U \ U1) y) := by
  rw [card_eq_sum_card_fiberwise (f := fun s => s ∩ (U \ U1)) (t := (U \ U1).powerset)]
  · apply sum_congr rfl
    intro y _
    rw [sec, card_image_of_injOn]
    intro s hs s' hs' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hs hs'
    simp only at h
    rw [← split_eq hU1 (mem_powerset.1 (hS hs.1)), ← split_eq hU1 (mem_powerset.1 (hS hs'.1)),
      h, hs.2, hs'.2]
  · intro s _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact inter_subset_right

lemma dense_fibres {U U1 : Finset ι} {S : Finset (Finset ι)} (hS : S ⊆ U.powerset)
    (hU1 : U1 ⊆ U) (n' M K : ℕ) (h1 : #U1 = n') (h2 : #(U \ U1) = M)
    (hd : 2 ^ (n' + M) ≤ K * #S) :
    2 ^ M ≤ 2 * K * #((U \ U1).powerset.filter
      (fun y => 2 ^ n' ≤ 2 * K * #(sec S U1 (U \ U1) y))) := by
  set P := (U \ U1).powerset
  set g := fun y => #(sec S U1 (U \ U1) y)
  set G := P.filter (fun y => 2 ^ n' ≤ 2 * K * g y)
  have hsum := sec_card_sum hS hU1
  rw [← sum_filter_add_sum_filter_not P (fun y => 2 ^ n' ≤ 2 * K * g y)] at hsum
  set a := ∑ y ∈ G, g y
  set b := ∑ y ∈ P.filter (fun y => ¬ 2 ^ n' ≤ 2 * K * g y), g y
  have hg : ∀ y, g y ≤ 2 ^ n' := by
    intro y
    have := card_le_card (sec_sub S U1 (U \ U1) y)
    rwa [card_powerset, h1] at this
  have ha : a ≤ #G * 2 ^ n' := by
    have := sum_le_sum (s := G) (fun y _ => hg y)
    simpa using this
  have hb : 2 * K * b ≤ 2 ^ M * 2 ^ n' := by
    rw [mul_sum]
    calc ∑ y ∈ P.filter (fun y => ¬ 2 ^ n' ≤ 2 * K * g y), 2 * K * g y
        ≤ ∑ y ∈ P.filter (fun y => ¬ 2 ^ n' ≤ 2 * K * g y), 2 ^ n' := by
          apply sum_le_sum
          intro y hy
          simp only [mem_filter] at hy
          omega
      _ = #(P.filter (fun y => ¬ 2 ^ n' ≤ 2 * K * g y)) * 2 ^ n' := by simp
      _ ≤ #P * 2 ^ n' := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = 2 ^ M * 2 ^ n' := by rw [card_powerset, h2]
  have hpos : 0 < 2 ^ n' := by positivity
  have hKa : K * a ≤ K * (#G * 2 ^ n') := Nat.mul_le_mul_left K ha
  rw [pow_add, hsum] at hd
  have : 2 ^ M * 2 ^ n' ≤ 2 * K * #G * 2 ^ n' := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hpos

lemma not_antichain {U2 : Finset ι} {Y : Finset (Finset ι)} (m : ℕ) (hY : Y ⊆ U2.powerset)
    (hU2 : #U2 = 2 * m) (hc : m.centralBinom < #Y) :
    ∃ y ∈ Y, ∃ y' ∈ Y, y ⊆ y' ∧ y ≠ y' := by
  by_contra hcon
  push Not at hcon
  set W : Finset (Finset U2) := Y.image (fun y => y.subtype (· ∈ U2))
  have hinj : Set.InjOn (fun y : Finset ι => y.subtype (· ∈ U2)) Y := by
    intro y hy y' hy' h
    have hy1 := mem_powerset.1 (hY hy)
    have hy2 := mem_powerset.1 (hY hy')
    ext x
    constructor
    · intro hx
      have : (⟨x, hy1 hx⟩ : U2) ∈ y.subtype (· ∈ U2) := mem_subtype.2 hx
      simp only at h
      rw [h] at this
      exact mem_subtype.1 this
    · intro hx
      have : (⟨x, hy2 hx⟩ : U2) ∈ y'.subtype (· ∈ U2) := mem_subtype.2 hx
      simp only at h
      rw [← h] at this
      exact mem_subtype.1 this
  have hW : #W = #Y := card_image_of_injOn hinj
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe W) := by
    intro a ha b hb hab hsub
    simp only [W, coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨y', hy', rfl⟩ := hb
    have hy1 := mem_powerset.1 (hY hy)
    have hyy : y ⊆ y' := by
      intro x hx
      have : (⟨x, hy1 hx⟩ : U2) ∈ y.subtype (· ∈ U2) := mem_subtype.2 hx
      exact mem_subtype.1 (hsub this)
    exact hab (by rw [hcon y hy y' hy' hyy])
  have hsp := hanti.sperner
  rw [Fintype.card_coe, hU2, Nat.mul_div_cancel_left m (by norm_num),
    ← Nat.centralBinom_eq_two_mul_choose, hW] at hsp
  omega

lemma union_cons {d : ℕ} (base y y' : Finset ι) (blocks : Fin d → Finset ι) (hyy : y ⊆ y')
    (t : Finset (Fin (d + 1))) :
    base ∪ y ∪ t.biUnion (Fin.cons (y' \ y) blocks : Fin (d + 1) → Finset ι)
      = (base ∪ (t.preimage Fin.succ (Fin.succ_injective _).injOn).biUnion blocks)
        ∪ (if (0 : Fin (d + 1)) ∈ t then y' else y) := by
  ext a
  split_ifs with h0
  · simp only [mem_union, mem_biUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
      mem_preimage, mem_sdiff]
    have := @hyy a
    by_cases ha : a ∈ y <;> by_cases hb : a ∈ y' <;> simp [ha, hb, h0] <;> tauto
  · simp only [mem_union, mem_biUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
      mem_preimage, mem_sdiff]
    by_cases ha : a ∈ y <;> simp [ha, h0]

end OMA.DHJ2

namespace OMA.DHJ2Main

open Finset OMA.DHJ2

def P (d : ℕ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ n : ℕ, ∀ (ι : Type) [DecidableEq ι] (U : Finset ι)
    (S : Finset (Finset ι)), #U = n → S ⊆ U.powerset → 2 ^ n ≤ K * #S →
    ∃ (base : Finset ι) (blocks : Fin d → Finset ι), base ⊆ U ∧ (∀ j, blocks j ⊆ U) ∧
      (∀ j, (blocks j).Nonempty) ∧ (∀ j, Disjoint base (blocks j)) ∧
      Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧
      ∀ t : Finset (Fin d), base ∪ t.biUnion blocks ∈ S

lemma P_zero : P 0 := by
  intro K _
  refine ⟨0, ?_⟩
  intro ι _ U S _ hS hd
  have hne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  obtain ⟨s, hs⟩ := hne
  refine ⟨s, Fin.elim0, mem_powerset.1 (hS hs), fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun i => i.elim0, ?_⟩
  intro t
  have : t.biUnion (Fin.elim0 : Fin 0 → Finset ι) = ∅ := by
    ext a
    simp
  rw [this, union_empty]
  exact hs

lemma P_succ (d : ℕ) (ih : P d) : P (d + 1) := by
  intro K hK
  obtain ⟨n', hn'⟩ := ih (2 * K) (by omega)
  set T := 2 ^ n' * (2 ^ n') ^ d with hTdef
  set A := 2 * K * T with hAdef
  have hA : 0 < A := by positivity
  set m := 2 * A ^ 2 with hm
  refine ⟨n' + 2 * m, ?_⟩
  intro ι _ U S hU hS hd
  obtain ⟨U1, hU1, hc1⟩ := exists_subset_card_eq (s := U) (n := n') (by omega)
  have hc2 : #(U \ U1) = 2 * m := by rw [card_sdiff_of_subset hU1]; omega
  have hG := dense_fibres hS hU1 n' (2 * m) K hc1 hc2 hd
  set U2 := U \ U1 with hU2def
  set G := U2.powerset.filter (fun y => 2 ^ n' ≤ 2 * K * #(sec S U1 U2 y)) with hGdef
  have hex : ∀ y, ∃ p : Finset ι × (Fin d → Finset ι), y ∈ G →
      (p.1 ⊆ U1 ∧ (∀ j, p.2 j ⊆ U1) ∧ (∀ j, (p.2 j).Nonempty) ∧ (∀ j, Disjoint p.1 (p.2 j)) ∧
        Pairwise (fun i j => Disjoint (p.2 i) (p.2 j)) ∧
        ∀ t : Finset (Fin d), p.1 ∪ t.biUnion p.2 ∈ sec S U1 U2 y) := by
    intro y
    by_cases hy : y ∈ G
    · have hy' := (mem_filter.1 hy).2
      obtain ⟨b, bl, h⟩ := hn' ι U1 (sec S U1 U2 y) hc1 (sec_sub _ _ _ _) hy'
      exact ⟨(b, bl), fun _ => h⟩
    · exact ⟨(∅, fun _ => ∅), fun h => absurd h hy⟩
  choose f hf using hex
  set D := U1.powerset ×ˢ Fintype.piFinset (fun _ : Fin d => U1.powerset) with hDdef
  have hmaps : ∀ y ∈ G, f y ∈ D := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hf y hy
    simp only [D, mem_product, Fintype.mem_piFinset, mem_powerset]
    exact ⟨h1, h2⟩
  have hD : #D = T := by
    simp only [D, T, card_product, card_powerset, hc1, Fintype.card_piFinset_const]
  have hDne : D.Nonempty := ⟨(∅, fun _ => ∅), by simp [D]⟩
  have hbound := choice_bound A hA
  rw [← hm] at hbound
  have hTC : #D * (m.centralBinom + 1) ≤ #G := by
    rw [hD]
    have : 2 * K * (T * (m.centralBinom + 1)) ≤ 2 * K * #G := by
      calc 2 * K * (T * (m.centralBinom + 1)) = A * (m.centralBinom + 1) := by
            rw [hAdef]; ring
        _ ≤ 2 ^ (2 * m) := hbound
        _ ≤ 2 * K * #G := hG
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨p, -, hY⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hDne hTC
  set Y := G.filter (fun y => f y = p) with hYdef
  have hYsub : Y ⊆ U2.powerset := fun y hy => (mem_filter.1 (mem_filter.1 hy).1).1
  obtain ⟨y, hy, y', hy', hyy, hne⟩ := not_antichain m hYsub hc2 (by omega)
  have hyG := (mem_filter.1 hy).1
  have hfy := (mem_filter.1 hy).2
  have hy'G := (mem_filter.1 hy').1
  have hfy' := (mem_filter.1 hy').2
  have hyU2 := mem_powerset.1 (hYsub hy)
  have hy'U2 := mem_powerset.1 (hYsub hy')
  obtain ⟨hb1, hbl1, hne1, hdis1, hpw1, hmem1⟩ := hf y hyG
  obtain ⟨-, -, -, -, -, hmem2⟩ := hf y' hy'G
  simp only [hfy] at hb1 hbl1 hne1 hdis1 hpw1 hmem1
  simp only [hfy'] at hmem2
  have hdU : Disjoint U1 U2 := disjoint_sdiff
  have hnew : y' \ y ⊆ U2 := sdiff_subset.trans hy'U2
  refine ⟨p.1 ∪ y, Fin.cons (y' \ y) p.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (hb1.trans hU1) (hyU2.trans sdiff_subset)
  · intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact hnew.trans sdiff_subset
    | succ j => simp only [Fin.cons_succ]; exact (hbl1 j).trans hU1
  · intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact sdiff_nonempty.2 (fun h => hne (subset_antisymm hyy h))
    | succ j => simp only [Fin.cons_succ]; exact hne1 j
  · intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact disjoint_union_left.2 ⟨hdU.mono hb1 hnew, disjoint_sdiff⟩
    | succ j =>
      simp only [Fin.cons_succ]
      exact disjoint_union_left.2 ⟨hdis1 j, (hdU.mono (hbl1 j) hyU2).symm⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (hdU.mono (hbl1 j) hnew).symm
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact hdU.mono (hbl1 i) hnew
      | succ j =>
        simp only [Fin.cons_succ]
        exact hpw1 (fun h => hij (by rw [h]))
  · intro t
    rw [union_cons p.1 y y' p.2 hyy t]
    split_ifs
    · exact sec_mem hS hU1 (hmem2 _)
    · exact sec_mem hS hU1 (hmem1 _)

lemma P_all (d : ℕ) : P d := by
  induction d with
  | zero => exact P_zero
  | succ d ih => exact P_succ d ih

end OMA.DHJ2Main

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R1_H2_R1.H2 := by
  intro K d hK
  obtain ⟨n, hn⟩ := OMA.DHJ2Main.P_all d K hK
  refine ⟨n, fun S hS => ?_⟩
  obtain ⟨base, blocks, -, -, h⟩ :=
    hn (Fin n) Finset.univ S (by simp) (fun s _ => by simp) hS
  exact ⟨base, blocks, h⟩

import OMAReductions.R_erdos_404_R1
import Mathlib

-- Compactness argument: the indicator functions of the finite solutions A_k have a cluster point
-- in the compact space ℕ → Bool; its support is an infinite set whose partial factorial sums are
-- divisible by every power of p eventually; enumerate it with Nat.nth.

namespace OMA.Helpers404

open Filter Topology

theorem agree (u : ℕ → ℕ → Bool) : ∃ χ : ℕ → Bool,
    ∀ N K : ℕ, ∃ k ≥ K, ∀ i ≤ N, u k i = χ i := by
  obtain ⟨χ, -, hχ⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ℕ → Bool))).exists_mapClusterPt
    (f := atTop) (u := u) (by simp)
  refine ⟨χ, fun N K => ?_⟩
  have hU : Set.pi (Set.Iic N) (fun i => ({χ i} : Set Bool)) ∈ 𝓝 χ := by
    apply IsOpen.mem_nhds
    · exact isOpen_set_pi (Set.finite_Iic N) (fun i _ => isOpen_discrete _)
    · intro i _; rfl
  have hf := (mapClusterPt_iff_frequently.mp hχ) _ hU
  obtain ⟨k, hk, hmem⟩ := Filter.frequently_atTop.mp hf K
  exact ⟨k, hk, fun i hi => hmem i (Set.mem_Iic.mpr hi)⟩

end OMA.Helpers404

open Filter in
theorem OMA.solution : OMA.R_erdos_404_R1.H2 := by
  intro p m hp hA
  have hp1 : 1 < p := hp.one_lt
  choose A hAsub hmA hdvd using hA
  obtain ⟨χ, hχ⟩ := OMA.Helpers404.agree (fun k i => decide (i ∈ A k))
  -- basic facts
  have hχm : χ m = true := by
    obtain ⟨k, -, hk⟩ := hχ m 0
    have := hk m le_rfl
    simp [hmA k] at this
    exact this
  have hχge : ∀ i, χ i = true → m ≤ i := by
    intro i hi
    obtain ⟨k, -, hk⟩ := hχ i 0
    have := hk i le_rfl
    rw [hi] at this
    simp at this
    exact (Finset.mem_Ico.mp (hAsub k this)).1
  let S : ℕ → ℕ := fun N => ∑ i ∈ (Finset.range (N + 1)).filter (fun i => χ i = true), i.factorial
  have key : ∀ N j, p ^ j ≤ N + 1 → p ^ j ∣ S N := by
    intro N j hj
    obtain ⟨k, hk, hag⟩ := hχ N j
    have htot := hdvd k
    rw [← Finset.sum_filter_add_sum_filter_not (A k) (fun i => i ≤ N)] at htot
    have h1 : (A k).filter (fun i => i ≤ N) = (Finset.range (N + 1)).filter (fun i => χ i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hiN⟩
        have := hag i hiN
        simp [hi] at this
        exact ⟨by omega, this⟩
      · rintro ⟨hiN, hi⟩
        have := hag i (by omega)
        rw [hi] at this
        simp at this
        exact ⟨this, by omega⟩
    rw [h1] at htot
    have hpj : p ^ j ∣ (N + 1).factorial :=
      (Nat.dvd_factorial (by positivity) le_rfl).trans (Nat.factorial_dvd_factorial hj)
    have h2 : p ^ j ∣ ∑ i ∈ (A k).filter (fun i => ¬ i ≤ N), i.factorial := by
      apply Finset.dvd_sum
      intro i hi
      simp only [Finset.mem_filter] at hi
      exact hpj.trans (Nat.factorial_dvd_factorial (by omega))
    exact (Nat.dvd_add_left h2).mp ((pow_dvd_pow p hk).trans htot)
  have Spos : ∀ N, m ≤ N → 0 < S N := by
    intro N hN
    apply Finset.sum_pos (fun i _ => Nat.factorial_pos i)
    exact ⟨m, by simp [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hχm⟩⟩
  have hinf : (Set.ofPred (fun i => χ i = true)).Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hBm : m ≤ B := hB hχm
    have hconst : ∀ N, B ≤ N → S N = S B := by
      intro N hN
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, hi⟩; exact ⟨Nat.lt_succ_of_le (hB hi), hi⟩
      · rintro ⟨h, hi⟩; exact ⟨by omega, hi⟩
    have hlt : S B < p ^ (S B) := Nat.lt_pow_self hp1
    have hd := key (p ^ (S B) + B) (S B) (by omega)
    have e := hconst (p ^ (S B) + B) (by omega)
    rw [e] at hd
    have := Nat.le_of_dvd (Spos B hBm) hd
    omega
  let a : ℕ → ℕ := Nat.nth (fun i => χ i = true)
  have hmono : StrictMono a := Nat.nth_strictMono hinf
  have hmem : ∀ n, χ (a n) = true := Nat.nth_mem_of_infinite hinf
  have ha0 : a 0 = m := by
    show Nat.nth _ 0 = m
    rw [Nat.nth_zero]
    apply le_antisymm
    · exact Nat.sInf_le hχm
    · exact hχge _ (Nat.sInf_mem (s := Set.ofPred (fun i => χ i = true)) ⟨m, hχm⟩)
  have hsum : ∀ j, ∑ i ∈ Finset.range (j + 1), (a i).factorial = S (a j) := by
    intro j
    have himg : (Finset.range (j + 1)).image a
        = (Finset.range (a j + 1)).filter (fun i => χ i = true) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Nat.lt_succ_of_le (hmono.monotone (by omega)), hmem i⟩
      · rintro ⟨hx, hχx⟩
        refine ⟨Nat.count (fun i => χ i = true) x, ?_, Nat.nth_count hχx⟩
        by_contra hc
        have : a j < a (Nat.count (fun i => χ i = true) x) := hmono (by omega)
        have e : a (Nat.count (fun i => χ i = true) x) = x := Nat.nth_count hχx
        omega
    show _ = ∑ i ∈ (Finset.range (a j + 1)).filter (fun i => χ i = true), i.factorial
    rw [← himg, Finset.sum_image (fun x _ y _ h => hmono.injective h)]
  refine ⟨a, hmono, ha0, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [tendsto_atTop]
  intro b
  rw [eventually_atTop]
  refine ⟨p ^ b, fun j hj => ?_⟩
  rw [hsum j]
  have hja : j ≤ a j := hmono.id_le j
  have hpos := Spos (a j) (by rw [← ha0]; exact hmono.monotone (Nat.zero_le j))
  exact (padicValNat_dvd_iff_le hpos.ne').mp (key (a j) b (by omega))

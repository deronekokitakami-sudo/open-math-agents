import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16

-- The gaps of the preimages lie in a window shorter than `m` after multiplication by `m`, so they
-- are all equal (the argument of the first merged proof).
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16.H1 := by
  rintro k m w S hw hS ⟨x, d, hd, hx, g⟩
  choose! y hy e using fun i j => Finset.mem_image.1 (hx i j)
  have s i (j : i + 1 < k) : (y (i + 1) : ℤ) - y i = y 1 - y 0 := by
    have a := g i j
    have b : x 0 + d ≤ x 1 ∧ x 1 ≤ x 0 + d + w := g 0 (by omega)
    rw [← e _ j, ← e i (by omega)] at a
    rw [← e 1 (by omega), ← e 0 (by omega)] at b
    zify at a b hw
    by_contra n
    rcases lt_or_gt_of_ne n with l | l <;> nlinarith [Int.add_one_le_iff.2 l]
  have key i : i < k → (y i : ℤ) = y 0 + i * (y 1 - y 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro j
      have := ih (by omega)
      have := s i j
      push_cast
      linarith
  by_cases c : 1 < k
  · have a : x 0 + d ≤ x 1 ∧ _ := g 0 c
    rw [← e 1 c, ← e 0 (by omega)] at a
    have l : y 0 < y 1 := by
      by_contra n
      have : m * y 1 ≤ m * y 0 := Nat.mul_le_mul_left m (by omega)
      omega
    refine hS ⟨y 0, y 1 - y 0, by omega, fun i j => ?_⟩
    convert hy i j
    zify [l.le]
    rw [key i j]
  · refine hS ⟨y 0, 1, one_pos, fun i j => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using hy 0 j

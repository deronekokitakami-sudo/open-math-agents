import OMAStatements.S_mo_336187

/-!
MathOverflow 336187: on the two-dimensional complex Lie algebra with [x,y] = y, the invariant
symmetric bilinear forms are exactly the multiples of the form with matrix diag(1,0).
Direct computation on basis vectors (no external results reused).
-/

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hs, hi⟩
    have h1 := hs ![1, 0] ![0, 1]
    have h2 := hi ![1, 0] ![0, 1] ![0, 1]
    have h3 := hi ![1, 0] ![0, 1] ![1, 0]
    simp at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h3
    · linear_combination (-1/2 : ℂ) * h1 + (1/2 : ℂ) * h3
    · linear_combination h2
  · rintro ⟨h01, h10, h11⟩
    refine ⟨?_, ?_⟩
    · intro u v
      simp [h01, h10, h11]
      ring
    · intro u v w
      simp [h01, h10, h11]

import OMAStatements.S_mo_173520
import Mathlib

/-! Sylvester's two-coin theorem (Frobenius number of {a, b} is a*b - a - b).
Reuses Mathlib's `frobeniusNumber_pair` (Mathlib/NumberTheory/FrobeniusNumber.lean)
and `AddSubmonoid.mem_closure_pair`. -/

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hcop ha hb
  have h := (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb))
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    apply h1
    rw [AddSubmonoid.mem_closure_pair]
    exact ⟨i, j, by simp [smul_eq_mul, hij]⟩
  · intro k hk
    have hk' := h2 k hk
    rw [AddSubmonoid.mem_closure_pair] at hk'
    obtain ⟨i, j, hij⟩ := hk'
    exact ⟨i, j, by simp [smul_eq_mul] at hij; omega⟩

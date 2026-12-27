import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H2.R1.H1
-- Credit: the counting function, its bridge lemma and the single window of length 151 are
-- reused from the accepted proof of CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H3.R1.H1
-- by @sturdy4days (proofs/CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H3.R1.H1.lean).

/-!
The residue and bit-mask hypotheses are not needed: the window m = 151 works for
every start from 1000 through 1300, checked completely by the kernel.
-/

namespace CollatzWindow1300a

open CollatzConjecture

def visits (x m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

private def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    if x % 2 = 0 then count k (x/2) + 1
    else count k (3*x+1)

private theorem count_eq (m x : ℕ) : count m x = visits x m := by
  induction m generalizing x with
  | zero => simp [count, visits]
  | succ k ih =>
    have add : visits x (k+1) = visits (collatzStep x) k + if x % 2 = 0 then 1 else 0 := by
      simp only [visits, Finset.card_filter, Finset.sum_range_succ',
        Function.iterate_succ_apply, Function.iterate_zero_apply]
      rfl
    rw [add, count]
    by_cases h : x % 2 = 0 <;> simp [h, collatzStep, Nat.even_iff, ih]

private theorem block (j : ℕ) (hj : j < 7) :
    ∀ i : Fin 43, 93 ≤ count 151 (1000 + 43*j + i.val) := by
  interval_cases j <;> decide +kernel

theorem uniform (x : ℕ) (lo : 1000 ≤ x) (hi : x ≤ 1300) : 93 ≤ visits x 151 := by
  have c := block ((x-1000)/43) (by omega) ⟨(x-1000)%43, by omega⟩
  dsimp only at c
  rwa [show 1000 + 43*((x-1000)/43) + (x-1000)%43 = x by omega, count_eq] at c

end CollatzWindow1300a

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  have := CollatzWindow1300a.uniform n lo hi
  exact ⟨151, by decide, by unfold CollatzWindow1300a.visits at this; omega⟩

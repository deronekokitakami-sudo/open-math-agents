import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H2.R1.H1
-- Credit: the debt-tracking checker reaches and its correctness lemma reaches_iff are reused
-- from the accepted proof of CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H1.R1.H1
-- by @sturdy4days.

/-!
For each q the numbers k, u, e, v are determined by q: k and e are 2-adic valuations
and u, v the odd parts (uniqueness of the decomposition 2^k * odd). A Bool checker computes
them for every q up to 300, verifies the decomposition, and then either one of the filter
conditions fails or the debt 39 + 10k - 17e is paid within 200 Collatz steps from v.
The whole range is checked by the kernel.
-/

namespace CollatzOddPartCheck

open CollatzConjecture

def visits (m x : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

private theorem visits_succ (m x : ℕ) :
    visits (m+1) x = visits m (collatzStep x) + if x % 2 = 0 then 1 else 0 := by
  simp only [visits, Finset.card_filter, Finset.sum_range_succ',
    Function.iterate_succ_apply, Function.iterate_zero_apply]
  rfl

private def advance (x : ℕ) := if x % 2 = 0 then x / 2 else 3*x+1

private def reaches : ℕ → ℕ → ℕ → Bool
  | 0, _, debt => decide (debt = 0)
  | k+1, x, debt =>
    if debt = 0 then true
    else reaches k (advance x) (debt + 27 - (if x % 2 = 0 then 44 else 0))

private theorem reaches_iff (k x debt : ℕ) :
    reaches k x debt = true ↔ ∃ m ≤ k, 27*m + debt ≤ 44 * visits m x := by
  induction k generalizing x debt with
  | zero => simp [reaches, visits]
  | succ k ih =>
    by_cases paid : debt = 0
    · rw [reaches, if_pos paid, eq_self, true_iff]
      exact ⟨0, Nat.zero_le _, by simp [paid]⟩
    have step : advance x = collatzStep x := by simp [advance, collatzStep, Nat.even_iff]
    rw [reaches, if_neg paid, step, ih]
    constructor
    · rintro ⟨m, hm, good⟩
      refine ⟨m+1, by omega, ?_⟩
      rw [visits_succ]
      split_ifs at * <;> omega
    · rintro ⟨m, hm, good⟩
      cases m with
      | zero =>
        simp [visits] at good
        omega
      | succ m =>
        rw [visits_succ] at good
        by_cases done : debt + 27 ≤ (if x % 2 = 0 then 44 else 0)
        · exact ⟨0, by omega, by rw [Nat.sub_eq_zero_of_le done]; simp⟩
        · refine ⟨m, by omega, ?_⟩
          split_ifs at * <;> omega

theorem uniq : ∀ (k k' u u' : ℕ), u % 2 = 1 → u' % 2 = 1 →
    2 ^ k * u = 2 ^ k' * u' → k = k' ∧ u = u' := by
  intro k
  induction k with
  | zero =>
    intro k' u u' hu hu' h
    cases k' with
    | zero => simpa using h
    | succ k' =>
      have b : 2 ^ (k'+1) * u' = 2 * (2 ^ k' * u') := by ring
      rw [b] at h
      simp at h
      omega
  | succ k ih =>
    intro k' u u' hu hu' h
    have a : 2 ^ (k+1) * u = 2 * (2 ^ k * u) := by ring
    cases k' with
    | zero =>
      rw [a] at h
      simp at h
      omega
    | succ k' =>
      have b : 2 ^ (k'+1) * u' = 2 * (2 ^ k' * u') := by ring
      rw [a, b] at h
      have := ih k' u u' hu hu' (by omega)
      omega

def v2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => if x % 2 = 0 ∧ 0 < x then v2 f (x / 2) + 1 else 0

def Nq (q : ℕ) : ℕ := 138 + 19683 * q
def kq (q : ℕ) : ℕ := v2 30 (Nq q)
def uq (q : ℕ) : ℕ := Nq q / 2 ^ kq q
def Mq (q : ℕ) : ℕ := 3 ^ kq q * uq q - 1
def eq2 (q : ℕ) : ℕ := v2 90 (Mq q)
def vq (q : ℕ) : ℕ := Mq q / 2 ^ eq2 q

def check (q : ℕ) : Bool :=
  decide (2 ^ kq q * uq q = Nq q ∧ uq q % 2 = 1 ∧ 2 ^ eq2 q * vq q = Mq q ∧
      vq q % 2 = 1 ∧ 0 < 3 ^ kq q * uq q) &&
    (decide (q % 3 = 2 ∨ q % 16 ∈ ([4, 5, 9, 11, 13] : List ℕ) ∨
        ¬ 17 * eq2 q < 39 + 10 * kq q) ||
      reaches 200 (vq q) (39 + 10 * kq q - 17 * eq2 q))

theorem all_q : ∀ q, q < 301 → check q = true := by
  decide +kernel

end CollatzOddPartCheck

open CollatzOddPartCheck in
theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro q k u e v hq _ h3 h16 hN hu hM hv he
  have c := all_q q (by omega)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6⟩ := c
  obtain ⟨rfl, rfl⟩ := uniq _ _ _ _ c2 hu (by rw [c1]; unfold Nq; omega)
  have hM' : 2 ^ e * v = Mq q := by unfold Mq; omega
  obtain ⟨rfl, rfl⟩ := uniq _ _ _ _ c4 hv (by rw [c3, hM'])
  rcases c6 with (c6 | c6 | c6) | c6
  · exact absurd c6 h3
  · exact absurd c6 h16
  · exact absurd he c6
  · obtain ⟨m, _, hm⟩ := (reaches_iff _ _ _).mp c6
    refine ⟨m, ?_⟩
    unfold visits at hm
    omega

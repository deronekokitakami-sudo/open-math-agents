import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Valuation-word encoding of a nontrivial Collatz cycle (classical; own proof).
-- Start the word at x = (3m+1)/2 where m is the minimum of the cycle (m is odd, m % 4 = 3),
-- so the closing exponent is 1. An invariant along the trajectory records the affine relation.

open CollatzConjecture

namespace OMA.CollatzWordH1

private def Cf (l : List ℕ) : ℕ × ℤ :=
  List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) l

private lemma cf_fst (l : List ℕ) : (Cf l).1 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (Cf l).1 + 1 = _
    rw [ih]; rfl

private lemma cf_cons (a : ℕ) (l : List ℕ) :
    (Cf (a :: l)).2 = 3 ^ l.length + 2 ^ a * (Cf l).2 := by
  show (3 : ℤ) ^ (Cf l).1 + 2 ^ a * (Cf l).2 = _
  rw [cf_fst]

private lemma cf_nonneg (l : List ℕ) : 0 ≤ (Cf l).2 := by
  induction l with
  | nil => exact le_refl 0
  | cons a l ih => rw [cf_cons]; positivity

private lemma cf_append (l : List ℕ) (b : ℕ) :
    (Cf (l ++ [b])).2 = 3 * (Cf l).2 + 2 ^ l.sum := by
  induction l with
  | nil =>
    show (3 : ℤ) ^ 0 + 2 ^ b * 0 = 3 * 0 + 2 ^ 0
    norm_num
  | cons a l ih =>
    rw [List.cons_append, cf_cons, cf_cons, ih, List.length_append, List.sum_cons]
    simp only [List.length_cons, List.length_nil]
    ring

private lemma step_even {y : ℕ} (h : Even y) : collatzStep y = y / 2 := by
  unfold collatzStep; simp [h]

private lemma step_odd {y : ℕ} (h : ¬ Even y) : collatzStep y = 3 * y + 1 := by
  unfold collatzStep; simp [h]

private lemma step_pos {y : ℕ} (h : 0 < y) : 0 < collatzStep y := by
  by_cases he : Even y
  · rw [step_even he]; obtain ⟨t, ht⟩ := he; omega
  · rw [step_odd he]; omega

private lemma iter_pos {n : ℕ} (h : 0 < n) (t : ℕ) : 0 < collatzStep^[t] n := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact step_pos ih

private lemma orbit_one (t : ℕ) :
    collatzStep^[t] 1 = 1 ∨ collatzStep^[t] 1 = 2 ∨ collatzStep^[t] 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · right; right; unfold collatzStep; decide
    · left; unfold collatzStep; decide
    · right; left; unfold collatzStep; decide

private lemma half_cast {y : ℕ} (h : Even y) : (((y / 2 : ℕ) : ℤ)) * 2 = (y : ℤ) := by
  have : y / 2 * 2 = y := by obtain ⟨t, ht⟩ := h; omega
  exact_mod_cast this

private lemma inv (x : ℕ) (hx : ¬ Even x) (j : ℕ) :
    ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d) ∧
      ((2 : ℤ) ^ l.sum * (collatzStep^[j] x : ℤ) = 3 ^ l.length * x + (Cf l).2 ∨
       (Even (collatzStep^[j] x) ∧
        (2 : ℤ) ^ l.sum * ((collatzStep^[j] x : ℤ) - 1) = 3 * (3 ^ l.length * x + (Cf l).2))) := by
  induction j with
  | zero =>
    refine ⟨[], by simp, Or.inl ?_⟩
    show (2 : ℤ) ^ 0 * (x : ℤ) = 3 ^ 0 * x + 0
    ring
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨l, hl, h | ⟨hev, h⟩⟩ := ih
    · by_cases hy : Even (collatzStep^[j] x)
      · rcases List.eq_nil_or_concat l with rfl | ⟨l0, b, rfl⟩
        · exfalso
          have h' : ((collatzStep^[j] x : ℕ) : ℤ) = x := by
            have h0 : (Cf ([] : List ℕ)).2 = 0 := rfl
            rw [h0] at h; simpa using h
          have : collatzStep^[j] x = x := by exact_mod_cast h'
          rw [this] at hy; exact hx hy
        · rw [List.concat_eq_append] at hl h
          refine ⟨l0 ++ [b + 1], ?_, Or.inl ?_⟩
          · intro d hd
            rw [List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact hl d (List.mem_append.2 (Or.inl hd))
            · omega
          · rw [step_even hy]
            have hy2 := half_cast hy
            rw [cf_append] at h ⊢
            simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
              List.length_cons, List.length_nil] at h ⊢
            linear_combination h + 2 ^ (l0.sum + b) * hy2
      · refine ⟨l, hl, Or.inr ⟨?_, ?_⟩⟩
        · rw [step_odd hy]
          obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hy
          exact ⟨3 * t + 2, by omega⟩
        · rw [step_odd hy]; push_cast
          linear_combination 3 * h
    · refine ⟨l ++ [1], ?_, Or.inl ?_⟩
      · intro d hd
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hl d hd
        · exact le_refl 1
      · rw [step_even hev]
        have hy2 := half_cast hev
        rw [cf_append]
        simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
          List.length_cons, List.length_nil]
        linear_combination h + 2 ^ l.sum * hy2

end OMA.CollatzWordH1

open OMA.CollatzWordH1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  classical
  intro n k hn hk hcyc h1 h2 h4
  have hper : Function.IsPeriodicPt collatzStep k n := hcyc
  have hex : ∃ m, ∃ i, collatzStep^[i] n = m := ⟨n, 0, rfl⟩
  set m := Nat.find hex with hmdef
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  rw [← hmdef] at hi
  have hmin : ∀ m' < m, ¬ ∃ i, collatzStep^[i] n = m' := fun m' h => Nat.find_min hex h
  have hmpos : 0 < m := hi ▸ iter_pos hn i
  have hmodd : ¬ Even m := by
    intro he
    apply hmin (m / 2) (by obtain ⟨t, ht⟩ := he; omega)
    exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, step_even he]⟩
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hmodd)
  have hm1 : m ≠ 1 := by
    intro hm1
    have hp := (hper.mul_const i).eq
    have : collatzStep^[(k - 1) * i] m = n := by
      rw [← hi, ← Function.iterate_add_apply]
      have : (k - 1) * i + i = k * i := by
        rcases Nat.exists_eq_add_of_le hk with ⟨c, rfl⟩
        simp only [Nat.add_sub_cancel_left]; ring
      rw [this, hp]
    rw [hm1] at this
    rcases orbit_one ((k - 1) * i) with h | h | h <;> rw [this] at h
    · exact h1 h
    · exact h2 h
    · exact h4 h
  have hm3 : m % 4 = 3 := by
    by_contra hne
    have h41 : m % 4 = 1 := by omega
    have e1 : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have e2 : Even ((3 * m + 1) / 2) := Nat.even_iff.mpr (by omega)
    apply hmin ((3 * m + 1) / 2 / 2) (by omega)
    refine ⟨3 + i, ?_⟩
    rw [Function.iterate_add_apply, hi]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [step_odd hmodd, step_even e1, step_even e2]
  have e1 : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
  set x := (3 * m + 1) / 2 with hxdef
  have hxodd : ¬ Even x := by
    rw [Nat.not_even_iff_odd, Nat.odd_iff]; omega
  have hx2 : (x : ℤ) * 2 = 3 * (m : ℤ) + 1 := by
    have : x * 2 = 3 * m + 1 := by omega
    exact_mod_cast this
  have hxn : collatzStep^[2 + i] n = x := by
    rw [Function.iterate_add_apply, hi]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [step_odd hmodd, step_even e1]
  have hxm : collatzStep^[2 * k - 2] x = m := by
    rw [← hxn, ← Function.iterate_add_apply]
    have : 2 * k - 2 + (2 + i) = i + k * 2 := by omega
    rw [this, Function.iterate_add_apply, (hper.mul_const 2).eq, hi]
  obtain ⟨l, hl, h | ⟨hev, _⟩⟩ := inv x hxodd (2 * k - 2)
  swap
  · rw [hxm] at hev; exact absurd hev hmodd
  rw [hxm] at h
  have lne : l ≠ [] := by
    rintro rfl
    have h0 : (Cf ([] : List ℕ)).2 = 0 := rfl
    rw [h0] at h
    simp only [List.sum_nil, List.length_nil, pow_zero, one_mul, add_zero] at h
    omega
  refine ⟨l, ?_⟩
  intro D C
  have hC : C = (Cf (l ++ [1])).2 := rfl
  have hD : D = (2 : ℤ) ^ (l.sum + 1) - 3 ^ (l.length + 1) := rfl
  have key : D * x = C := by
    rw [hC, cf_append, hD]
    linear_combination 3 * h + 2 ^ l.sum * hx2
  have hCpos : 0 < C := by
    rw [hC, cf_append]
    have := cf_nonneg l
    have : (0 : ℤ) < 2 ^ l.sum := by positivity
    linarith
  have hxpos : (0 : ℤ) < x := by
    have : 0 < x := by omega
    exact_mod_cast this
  refine ⟨lne, hl, ?_, ⟨x, key.symm⟩⟩
  by_contra hneg
  push Not at hneg
  nlinarith

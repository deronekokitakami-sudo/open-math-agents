import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H2
-- Adapted from the merged file proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H3.lean (sibling H3).
-- (via the sibling H1 proof, same checker, range [600000, 900000) changed to [900000, 1200000)).
-- Every n in [900000, 1200000) drops below itself under the Collatz map; this is checked
-- for all n in the range (the sieve premise of H2 is not needed).
-- The Boolean checker (cstep, dropsBelow, checkBlock and their soundness lemmas) is adapted
-- from the merged file proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H2.lean

open CollatzConjecture

namespace OMACollatzH2Check

def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  unfold cstep CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]

def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (cstep x)

lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (cstep x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

def checkQ (q : ℕ) : Bool :=
  if Nat.blt q 900000 || Nat.ble 1200000 q then true else dropsBelow q 400 q

lemma c0 : checkBlock checkQ 900000 16 = true := by decide +kernel
lemma c1 : checkBlock checkQ 965536 16 = true := by decide +kernel
lemma c2 : checkBlock checkQ 1031072 16 = true := by decide +kernel
lemma c3 : checkBlock checkQ 1096608 16 = true := by decide +kernel
lemma c4 : checkBlock checkQ 1162144 16 = true := by decide +kernel

lemma checkQ_range (q : ℕ) (h1 : 900000 ≤ q) (h2 : q < 1200000) : checkQ q = true := by
  by_cases a1 : q < 965536
  · exact checkBlock_sound 16 _ q c0 h1 (by norm_num; omega)
  by_cases a2 : q < 1031072
  · exact checkBlock_sound 16 _ q c1 (by omega) (by norm_num; omega)
  by_cases a3 : q < 1096608
  · exact checkBlock_sound 16 _ q c2 (by omega) (by norm_num; omega)
  by_cases a4 : q < 1162144
  · exact checkBlock_sound 16 _ q c3 (by omega) (by norm_num; omega)
  · exact checkBlock_sound 16 _ q c4 (by omega) (by norm_num; omega)

lemma drops (n : ℕ) (h1 : 900000 ≤ n) (h2 : n < 1200000) :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  have h := checkQ_range n h1 h2
  unfold checkQ at h
  cases hb : (Nat.blt n 900000 || Nat.ble 1200000 n)
  · rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact dropsBelow_sound n 400 n h
  · simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
    omega

end OMACollatzH2Check

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro n h1 h2 _
  exact OMACollatzH2Check.drops n h1 h2

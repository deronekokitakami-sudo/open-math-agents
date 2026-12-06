import OMAReductions.R_oeis_a309580_R1
import Mathlib

/-!
Classification of the primes for which the Pell matrix M = [[0,1],[1,2]] over ZMod p has no
nonidentity scalar power below its order.
* The condition is equivalent to: every scalar power of M is the identity.
* p = 2: M has order 2 and M is not scalar.
* 2 not a square: with N = M - 1, N^2 = 2, Frobenius and Euler's criterion give M^p = 1 - N,
  so M^(p+1) = -1, a scalar power different from 1.
* 2 = r^2: Binet formulas (1 + r)^k, (1 - r)^k in terms of Pell numbers; M^k is scalar iff the
  two powers agree, and is 1 iff both are 1. As (1 + r)(1 - r) = -1, this happens exactly when
  4 does not divide the order of 1 + r (for every root r).
The lemmas pell_power, matrix_order_pos and pell_zero_iff_scalar are copied from
reductions/oeis-a309580.R1.lean, where they are private.
-/

namespace OMA.A309580H1

open OMA.S_oeis_a309580

-- copied from reductions/oeis-a309580.R1.lean
theorem pell_power (p k : ℕ) :
    ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) =
      !![(pell (k + 1) : ZMod p) - 2 * pell k, pell k;
         pell k, pell (k + 1)] := by
  induction k with
  | zero =>
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pell]
  | succ k ih =>
    have hr : (pell (k + 2) : ZMod p) = 2 * (pell (k + 1) : ZMod p) + pell k := by
      simp [pell]
    rw [pow_succ', ih]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr] <;> ring

-- copied from reductions/oeis-a309580.R1.lean
theorem matrix_order_pos (p : ℕ) (hp : p.Prime) :
    0 < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 2]
  let D : Matrix (Fin 2) (Fin 2) (ZMod p) := !![-2, 1; 1, 0]
  have hd : M * D = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_two]
  have dg : D * M = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_two]
  let U : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ := ⟨M, D, hd, dg⟩
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite U)
  apply orderOf_pos_iff.mpr
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, hk, by simpa [U, M] using congrArg Units.val he⟩

-- copied from reductions/oeis-a309580.R1.lean
theorem pell_zero_iff_scalar (p k : ℕ) :
    p ∣ pell k ↔ ∃ t : ZMod p,
      ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1 := by
  rw [← ZMod.natCast_eq_zero_iff, pell_power]
  constructor
  · intro h
    refine ⟨(pell (k + 1) : ZMod p), ?_⟩
    rw [h]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply]
  · rintro ⟨t, ht⟩
    have h := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 0 1) ht
    simpa [Matrix.smul_apply, Matrix.one_apply] using h

theorem lhs_iff (p : ℕ) (hp : p.Prime) :
    (∀ k : ℕ, k < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) →
      (∃ t : ZMod p,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) → k = 0) ↔
    (∀ k : ℕ, (∃ t : ZMod p,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) →
        (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k = 1) := by
  constructor
  · intro h k hk
    have h0 := h (k % orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (Nat.mod_lt _ (matrix_order_pos p hp)) (by rw [pow_mod_orderOf]; exact hk)
    rw [← pow_mod_orderOf, h0, pow_zero]
  · intro h k hlt hk
    exact Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one (h k hk)) hlt

theorem case_two :
    ∀ k : ℕ, k < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) →
      (∃ t : ZMod 2,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ k) = t • 1) → k = 0 := by
  have hsq : (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2 = 1 := by
    rw [pell_power]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pell] <;> decide
  have hne : (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 := by
    intro h
    have := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod 2) => T 0 1) h
    simp at this
  have ho := orderOf_eq_prime hsq hne
  intro k hk ht
  rw [ho] at hk
  interval_cases k
  · rfl
  · exfalso
    obtain ⟨t, ht⟩ := ht
    have := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod 2) => T 0 1) ht
    simp at this

theorem two_ne (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

theorem nonsq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h2 : (2 : ZMod p) ^ (p / 2) = -1) :
    (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p + 1) = -1 := by
  have hodd : p = 2 * (p / 2) + 1 := by
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exfalso
        rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
        · omega
        · exact hp2 h'.symm
      · exact h
    omega
  have hM : (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      1 + !![-1, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hN2 : (!![-1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 = (2 : ZMod p) • 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have aux : ∀ m : ℕ, (!![-1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (2 * m + 1) =
      (2 : ZMod p) ^ m • !![-1, 1; 1, 1] := fun m => by
    rw [pow_succ, pow_mul, hN2, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hNp := aux (p / 2)
  rw [← hodd] at hNp
  have hMp : (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p =
      1 - !![-1, 1; 1, 1] := by
    rw [hM, add_pow_char_of_commute p (Commute.one_left _), one_pow, hNp, h2, neg_smul,
      one_smul, sub_eq_add_neg]
  rw [pow_succ, hMp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem binet (p : ℕ) (r : ZMod p) (hr : r ^ 2 = 2) (k : ℕ) :
    (1 + r) ^ k = ((pell (k + 1) : ZMod p) - pell k) + r * pell k ∧
    (1 - r) ^ k = ((pell (k + 1) : ZMod p) - pell k) - r * pell k := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    have hr' : ((pell (k + 1 + 1) : ℕ) : ZMod p) = 2 * (pell (k + 1) : ZMod p) + pell k := by
      rw [show pell (k + 1 + 1) = 2 * pell (k + 1) + pell k from rfl]
      push_cast
      ring
    rw [pow_succ, pow_succ, ih.1, ih.2]
    constructor
    · linear_combination (pell k : ZMod p) * hr - hr'
    · linear_combination (pell k : ZMod p) * hr - hr'

theorem scalar_iff (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (r : ZMod p) (hr : r ^ 2 = 2) (k : ℕ) :
    (∃ t : ZMod p, ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) ↔
      (1 + r) ^ k = (1 - r) ^ k := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply h2
    rw [← hr]
    ring
  rw [← pell_zero_iff_scalar, ← ZMod.natCast_eq_zero_iff, (binet p r hr k).1, (binet p r hr k).2]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have h' : (2 * r) * (pell k : ZMod p) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' (mul_ne_zero h2 hr0)
    · exact h''

theorem one_iff (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (r : ZMod p) (hr : r ^ 2 = 2) (k : ℕ) :
    ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = 1 ↔
      (1 + r) ^ k = 1 ∧ (1 - r) ^ k = 1 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply h2
    rw [← hr]
    ring
  have e : ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = 1 ↔
      (pell k : ZMod p) = 0 ∧ (pell (k + 1) : ZMod p) = 1 := by
    rw [pell_power]
    constructor
    · intro h
      have h01 := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 0 1) h
      have h11 := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 1 1) h
      simp at h01 h11
      exact ⟨h01, h11⟩
    · rintro ⟨h0, h1⟩
      rw [h0, h1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  rw [e, (binet p r hr k).1, (binet p r hr k).2]
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    have h' : (2 * r) * (pell k : ZMod p) = 0 := by linear_combination h0 - h1
    have hy : (pell k : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' (mul_ne_zero h2 hr0)
      · exact h''
    refine ⟨hy, ?_⟩
    rw [hy] at h0
    linear_combination h0

theorem natL (n j : ℕ) (h4 : ¬ 4 ∣ n) (h : n ∣ 4 * j) : n ∣ 2 * j := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : ¬ 2 ∣ m := by
      rintro ⟨q, rfl⟩
      exact h4 ⟨q, by omega⟩
    have hc : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2
    subst hm
    obtain ⟨q, hq⟩ := h
    have h1 : m ∣ 2 * j := ⟨q, by ring_nf at hq ⊢; omega⟩
    have h2 : m ∣ j := hc.symm.dvd_of_dvd_mul_left h1
    obtain ⟨s, rfl⟩ := h2
    exact ⟨s, by ring⟩
  · have hc : Nat.Coprime 2 n :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rintro ⟨q, rfl⟩; omega)
    have h1 : n ∣ 2 * (2 * j) := by rwa [show 2 * (2 * j) = 4 * j by ring]
    exact hc.symm.dvd_of_dvd_mul_left h1

theorem grp {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F) (hab : a * b = -1)
    (hn : 0 < orderOf a) :
    (∀ k : ℕ, a ^ k = b ^ k → a ^ k = 1) ↔ ¬ 4 ∣ orderOf a := by
  have hne : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  constructor
  · rintro h ⟨m, hm⟩
    have mpos : 0 < m := by omega
    have hc2 : a ^ (2 * m) * a ^ (2 * m) = 1 := by
      rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring, ← hm, pow_orderOf_eq_one]
    have hc1 : a ^ (2 * m) ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
      omega
    have hc : a ^ (2 * m) = -1 := by
      have : (a ^ (2 * m) - 1) * (a ^ (2 * m) + 1) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h') hc1
      · linear_combination h'
    have hb : b ^ (2 * m) = -1 := by
      have : (a * b) ^ (2 * m) = 1 := by rw [hab, pow_mul]; simp
      rw [mul_pow, hc] at this
      linear_combination -this
    exact hc1 (h (2 * m) (by rw [hc, hb]))
  · intro h4 k hk
    have key : a ^ (2 * k) = (-1) ^ k := by
      rw [two_mul, pow_add]
      calc a ^ k * a ^ k = a ^ k * b ^ k := by rw [hk]
        _ = (a * b) ^ k := (mul_pow a b k).symm
        _ = (-1) ^ k := by rw [hab]
    rcases Nat.even_or_odd k with hev | hod
    · rw [hev.neg_one_pow] at key
      obtain ⟨j, hj⟩ := hev
      have d1 := orderOf_dvd_of_pow_eq_one key
      have d2 : orderOf a ∣ 2 * j := natL _ _ h4 (by rw [show 4 * j = 2 * k by omega]; exact d1)
      rw [orderOf_dvd_iff_pow_eq_one] at d2
      rw [hj, ← two_mul]
      exact d2
    · rw [hod.neg_one_pow] at key
      exfalso
      have k4 : a ^ (4 * k) = 1 := by
        rw [show 4 * k = 2 * k * 2 by ring, pow_mul, key]
        simp
      have d2 : orderOf a ∣ 2 * k := natL _ _ h4 (orderOf_dvd_of_pow_eq_one k4)
      rw [orderOf_dvd_iff_pow_eq_one, key] at d2
      exact hne d2

theorem split (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (r : ZMod p) (hr : r ^ 2 = 2) :
    ((∀ k : ℕ, (∃ t : ZMod p,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) →
        (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k = 1) ↔
      ¬ 4 ∣ orderOf (1 + r)) := by
  have hab : (1 + r) * (1 - r) = -1 := by linear_combination (-1 : ZMod p) * hr
  have ha0 : (1 + r) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    apply h2
    linear_combination 2 * hab
  have hpos : 0 < orderOf (1 + r) := by
    have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
    have := (Fact.out : p.Prime).two_le
    exact Nat.pos_of_dvd_of_pos hd (by omega)
  rw [← grp h2 (1 + r) (1 - r) hab hpos]
  constructor
  · intro hQ k hk
    exact ((one_iff p h2 r hr k).mp (hQ k ((scalar_iff p h2 r hr k).mpr hk))).1
  · intro h k hk
    have e := (scalar_iff p h2 r hr k).mp hk
    rw [one_iff p h2 r hr k]
    exact ⟨h k e, by rw [← e]; exact h k e⟩

end OMA.A309580H1

open OMA.A309580H1 in
theorem OMA.solution : OMA.R_oeis_a309580_R1.H1 := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact iff_of_true case_two (Or.inl rfl)
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := two_ne p hp hp2
  rw [lhs_iff p hp]
  by_cases hsq : IsSquare (2 : ZMod p)
  · obtain ⟨r, hr⟩ := hsq
    have hr2 : r ^ 2 = 2 := by rw [hr, sq]
    have hmod := (ZMod.exists_sq_eq_two_iff hp2).mp ⟨r, hr⟩
    rcases hmod with h1 | h7
    · constructor
      · intro hQ
        exact Or.inr (Or.inr ⟨h1, r, hr2, (split p h2 r hr2).mp hQ⟩)
      · rintro (h | h | ⟨_, s, hs, hs4⟩)
        · exact absurd h hp2
        · omega
        · exact (split p h2 s hs).mpr hs4
    · have hab : (1 + r) * (1 - r) = -1 := by linear_combination (-1 : ZMod p) * hr2
      have ha0 : (1 + r) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hab
        apply h2
        linear_combination 2 * hab
      have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
      have h4 : ¬ 4 ∣ orderOf (1 + r) := by
        intro h
        have := dvd_trans h hd
        omega
      exact iff_of_true ((split p h2 r hr2).mpr h4) (Or.inr (Or.inl h7))
  · have hmod : ¬ (p % 8 = 1 ∨ p % 8 = 7) := fun h =>
      hsq ((ZMod.exists_sq_eq_two_iff hp2).mpr h)
    have hpow : (2 : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p h2).resolve_left
        (fun h => hsq ((ZMod.euler_criterion p h2).mpr h))
    apply iff_of_false
    · intro hQ
      have hm := nonsq p hp2 hpow
      have h1 := hQ (p + 1) ⟨-1, by rw [hm, neg_smul, one_smul]⟩
      rw [hm] at h1
      have h00 := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 0 0) h1
      simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      apply h2
      linear_combination -h00
    · rintro (h | h | ⟨h, _⟩)
      · exact hp2 h
      · exact hmod (Or.inr h)
      · exact hmod (Or.inl h)

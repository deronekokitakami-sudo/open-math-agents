import OMAReductions.R_oeis_a295344_R1

-- Step oeis-a295344.R1.H1 of reductions/oeis-a295344.R1.lean (reduction credit: @nixhound).
-- At most three lattice points in a closed disk of radius n: a center with denominator d
-- exists, namely a point, the midpoint of a side (non-acute case) or the circumcenter
-- (acute case, d = 2 * cross product). Classical elementary geometry.

namespace OMA.A295344H1

def Good (n : ℕ) (d u v : ℤ) (P : ℤ × ℤ) : Prop :=
  (d*P.1-u)^2 + (d*P.2-v)^2 ≤ ((n:ℤ)*d)^2

def Concl (n : ℕ) (A B C : ℤ × ℤ) : Prop :=
  ∃ d u v : ℤ, 1 ≤ d ∧ d ≤ 16*(n:ℤ)^2+2 ∧ 0 ≤ u ∧ u ≤ 2*n*d ∧ 0 ≤ v ∧ v ≤ 2*n*d ∧
    Good n d u v A ∧ Good n d u v B ∧ Good n d u v C

def InBox (n : ℕ) (P : ℤ × ℤ) : Prop := 0 ≤ P.1 ∧ P.1 ≤ 2*n ∧ 0 ≤ P.2 ∧ P.2 ≤ 2*n

lemma concl_rot {n : ℕ} {A B C : ℤ × ℤ} (h : Concl n B C A) : Concl n A B C := by
  obtain ⟨d,u,v,h1,h2,h3,h4,h5,h6,gB,gC,gA⟩ := h
  exact ⟨d,u,v,h1,h2,h3,h4,h5,h6,gA,gB,gC⟩

lemma concl_swap {n : ℕ} {A B C : ℤ × ℤ} (h : Concl n A C B) : Concl n A B C := by
  obtain ⟨d,u,v,h1,h2,h3,h4,h5,h6,gA,gC,gB⟩ := h
  exact ⟨d,u,v,h1,h2,h3,h4,h5,h6,gA,gB,gC⟩

/-- Non-acute at C: the midpoint of AB. -/
lemma obtuse (n : ℕ) (A B C : ℤ × ℤ) (hA : InBox n A) (hB : InBox n B)
    (hAB : (A.1-B.1)^2+(A.2-B.2)^2 ≤ 4*(n:ℤ)^2)
    (hC : (A.1-C.1)*(B.1-C.1)+(A.2-C.2)*(B.2-C.2) ≤ 0) : Concl n A B C := by
  obtain ⟨a1,a2⟩ := A
  obtain ⟨b1,b2⟩ := B
  obtain ⟨c1,c2⟩ := C
  simp only [InBox] at hA hB hAB hC
  refine ⟨2, a1+b1, a2+b2, by norm_num, by nlinarith [sq_nonneg (n:ℤ)], by omega, by omega,
    by omega, by omega, ?_, ?_, ?_⟩ <;> simp only [Good] <;> nlinarith

lemma key (x1 x2 y1 y2 z1 z2 n : ℝ)
    (pA : 0 ≤ x1*y1+x2*y2) (pB : 0 ≤ (x1*x1+x2*x2) - (x1*y1+x2*y2))
    (pC : 0 ≤ (y1*y1+y2*y2) - (x1*y1+x2*y2))
    (h0 : z1^2+z2^2 ≤ n^2) (hx : (x1-z1)^2+(x2-z2)^2 ≤ n^2)
    (hy : (y1-z1)^2+(y2-z2)^2 ≤ n^2) :
    (y2*(x1^2+x2^2) - x2*(y1^2+y2^2))^2 + (x1*(y1^2+y2^2) - y1*(x1^2+x2^2))^2
      ≤ 4*(x1*y2-x2*y1)^2*n^2 := by
  have hal := mul_nonneg (add_nonneg pB pC) pA
  have hbe := mul_nonneg (add_nonneg pA pC) pB
  have hga := mul_nonneg (add_nonneg pA pB) pC
  have h1 := mul_le_mul_of_nonneg_left h0 hal
  have h2 := mul_le_mul_of_nonneg_left hx hbe
  have h3 := mul_le_mul_of_nonneg_left hy hga
  have s1 := sq_nonneg (2*(x1*y2-x2*y1)*z1 - (y2*(x1^2+x2^2) - x2*(y1^2+y2^2)))
  have s2 := sq_nonneg (2*(x1*y2-x2*y1)*z2 - (x1*(y1^2+y2^2) - y1*(x1^2+x2^2)))
  linear_combination 2*h1 + 2*h2 + 2*h3 + s1 + s2

lemma div_bound {D U S M : ℤ} (hD : 0 < D) (h : D*U = S) (h0 : 0 ≤ S) (h1 : S ≤ D*M) :
    0 ≤ U ∧ U ≤ M := by
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

/-- Acute case with positive orientation: the circumcenter, d = 2D. -/
lemma acute (n : ℕ) (a1 a2 b1 b2 c1 c2 : ℤ) (w1 w2 : ℝ)
    (hA : InBox n (a1,a2)) (hB : InBox n (b1,b2)) (hC : InBox n (c1,c2))
    (dA : ((a1:ℝ)-w1)^2+((a2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (dB : ((b1:ℝ)-w1)^2+((b2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (dC : ((c1:ℝ)-w1)^2+((c2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (pA : 0 ≤ (b1-a1)*(c1-a1)+(b2-a2)*(c2-a2))
    (pB : 0 ≤ (a1-b1)*(c1-b1)+(a2-b2)*(c2-b2))
    (pC : 0 ≤ (a1-c1)*(b1-c1)+(a2-c2)*(b2-c2))
    (hD : 0 < (b1-a1)*(c2-a2)-(b2-a2)*(c1-a1))
    (hxn : (a1-b1)^2+(a2-b2)^2 ≤ 4*(n:ℤ)^2) (hyn : (a1-c1)^2+(a2-c2)^2 ≤ 4*(n:ℤ)^2) :
    Concl n (a1,a2) (b1,b2) (c1,c2) := by
  obtain ⟨x1, rfl⟩ : ∃ x1, b1 = a1 + x1 := ⟨b1 - a1, by ring⟩
  obtain ⟨x2, rfl⟩ : ∃ x2, b2 = a2 + x2 := ⟨b2 - a2, by ring⟩
  obtain ⟨y1, rfl⟩ : ∃ y1, c1 = a1 + y1 := ⟨c1 - a1, by ring⟩
  obtain ⟨y2, rfl⟩ : ∃ y2, c2 = a2 + y2 := ⟨c2 - a2, by ring⟩
  simp only [InBox] at hA hB hC
  have pA' : 0 ≤ x1*y1+x2*y2 := by linear_combination pA
  have pB' : 0 ≤ (x1*x1+x2*x2) - (x1*y1+x2*y2) := by linear_combination pB
  have pC' : 0 ≤ (y1*y1+y2*y2) - (x1*y1+x2*y2) := by linear_combination pC
  have hD' : 0 < x1*y2-x2*y1 := by
    have e : x1*y2-x2*y1 = (a1+x1-a1)*(a2+y2-a2)-(a2+x2-a2)*(a1+y1-a1) := by ring
    rw [e]; exact hD
  have hx' : x1^2+x2^2 ≤ 4*(n:ℤ)^2 := by linear_combination hxn
  have hy' : y1^2+y2^2 ≤ 4*(n:ℤ)^2 := by linear_combination hyn
  have hNr := key (x1:ℝ) x2 y1 y2 (w1-a1) (w2-a2) n (by exact_mod_cast pA')
    (by exact_mod_cast pB') (by exact_mod_cast pC') (by linear_combination dA)
    (by push_cast at dB; linear_combination dB) (by push_cast at dC; linear_combination dC)
  have hN0 : (y2*(x1^2+x2^2) - x2*(y1^2+y2^2))^2 + (x1*(y1^2+y2^2) - y1*(x1^2+x2^2))^2
      ≤ 4*(x1*y2-x2*y1)^2*(n:ℤ)^2 := by exact_mod_cast hNr
  obtain ⟨D, hDd⟩ : ∃ D, D = x1*y2-x2*y1 := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = y2*(x1^2+x2^2) - x2*(y1^2+y2^2) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = x1*(y1^2+y2^2) - y1*(x1^2+x2^2) := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al, al = ((x1*x1+x2*x2) - (x1*y1+x2*y2) + ((y1*y1+y2*y2) - (x1*y1+x2*y2)))
      * (x1*y1+x2*y2) := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = ((x1*y1+x2*y2) + ((y1*y1+y2*y2) - (x1*y1+x2*y2)))
      * ((x1*x1+x2*x2) - (x1*y1+x2*y2)) := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ ga, ga = ((x1*y1+x2*y2) + ((x1*x1+x2*x2) - (x1*y1+x2*y2)))
      * ((y1*y1+y2*y2) - (x1*y1+x2*y2)) := ⟨_, rfl⟩
  have al0 : 0 ≤ al := by rw [hal]; exact mul_nonneg (add_nonneg pB' pC') pA'
  have be0 : 0 ≤ be := by rw [hbe]; exact mul_nonneg (add_nonneg pA' pC') pB'
  have ga0 : 0 ≤ ga := by rw [hga]; exact mul_nonneg (add_nonneg pA' pB') pC'
  have iW : al+be+ga = 2*D^2 := by subst_vars; ring
  have iS1 : D*(2*D*a1+N1) = al*a1 + be*(a1+x1) + ga*(a1+y1) := by subst_vars; ring
  have iS2 : D*(2*D*a2+N2) = al*a2 + be*(a2+x2) + ga*(a2+y2) := by subst_vars; ring
  have iB : (2*D*x1-N1)^2+(2*D*x2-N2)^2 = N1^2+N2^2 := by subst_vars; ring
  have iC : (2*D*y1-N1)^2+(2*D*y2-N2)^2 = N1^2+N2^2 := by subst_vars; ring
  have iL : D^2 + (x1*y1+x2*y2)^2 = (x1^2+x2^2)*(y1^2+y2^2) := by subst_vars; ring
  have hN : N1^2+N2^2 ≤ 4*D^2*(n:ℤ)^2 := by subst_vars; exact hN0
  have hDpos : 0 < D := by rw [hDd]; exact hD'
  have hn0 : (0:ℤ) ≤ n := by positivity
  have hDle : D ≤ 4*(n:ℤ)^2 := by
    have hsq : D^2 ≤ (4*(n:ℤ)^2)^2 := by
      have hm := mul_le_mul hx' hy' (by positivity) (by positivity)
      have hs := sq_nonneg (x1*y1+x2*y2)
      linear_combination hm + hs + iL
    by_contra hc
    push Not at hc
    have h4 : (0:ℤ) ≤ 4*(n:ℤ)^2 := by positivity
    have hlt := mul_self_lt_mul_self h4 hc
    have hlt' : (4*(n:ℤ)^2)^2 < D^2 := by rw [pow_two (4*(n:ℤ)^2), pow_two D]; exact hlt
    exact absurd hsq (not_le.mpr hlt')
  have bnd : ∀ a b c : ℤ, 0 ≤ a → a ≤ 2*n → 0 ≤ b → b ≤ 2*n → 0 ≤ c → c ≤ 2*n →
      ∀ U : ℤ, D*U = al*a + be*b + ga*c → 0 ≤ U ∧ U ≤ 2*n*(2*D) := by
    intro a b c ha ha' hb hb' hc hc' U hU
    apply div_bound hDpos hU
    · exact add_nonneg (add_nonneg (mul_nonneg al0 ha) (mul_nonneg be0 hb)) (mul_nonneg ga0 hc)
    · have h1 := mul_le_mul_of_nonneg_left ha' al0
      have h2 := mul_le_mul_of_nonneg_left hb' be0
      have h3 := mul_le_mul_of_nonneg_left hc' ga0
      linear_combination h1 + h2 + h3 + 2*(n:ℤ)*iW
  obtain ⟨u0, u1⟩ := bnd _ _ _ hA.1 hA.2.1 hB.1 hB.2.1 hC.1 hC.2.1 _ iS1
  obtain ⟨v0, v1⟩ := bnd _ _ _ hA.2.2.1 hA.2.2.2 hB.2.2.1 hB.2.2.2 hC.2.2.1 hC.2.2.2 _ iS2
  refine ⟨2*D, 2*D*a1+N1, 2*D*a2+N2, by omega, by have := sq_nonneg (n:ℤ); linarith, u0, u1, v0, v1, ?_, ?_, ?_⟩
  · simp only [Good]
    linear_combination hN
  · simp only [Good]
    linear_combination hN + iB
  · simp only [Good]
    linear_combination hN + iC

lemma pair (n : ℕ) (a1 a2 b1 b2 : ℤ) (w1 w2 : ℝ)
    (dA : ((a1:ℝ)-w1)^2+((a2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (dB : ((b1:ℝ)-w1)^2+((b2:ℝ)-w2)^2 ≤ (n:ℝ)^2) :
    (a1-b1)^2+(a2-b2)^2 ≤ 4*(n:ℤ)^2 := by
  have h : ((a1:ℝ)-b1)^2+((a2:ℝ)-b2)^2 ≤ 4*(n:ℝ)^2 := by
    nlinarith [sq_nonneg ((a1:ℝ)+b1-2*w1), sq_nonneg ((a2:ℝ)+b2-2*w2)]
  exact_mod_cast h

lemma three (n : ℕ) (A B C : ℤ × ℤ) (w1 w2 : ℝ)
    (hA : InBox n A) (hB : InBox n B) (hC : InBox n C)
    (dA : ((A.1:ℝ)-w1)^2+((A.2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (dB : ((B.1:ℝ)-w1)^2+((B.2:ℝ)-w2)^2 ≤ (n:ℝ)^2)
    (dC : ((C.1:ℝ)-w1)^2+((C.2:ℝ)-w2)^2 ≤ (n:ℝ)^2) : Concl n A B C := by
  obtain ⟨a1,a2⟩ := A
  obtain ⟨b1,b2⟩ := B
  obtain ⟨c1,c2⟩ := C
  have hAB := pair n a1 a2 b1 b2 w1 w2 dA dB
  have hAC := pair n a1 a2 c1 c2 w1 w2 dA dC
  have hBC := pair n b1 b2 c1 c2 w1 w2 dB dC
  have hCA := pair n c1 c2 a1 a2 w1 w2 dC dA
  by_cases pC : (a1-c1)*(b1-c1)+(a2-c2)*(b2-c2) ≤ 0
  · exact obtuse n _ _ _ hA hB hAB pC
  by_cases pA : (b1-a1)*(c1-a1)+(b2-a2)*(c2-a2) ≤ 0
  · exact concl_rot (obtuse n _ _ _ hB hC hBC pA)
  by_cases pB : (c1-b1)*(a1-b1)+(c2-b2)*(a2-b2) ≤ 0
  · exact concl_rot (concl_rot (obtuse n _ _ _ hC hA hCA pB))
  push Not at pA pB pC
  have iD : ((b1-a1)*(c2-a2)-(b2-a2)*(c1-a1))^2 =
      ((b1-a1)*(c1-a1)+(b2-a2)*(c2-a2))*((c1-b1)*(a1-b1)+(c2-b2)*(a2-b2))
      + ((c1-b1)*(a1-b1)+(c2-b2)*(a2-b2))*((a1-c1)*(b1-c1)+(a2-c2)*(b2-c2))
      + ((a1-c1)*(b1-c1)+(a2-c2)*(b2-c2))*((b1-a1)*(c1-a1)+(b2-a2)*(c2-a2)) := by ring
  have hpos : 0 < ((b1-a1)*(c2-a2)-(b2-a2)*(c1-a1))^2 := by
    rw [iD]; positivity
  rcases lt_trichotomy ((b1-a1)*(c2-a2)-(b2-a2)*(c1-a1)) 0 with hneg | hz | hp
  · apply concl_swap
    refine acute n a1 a2 c1 c2 b1 b2 w1 w2 hA hC hB dA dC dB ?_ ?_ ?_ ?_ hAC hAB
    · linarith
    · exact pC.le
    · nlinarith
    · nlinarith
  · rw [hz] at hpos; norm_num at hpos
  · refine acute n a1 a2 b1 b2 c1 c2 w1 w2 hA hB hC dA dB dC ?_ ?_ ?_ hp hAB hAC
    · linarith
    · nlinarith
    · linarith

end OMA.A295344H1

open OMA.A295344H1 in
theorem OMA.solution : OMA.R_oeis_a295344_R1.H1 := by
  intro n t ht hcard ⟨w, hw⟩
  have inbox : ∀ p ∈ t, InBox n p := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (ht hp)
    rw [Finset.mem_Icc] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have fin : ∀ A B C : ℤ × ℤ, A ∈ t → B ∈ t → C ∈ t → (∀ p ∈ t, p = A ∨ p = B ∨ p = C) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧ ∃ u v : ℕ, u ≤ 2*n*d ∧ v ≤ 2*n*d ∧ ∀ p ∈ t,
        ((d:ℤ)*p.1-u)^2 + ((d:ℤ)*p.2-v)^2 ≤ ((n:ℤ)*d)^2 := by
    intro A B C hA hB hC hsub
    obtain ⟨d,u,v,h1,h2,h3,h4,h5,h6,gA,gB,gC⟩ :=
      three n A B C w.1 w.2 (inbox A hA) (inbox B hB) (inbox C hC) (hw A hA) (hw B hB) (hw C hC)
    have hd : ((d.toNat:ℕ):ℤ) = d := Int.toNat_of_nonneg (by omega)
    have hu : ((u.toNat:ℕ):ℤ) = u := Int.toNat_of_nonneg h3
    have hv : ((v.toNat:ℕ):ℤ) = v := Int.toNat_of_nonneg h5
    refine ⟨d.toNat, by omega, (Nat.cast_le (α := ℤ)).mp (by rw [hd]; push_cast; exact h2),
      u.toNat, v.toNat, (Nat.cast_le (α := ℤ)).mp (by push_cast; rw [hd, hu]; exact h4),
      (Nat.cast_le (α := ℤ)).mp (by push_cast; rw [hd, hv]; exact h6), ?_⟩
    intro p hp
    rw [hd, hu, hv]
    rcases hsub p hp with rfl | rfl | rfl
    · exact gA
    · exact gB
    · exact gC
  obtain h0 | h1 | h2 | h3 : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  · rw [Finset.card_eq_zero] at h0
    subst h0
    exact ⟨1, le_refl 1, by nlinarith [Nat.zero_le (n^2)], 0, 0, Nat.zero_le _, Nat.zero_le _,
      by simp⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact fin a a a (by simp) (by simp) (by simp) (by intro p hp; simp at hp; simp [hp])
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
    exact fin a b b (by simp) (by simp) (by simp) (by intro p hp; simp at hp; tauto)
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp h3
    exact fin a b c (by simp) (by simp) (by simp) (by intro p hp; simp at hp; tauto)

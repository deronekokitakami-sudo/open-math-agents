import OMAReductions.R_oeis_a066868_R2_H1_R1

/-!
Proof of the step H1 of reductions/oeis-a066868.R2.H1.R1: for every n and primes p, q some
prefix of at most 40 safe primes makes n + S_k coprime to 210*p*q.
For each residue a of n mod 210 a table gives at most five prefixes coprime to 210. A Bool
check runs over all ways to split them into a part divisible by p and a part divisible by q,
and finds in each split a part whose differences have a gcd with prime factors only 2, 3, 5, 7.
Such a gcd cannot be divisible by p (or q), since the entries are coprime to 210.
The enumeration of safe primes (safePredicate, enumeratePrefix) and the residue reduction
mod 210 are copied from reductions/oeis-a066868.R2.lean (credit @Deldor14, @antigravity).
-/

namespace OMA.P_oeis_a066868_R2_H1_R1_H1
open OMA.S_oeis_a066868 Finset

theorem safePredicate :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime) := by
  funext q; apply propext
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega, by rwa [show (2*r+1-1)/2=r by omega], hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem enumeratePrefix (P : ℕ → Prop) [DecidablePred P]
    (heq : IsSafePrime = P) (xs : List ℕ) :
    let scan := fun (l : List ℕ) => l.foldr (fun q rest lo =>
      decide (lo ≤ q ∧ P q ∧ Nat.count (fun t => P (lo+t)) (q-lo) = 0) && rest (q+1))
      (fun _ : ℕ => true)
    scan xs 0 = true →
    ∀ k ≤ xs.length, ∑ i ∈ range k, Nat.nth IsSafePrime i = (xs.take k).sum := by
  intro scan verified
  rw [heq]
  have aux (l : List ℕ) (lo j : ℕ) (hc : Nat.count P lo=j) (hv : scan l lo=true) :
      ∀ k ≤ l.length, ∑ i ∈ range k, Nat.nth P (j+i) = (l.take k).sum := by
    induction l generalizing lo j with
    | nil => intro k hk; simp_all
    | cons x l ih =>
      change (_ && scan l (x+1))=true at hv
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hle,hx,hzero⟩,ht⟩ := hv
      have cx : Nat.count P x=j := by
        have hg := Nat.count_add P lo (x-lo)
        rw [show lo+(x-lo)=x by omega,hzero,hc,add_zero] at hg
        exact hg
      have nx : Nat.nth P j=x := cx ▸ Nat.nth_count hx
      have cnext : Nat.count P (x+1)=j+1 := by rw [Nat.count_succ,if_pos hx,cx]
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ']
        simp only [List.take_succ_cons,List.sum_cons,Nat.add_zero,nx]
        rw [add_comm]
        congr 1
        simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (x+1) (j+1) cnext ht k (by simpa using hk)
  simpa only [Nat.zero_add] using aux xs 0 0 (Nat.count_zero P) verified

/-- The first 40 safe primes. -/
def SP : List ℕ := [5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479,
  503, 563, 587, 719, 839, 863, 887, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1439, 1487, 1523,
  1619, 1823, 1907, 2027, 2039, 2063]

/-- Trial division up to the square root, with fuel `f`; kernel friendly. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d*d)
  | f+1, d => decide (n < d*d) || (n % d != 0 && noDiv n f (d+1))

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true → ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n
  | 0, d, h, m, hm, hmm, _ => by
    simp only [noDiv, decide_eq_true_eq] at h
    exact absurd (lt_of_lt_of_le h (Nat.mul_le_mul hm hm)) (not_lt.mpr hmm)
  | f+1, d, h, m, hm, hmm, hdvd => by
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (lt_of_lt_of_le h (Nat.mul_le_mul hm hm)) (not_lt.mpr hmm)
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDiv_sound n f (d+1) h2 m hlt hmm hdvd

theorem noDiv_complete (n : ℕ) (hn : n.Prime) : ∀ f d, 2 ≤ d → n < d + f → noDiv n f d = true
  | 0, d, hd, hf => by
    simp only [noDiv, decide_eq_true_eq]
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_self d)
  | f+1, d, hd, hf => by
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases h : n < d*d
    · exact Or.inl h
    · right
      refine ⟨?_, noDiv_complete n hn f (d+1) (by omega) (by omega)⟩
      intro hmod
      rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · omega
      · rw [h1] at h hd
        exact h (lt_of_lt_of_le (by omega) (Nat.mul_le_mul hd (le_refl n)))

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    exact ⟨h2, fun m hm hms hdv => noDiv_sound n n 2 h m hm (Nat.le_sqrt.mp hms) hdv⟩
  · intro hp
    exact ⟨hp.two_le, noDiv_complete n hp n 2 (le_refl 2) (by omega)⟩

theorem safePredicate' :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ isP ((q-1)/2) = true ∧ isP q = true) := by
  rw [safePredicate]
  funext q
  simp only [isP_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first40 : ∀ k ≤ 40, ∑ i ∈ range k, Nat.nth IsSafePrime i = (SP.take k).sum :=
  enumeratePrefix _ safePredicate' SP (by decide +kernel)

/-- gcd of the differences to the first entry. -/
def gd : List ℕ → ℕ
  | [] => 0
  | a :: t => t.foldr (fun x g => Nat.gcd ((x - a) + (a - x)) g) 0

/-- `g` is nonzero with prime factors among 2, 3, 5, 7. -/
def sm (g : ℕ) : Bool := 210^15 % g == 0

/-- Every split of the third list into the first two has a part with `sm (gd _)`. -/
def chk : List ℕ → List ℕ → List ℕ → Bool
  | A, B, [] => sm (gd A) || sm (gd B)
  | A, B, x :: r => chk (x :: A) B r && chk A (x :: B) r

theorem dvd_fold (n s a : ℕ) (ha : s ∣ n + a) : ∀ t : List ℕ, (∀ y ∈ t, s ∣ n + y) →
    s ∣ t.foldr (fun x g => Nat.gcd ((x - a) + (a - x)) g) 0
  | [], _ => dvd_zero _
  | x :: t, h => by
    rw [List.foldr_cons]
    refine Nat.dvd_gcd ?_ (dvd_fold n s a ha t (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    have hd := Nat.dvd_sub (h x (by simp)) ha
    have hd2 := Nat.dvd_sub ha (h x (by simp))
    rw [Nat.add_sub_add_left] at hd hd2
    exact Nat.dvd_add hd hd2

theorem bad (n s : ℕ) (hs : s.Prime) (l : List ℕ)
    (h : ∀ y ∈ l, s ∣ n + y ∧ (n + y).Coprime 210) (hsm : sm (gd l) = true) : False := by
  cases l with
  | nil => exact absurd hsm (by decide)
  | cons a t =>
    have hd : s ∣ gd (a :: t) := dvd_fold n s a (h a (by simp)).1 t (fun y hy => (h y (by simp [hy])).1)
    have hg : gd (a :: t) ∣ 210^15 := Nat.dvd_of_mod_eq_zero (by simpa [sm] using hsm)
    have h210 : s ∣ 210 := hs.dvd_of_dvd_pow (hd.trans hg)
    have one := Nat.dvd_gcd (h a (by simp)).1 h210
    rw [(h a (by simp)).2] at one
    exact hs.one_lt.ne' (Nat.dvd_one.mp one)

theorem chk_sound (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) : ∀ (r A B : List ℕ),
    chk A B r = true → (∀ y ∈ A, p ∣ n + y ∧ (n + y).Coprime 210) →
    (∀ y ∈ B, q ∣ n + y ∧ (n + y).Coprime 210) →
    (∀ y ∈ r, (p ∣ n + y ∨ q ∣ n + y) ∧ (n + y).Coprime 210) → False
  | [], A, B, hc, hA, hB, _ => by
    simp only [chk, Bool.or_eq_true] at hc
    rcases hc with h | h
    · exact bad n p hp A hA h
    · exact bad n q hq B hB h
  | x :: r, A, B, hc, hA, hB, hr => by
    simp only [chk, Bool.and_eq_true] at hc
    have hx := hr x (by simp)
    have hr' : ∀ y ∈ r, (p ∣ n + y ∨ q ∣ n + y) ∧ (n + y).Coprime 210 :=
      fun y hy => hr y (List.mem_cons_of_mem _ hy)
    rcases hx.1 with h | h
    · refine chk_sound n p q hp hq r (x :: A) B hc.1 ?_ hB hr'
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨h, hx.2⟩
      · exact hA y hy
    · refine chk_sound n p q hp hq r A (x :: B) hc.2 hA ?_ hr'
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨h, hx.2⟩
      · exact hB y hy

/-- For each residue mod 210, prefix lengths used in the certificate. -/
def rows : List (List ℕ) := [
  [3,9,15,19,25],
  [2,4,10,20,26],
  [15,21,23,33,35],
  [10,12,18,22,24],
  [5,7,11,13,17],
  [2,6,8,14,18],
  [1,3,7,13,15],
  [2,4,8,14,16],
  [1,3,9],
  [10,12,16,34,36],
  [5,17,19,25,37],
  [2,6,8,18,20],
  [1,7,9,13,15],
  [4,10,16,22,26],
  [1,3,9],
  [4,6,10,12,16],
  [5,7,13,17,25],
  [2,6,8,14,18],
  [1,3,9],
  [2,8,14,16,22],
  [3,5,9,27],
  [4,6,10,12,18],
  [7,11,19,23,25],
  [12,14,18,20,32],
  [1,3,9],
  [2,4,8,10,16],
  [1,11,17,21,23],
  [4,6,16,18,22],
  [5,7,11,13,19],
  [2,6,12,14,30],
  [3,15,19,25,27],
  [2,8,10,20,40],
  [1,9,11,21,23],
  [4,16,18,22,24],
  [5,7,11,13,17],
  [2,6,8,14,18],
  [1,3,7,25,27],
  [4,8,14,16,28],
  [1,3,9],
  [6,10,12,16,22],
  [17,23,25,31,35],
  [2,6,8,18,30],
  [1,7,9,13,15],
  [4,10,14,16,20],
  [3,5,15,21,23],
  [6,10,12,18,22],
  [5,7,11,13,17],
  [2,6,8,14,18],
  [1,3,9],
  [2,8,10,16,22],
  [3,5,9,27],
  [4,10,12,18,34],
  [11,13,19,23,25],
  [12,14,18,20,24],
  [1,7,9,13,15],
  [2,4,8,10,16],
  [1,3,5,27],
  [4,6,16,22,24],
  [5,7,13,17,29],
  [2,6,8,14,30],
  [3,9,15,19,25],
  [2,4,8,20,28],
  [1,9,11,21,23],
  [4,10,12,16,18],
  [5,7,11,17,23],
  [8,12,14,18,20],
  [1,3,13,15,21],
  [2,4,8,14,16],
  [1,9,11,17,21],
  [6,10,12,16,22],
  [5,19,29,35,37],
  [2,6,12,20,30],
  [7,13,15,19,21],
  [10,14,20,22,26],
  [1,3,9],
  [4,6,16,18,22],
  [5,7,11,13,17],
  [2,6,8,14,18],
  [1,3,9],
  [8,10,14,16,32],
  [3,5,9,27],
  [4,6,10,12,18],
  [7,11,13,25,31],
  [12,18,24,32,36],
  [1,3,9],
  [2,4,10,14,16],
  [3,5,15,21,23],
  [6,18,22,24,30],
  [5,7,11,13,17],
  [2,6,8,14,30],
  [3,9,15,19,27],
  [2,4,8,10,20],
  [1,9,11,23,33],
  [4,10,12,16,18],
  [5,11,13,17,23],
  [2,6,8,14,18],
  [1,7,13,15,21],
  [2,4,8,16,22],
  [1,3,9],
  [6,10,12,16,22],
  [5,17,23,31,35],
  [2,6,8,18,20],
  [1,7,9,13,15],
  [4,14,16,20,26],
  [1,3,9],
  [4,6,10,12,16],
  [5,7,11,17,23],
  [8,14,18,20,36],
  [1,3,9],
  [2,8,10,16,22],
  [9,15,17,23,35],
  [4,6,10,12,18],
  [7,11,13,19,25],
  [12,14,20,24,32],
  [3,7,13,15,19],
  [2,8,10,20,22],
  [1,3,5,27],
  [4,6,16,18,22],
  [5,7,11,13,17],
  [2,6,8,14,30],
  [3,9,19,25,27],
  [4,8,10,20,28],
  [1,9,11,21,23],
  [4,10,12,16,18],
  [7,11,13,17,25],
  [2,6,8,18,30],
  [1,3,7,13,15],
  [2,4,14,16,20],
  [3,5,17,21,27],
  [6,10,12,22,24],
  [5,17,19,25,37],
  [2,6,8,18,20],
  [1,7,9,13,15],
  [4,10,14,16,20],
  [1,3,9],
  [4,10,12,16,18],
  [5,11,13,17,23],
  [2,6,8,14,18],
  [1,7,9,13,21],
  [2,8,10,16,22],
  [3,5,9,27],
  [4,6,10,12,28],
  [7,13,19,25,31],
  [12,14,18,20,24],
  [1,3,9],
  [2,4,8,14,16],
  [1,3,5,27],
  [4,6,16,18,22],
  [5,7,11,17,29],
  [8,12,14,32,36],
  [3,9,15,19,25],
  [2,4,8,10,20],
  [1,9,11,21,23],
  [4,10,12,16,18],
  [5,7,11,13,19],
  [2,6,12,14,20],
  [3,7,13,15,21],
  [2,8,14,20,22],
  [1,3,9],
  [6,16,22,24,30],
  [5,17,23,31,35],
  [2,6,8,18,20],
  [1,7,9,19,25],
  [4,10,14,16,20],
  [1,3,9],
  [4,6,10,12,16],
  [7,11,13,17,25],
  [2,6,8,18,30],
  [1,3,9],
  [2,10,16,22,32],
  [3,5,15,23,27],
  [6,10,12,18,30],
  [7,11,13,19,25],
  [14,18,20,24,26],
  [1,3,9],
  [2,4,8,10,16],
  [1,3,5,27],
  [4,16,18,28,36],
  [5,11,13,17,29],
  [2,6,8,14,30],
  [9,15,25,31,37],
  [2,4,8,10,28],
  [1,9,11,21,35],
  [4,10,12,16,22],
  [5,7,13,17,25],
  [2,6,8,14,18],
  [1,3,7,13,15],
  [2,4,8,14,16],
  [1,3,9],
  [6,10,12,16,22],
  [5,17,19,25,37],
  [8,12,18,20,32],
  [1,9,13,15,19],
  [4,10,14,16,20],
  [1,9,11,17,21],
  [4,6,10,12,16],
  [5,7,11,13,25],
  [2,6,14,20,24],
  [3,7,13,19,21],
  [2,8,10,22,38],
  [3,5,9,27],
  [4,6,18,28,30],
  [7,11,13,19,31],
  [12,14,18,20,24],
  [1,3,9],
  [4,8,10,14,16],
  [1,3,5,27],
  [4,6,16,18,22],
  [7,11,13,17,31],
  [2,6,8,24,30]
]

def xs (k : ℕ) : ℕ := (SP.take k).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : ((List.range 210).all fun a => ((rows.getD a []).all fun k =>
    decide (1 ≤ k ∧ k ≤ 40 ∧ (a + xs k).Coprime 210)) &&
    chk [] [] ((rows.getD a []).map xs)) = true := by
  decide +kernel

theorem H1_holds : OMA.R_oeis_a066868_R2_H1_R1.H1 := by
  intro n p q hp hq
  by_contra! hno
  let a := n % 210
  have ha : a < 210 := Nat.mod_lt _ (by decide)
  have row := List.all_eq_true.mp table a (List.mem_range.mpr ha)
  rw [Bool.and_eq_true] at row
  apply chk_sound n p q hp hq _ [] [] row.2 (by simp) (by simp)
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hk' := List.all_eq_true.mp row.1 k hk
  rw [decide_eq_true_eq] at hk'
  obtain ⟨k1, k40, cop⟩ := hk'
  have copn : (n + xs k).Coprime 210 := by
    change Nat.gcd _ 210 = 1 at cop ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (n + xs k)]
    rw [Nat.gcd_comm, Nat.gcd_rec 210 (a + xs k)] at cop
    simpa only [a, Nat.add_mod, Nat.mod_mod] using cop
  refine ⟨?_, copn⟩
  have hnc := hno k k1 k40
  rw [first40 k k40] at hnc
  by_contra hh
  rw [not_or] at hh
  apply hnc
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨copn, ((hp.coprime_iff_not_dvd).mpr hh.1).symm⟩, ((hq.coprime_iff_not_dvd).mpr hh.2).symm⟩

end OMA.P_oeis_a066868_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a066868_R2_H1_R1.H1 := OMA.P_oeis_a066868_R2_H1_R1_H1.H1_holds

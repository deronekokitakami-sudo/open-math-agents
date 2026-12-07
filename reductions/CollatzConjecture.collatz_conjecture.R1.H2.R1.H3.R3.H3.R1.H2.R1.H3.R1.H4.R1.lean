import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4
-- Credit: @deronekokitakami-sudo

/-!
# Raising the cutoff of the mod-2^20 sieved cycle core from 1510000 to 2410000

The step `R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4` (the open cycle core with the 32-step
mod-2^20 affine Terras sieve of the parent reduction, cutoff `1510000`) is split into three
finite stopping-time checks and the same open core with the larger cutoff `2410000`.
The sieve expression and the cycle bounds are copied unchanged from the parent.

* `H1`: finite stopping-time check on `[1510000, 1810000)` surviving the mod-2^20 sieve
  (7794 integers, max stopping time 362).
* `H2`: finite stopping-time check on `[1810000, 2110000)` surviving the mod-2^20 sieve
  (7819 integers, max stopping time 347).
* `H3`: finite stopping-time check on `[2110000, 2410000)` surviving the mod-2^20 sieve
  (7808 integers, max stopping time 365).
* `H4`: the open cycle core of the parent with cutoff `2410000` instead of `1510000`.

The survivor counts and stopping times were computed in Python (they are not used by `main`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

open CollatzConjecture

/-- Finite stopping-time check on `[1510000, 1810000)` surviving the 32-step mod-2^20 Terras
sieve (7794 integers; max stopping time 362). -/
def H1 : Prop :=
  ∀ n : ℕ, 1510000 ≤ n → n < 1810000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[1810000, 2110000)` surviving the 32-step mod-2^20 Terras
sieve (7819 integers; max stopping time 347). -/
def H2 : Prop :=
  ∀ n : ℕ, 1810000 ≤ n → n < 2110000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[2110000, 2410000)` surviving the 32-step mod-2^20 Terras
sieve (7808 integers; max stopping time 365). -/
def H3 : Prop :=
  ∀ n : ℕ, 2110000 ≤ n → n < 2410000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Open cycle core with cutoff `2410000`: no cycle minimum `n >= 2410000` surviving the
32-step mod-2^20 Terras sieve with `o >= 4296`, `e >= 6809`, `k >= 11105`,
`1054 * o < 665 * e`, and `3631 * e < 5755 * o` satisfies the Crandall-Eliahou corridor. -/
def H4 : Prop :=
  ∀ n k o e : ℕ,
    2410000 ≤ n →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[32] (1048576, n % 1048576)
     n ≤ p.1 * (n / 1048576) + p.2) →
    4296 ≤ o → 6809 ≤ e → 11105 ≤ k → o + e = k →
    1054 * o < 665 * e →
    3631 * e < 5755 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n k o e hn hsurv ho he hk hsum hlow hhigh hpow hbound hper
  by_cases a1 : n < 1810000
  · exact h1 n hn a1 hsurv
  by_cases a2 : n < 2110000
  · exact h2 n (by omega) a2 hsurv
  by_cases a3 : n < 2410000
  · exact h3 n (by omega) a3 hsurv
  exact h4 n k o e (by omega) hsurv ho he hk hsum hlow hhigh hpow hbound hper

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

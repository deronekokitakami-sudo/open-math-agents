import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1

/-
The Kummer bound: finite-level Selmer classes are at most |E(Q)| * |Sha(E)|.

The registered Tate-Shafarevich group takes coefficients in E(Kbar) also at the places, while the
local condition of this step takes coefficients in E(Kv bar). The comparison (a case of Greenberg
approximation, for cocycles killed by a power of two) is proved here for every number field:

1. A local witness P of c satisfies 2^n P = Q in E(Kv) (`local_kummer_point`, merged).
2. `weak_two`: every point of E(Kv) is an algebraic point plus the double of a point of E(Kv).
   Choose Q' algebraic near Q (density of K, squares near a nonzero square). The inverse of the
   x-coordinate of Q - Q' is small, so the duplication equation has a root u in Kv (inverse
   function theorem in one variable), and a half with x-coordinate u descends by Galois theory.
3. Hence P can be moved, without changing its coboundary, to a point whose multiple by 2^n is
   algebraic, and such a point is algebraic (`alg_of_two_pow`).
4. A continuous crossed homomorphism is the inhomogeneous form of a cycle (`exists_cycle`), so c
   defines a class of the registered group (`exists_class`).
5. `kummer_card`: if c, c0 have the same class, c - c0 = dP and 2^n P is in E(Q). The map from c to
   (2^n P, class of c) is injective. (The published Kummer sequence; no quotient by 2^n is needed.)

Credit and provenance. Everything before the marker BEGIN NEW is taken from the merged proof
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H2.R1.H1 (PR #153193), where it comes from the
merged proof WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1 by @carterleffen: a local library on
the Birch and Swinnerton-Dyer conjecture (namespace `BSDResearch`; blocks `statements`,
LocalKummerRestriction, TwoDescentLocal, ShaTwoDescentFinite, DegreeOne, ShaBridge). The blocks of
that proof taken from Michael Stoll's EllipticCurves (Apache-2.0) are not used and are left out.
Some blocks are cut at their end; no kept declaration is changed. The body of `exists_half_all` is
`exists_two_nsmul_eq` of the same author. Head comments of the blocks are kept as they stand and
may mention declarations that were cut. The part after BEGIN NEW was written for this file.
Curve definitions are those of Mathlib and formal-conjectures (Apache-2.0).
-/

/- ===== glue (written for this file) ===== -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

/- ===== begin statements/wp-birch-and-swinnerton-dyer-conjecture.lean (local BSD library) ===== -/
section

/-
# Birch and Swinnerton-Dyer conjecture

Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture
Credit: @carterleffen

We use the strong form for elliptic curves over number fields from the introduction.
The displayed formula in the article is its specialization to the rationals.
For a general number field we use the relative height and discriminant conventions of
Dokchitser and Dokchitser, Ann. of Math. 172 (2010), Conjecture 2.1.

The period, Tamagawa factors and height pairing are adapted from google-deepmind/formal-conjectures
at 9097e2f90e66, copyright 2026 The Formal Conjectures Authors and The Tau Ceti contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A global 1-cocycle becomes a coboundary with coefficients in the geometric points
over the completion V. The compatibility equation expresses restriction of a local
Galois automorphism along the chosen embedding of algebraic closures. -/
def locallyTrivial (E : Affine K)
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P

/-- Continuous cocycles that split at every place. Continuity into the discrete
group of geometric points means that each fibre is open. -/
def locallyTrivialCocycles [NumberField K] (E : Affine K) :=
  {c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) //
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}

/-- The underlying set of the Tate–Shafarevich group. Two locally trivial cocycles
represent the same class precisely when their difference is a global coboundary. -/
def sha [NumberField K] (E : Affine K) :=
  Quot fun c d : locallyTrivialCocycles E ↦ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
    ∀ σ, c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P

end

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture

end
/- ===== end statements/wp-birch-and-swinnerton-dyer-conjecture.lean ===== -/
/- ===== begin BSD/LocalKummerRestriction.lean (local BSD library) ===== -/
section

/- # A vanishing local Kummer condition at divisible places -/
namespace BSDResearch
open WeierstrassCurve OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {E : Affine K} [E.IsElliptic] {V : Type*} [Field V] [Algebra K V]
private abbrev C (K : Type*) [Field K] := AlgebraicClosure K
private abbrev pts (E : Affine K) (F : Type*) [Field F] [Algebra K F] := Affine.Point (E⁄F)
private abbrev gmap {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (j : A →ₐ[K] B) :=
  Affine.Point.map (W' := E) j

omit [E.IsElliptic] in
private theorem local_fixed_descends (P : pts E (C V))
    (hf : ∀ τ : Gal(C V/V), gmap (τ.restrictScalars K).toAlgHom P=P) :
    ∃ Q : pts E V, gmap (IsScalarTower.toAlgHom K V (C V)) Q=P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  have : IsGalois V (C V) := IsGalois.mk
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y H =>
    have h (τ : Gal(C V/V)) : τ x=x ∧ τ y=y := Affine.Point.some.inj (hf τ)
    obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ (h τ).1
    obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ (h τ).2
    let j := IsScalarTower.toAlgHom K V (C V)
    exact ⟨.some u v ((E.baseChange_nonsingular j.injective u v).mp H),rfl⟩

omit [E.IsElliptic] in
/-- A local coboundary witness for a torsion-valued representative is a division
point of a rational point over the completion. -/
theorem local_kummer_point {n : ℕ} (d : locallyTrivialCocycles E)
    (hd : ∀ σ, n • d.val σ=0) (hl : locallyTrivial E d.val V) (j : C K →ₐ[K] C V) :
    ∃ (P : pts E (C V)) (R : pts E V), gmap (IsScalarTower.toAlgHom K V (C V)) R=n • P ∧
      ∀ (τ : Gal(C V/V)) (σ : Gal(C K/K)), (∀ x, τ (j x)=j (σ x)) →
        gmap j (d.val σ)=gmap (τ.restrictScalars K).toAlgHom P-P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  obtain ⟨P,hP⟩ := hl j
  have compat (τ : Gal(C V/V)) : ∃ σ : Gal(C K/K), ∀ x, τ (j x)=j (σ x) := by
    let : Algebra (C K) (C V) := j.toRingHom.toAlgebra
    let : IsScalarTower K (C K) (C V) := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (C K),fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (C K) x).symm⟩
  have hf (τ : Gal(C V/V)) : gmap (τ.restrictScalars K).toAlgHom (n • P)=n • P := by
    obtain ⟨σ,hσ⟩ := compat τ
    have hz : n • gmap j (d.val σ) = 0 :=
      (map_nsmul (gmap j) n (d.val σ)).symm.trans
        ((congrArg (gmap j) (hd σ)).trans (map_zero (gmap j)))
    have hh : n • gmap j (d.val σ) = n • (gmap (τ.restrictScalars K).toAlgHom P - P) :=
      congrArg (n • ·) (hP τ σ hσ)
    rw [hz, nsmul_sub, ← map_nsmul] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨R,hR⟩ := local_fixed_descends (n • P) hf
  exact ⟨P,R,hR,hP⟩

end
end BSDResearch

end
/- ===== end BSD/LocalKummerRestriction.lean ===== -/
/- ===== begin BSD/TwoDescentLocal.lean (local BSD library) ===== -/
section

/-
# Algebraic input for the finiteness of `Sha[2]`

Curve-level, field-level and valuation-level statements used by `BSD.ShaTwoDescentFinite`.
Nothing here mentions cocycles.

* `exists_half`: the explicit halving formula on a Weierstrass curve whose two-division
  polynomial splits, valid in every characteristic different from two and for arbitrary
  `a₁`, `a₃`.
* `two_torsion_cases`: the points killed by two.
* `sq_mem_triple`: an element of a triquadratic extension with square in the base is a base
  multiple of a product of the adjoined square roots.
* `val_radicand`: the valuations of `x - eᵢ` at a point are squares of valuations of elements
  of the field of definition, when the `eᵢ` are integral with unit differences.
* `two_dvd_valuation_of_sq`: comparison of an arbitrary valuation centred at a height one
  prime of a Dedekind domain with the normalized valuation of that prime.
-/

namespace BSDResearch.TwoDescent

open WeierstrassCurve IsDedekindDomain
open scoped Classical WithZero

noncomputable section

/- ### Halving -/

section Halving

variable {Ω : Type*} [Field Ω]

/-- The two-division polynomial `4X³ + b₂X² + 2b₄X + b₆` equals `4(X-e₁)(X-e₂)(X-e₃)`. -/
structure TwoDivRoots (W : Affine Ω) (e₁ e₂ e₃ : Ω) : Prop where
  b₂ : W.b₂ = -4 * (e₁ + e₂ + e₃)
  b₄ : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
  b₆ : W.b₆ = -4 * (e₁ * e₂ * e₃)

variable {W : Affine Ω} {e₁ e₂ e₃ : Ω}

theorem four_ne_zero_of_two (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem TwoDivRoots.equation_iff (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  have hb2 := he.b₂
  have hb4 := he.b₄
  have hb6 := he.b₆
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem TwoDivRoots.Δ_eq (he : TwoDivRoots W e₁ e₂ e₃) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, he.b₂, he.b₄, he.b₆] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

/-- The `x`-coordinate of the half determined by the three square roots. -/
def halfX (x s₁ s₂ s₃ : Ω) : Ω := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃

/-- The `y`-coordinate of the half determined by the three square roots. -/
def halfY (W : Affine Ω) (x s₁ s₂ s₃ : Ω) : Ω :=
  (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * halfX x s₁ s₂ s₃ + W.a₃) / 2

/-- **Explicit halving.** If `x - eᵢ = sᵢ²` and the signs are normalized by
`2y + a₁x + a₃ = 2s₁s₂s₃`, then `(halfX, halfY)` is a point whose double is `(x, y)`. -/
theorem exists_half [W.IsElliptic] (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (halfX x s₁ s₂ s₃) (halfY W x s₁ s₂ s₃),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := four_ne_zero_of_two h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  have hb2 := he.b₂
  have hb4 := he.b₄
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := halfX x s₁ s₂ s₃ with hxQ
  have hYQ : halfY W x s₁ s₂ s₃ = (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [halfY, hα, hβ, ← hxQ]
    field_simp
    ring
  set yQ := halfY W x s₁ s₂ s₃ with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [he.equation_iff h2, hYQ, hα, hβ, hxQ, halfX]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ, halfX]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ, halfX]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ, halfX]
    ring

/-- The points killed by two are the origin and the three points over the `eᵢ`. -/
theorem two_torsion_cases (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (P : W.Point)
    (hP : 2 • P = 0) :
    P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have hneg : Affine.Point.some x y h = -Affine.Point.some x y h := by
      rw [two_nsmul] at hP
      exact eq_neg_of_add_eq_zero_left hP
    rw [Affine.Point.neg_some] at hneg
    have hy : y = W.negY x y := (Affine.Point.some.inj hneg).2
    have hz : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      rw [Affine.negY] at hy
      linear_combination hy
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    rw [hz] at heq
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
      have heq' : 4 * ((x - e₁) * (x - e₂) * (x - e₃)) = 0 := by
        rw [← heq]
        ring
      exact (mul_eq_zero.mp heq').resolve_left (four_ne_zero_of_two h2)
    refine ⟨x, y, h, rfl, ?_, hz⟩
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h0))
end Halving
end
end BSDResearch.TwoDescent
end

/- ===== begin BSD/ShaTwoDescentFinite.lean (local BSD library) ===== -/
section

/-
# Unconditional finiteness of `Sha(E)[2]` over a number field

The classes of the public quotient `sha E` killed by two form a finite set, for every
elliptic curve over every number field and with no hypothesis on the Weierstrass equation.

Let `F = K(E[2])`. A two-torsion valued locally trivial cocycle restricts to a homomorphism
on `Gal(K̄/F)`. Whenever it is nonzero at `σ`, there is `s` with `s² ∈ F`, `σ s = -s`, fixed by
the kernel of the restricted homomorphism (`exists_descent_radical`). Local triviality and
explicit halving on the curve show that `s²` has even valuation at every prime of `F` outside
an explicit finite set (`radical_even`). The squareclasses with that property form the finite
Selmer group `F(S, 2)`, so all these cocycles vanish on the absolute Galois group of one
finite extension `N`, and `finite_shaSplitBy` concludes.
-/

namespace BSDResearch

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical Pointwise

noncomputable section

theorem exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem two_torsion_eq_of_x {A : Type*} [Field A] {W : Affine A} {x y y' : A} (h2 : (2 : A) ≠ 0)
    {h : W.Nonsingular x y} {h' : W.Nonsingular x y'} (hy : 2 * y + W.a₁ * x + W.a₃ = 0)
    (hy' : 2 * y' + W.a₁ * x + W.a₃ = 0) :
    Affine.Point.some x y h = Affine.Point.some x y' h' := by
  have hyy : y = y' := mul_left_cancel₀ h2 (by linear_combination hy - hy')
  subst hyy
  rfl

private theorem pigeon {α : Type*} {e₁ e₂ e₃ a b c d : α} (ha : a = e₁ ∨ a = e₂ ∨ a = e₃)
    (hb : b = e₁ ∨ b = e₂ ∨ b = e₃) (hc : c = e₁ ∨ c = e₂ ∨ c = e₃)
    (hd : d = e₁ ∨ d = e₂ ∨ d = e₃) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) : c = d := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

variable {K : Type*} [Field K] [NumberField K]

private abbrev G (K : Type*) [Field K] := Gal(C K/K)

local instance : IsGalois K (C K) := IsGalois.mk

variable (E : Affine K)

/- ### Roots of the two-division polynomial -/

section Roots

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]

omit [NumberField K] in
theorem bc_b₂ : (E⁄A).b₂ = algebraMap K A E.b₂ := E.map_b₂ _

omit [NumberField K] in
theorem bc_b₄ : (E⁄A).b₄ = algebraMap K A E.b₄ := E.map_b₄ _

omit [NumberField K] in
theorem bc_b₆ : (E⁄A).b₆ = algebraMap K A E.b₆ := E.map_b₆ _

omit [NumberField K] in
theorem bc_Δ : (E⁄A).Δ = algebraMap K A E.Δ := E.map_Δ _

theorem two_ne_zero_of_algebra (K : Type*) [Field K] [NumberField K] {A : Type*} [Field A]
    [Algebra K A] : (2 : A) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  exact two_ne_zero

omit [NumberField K] in
theorem twoDivRoots_map (j : A →ₐ[K] B) {e₁ e₂ e₃ : A} (h : TwoDivRoots (E⁄A) e₁ e₂ e₃) :
    TwoDivRoots (E⁄B) (j e₁) (j e₂) (j e₃) := by
  have hb2 := congrArg j h.b₂
  have hb4 := congrArg j h.b₄
  have hb6 := congrArg j h.b₆
  rw [bc_b₂] at hb2
  rw [bc_b₄] at hb4
  rw [bc_b₆] at hb6
  simp only [AlgHom.commutes, map_mul, map_add, map_neg, map_ofNat] at hb2 hb4 hb6
  exact ⟨(bc_b₂ E).trans hb2, (bc_b₄ E).trans hb4, (bc_b₆ E).trans hb6⟩

omit [NumberField K] in
theorem exists_twoDivRoots [IsAlgClosed A] (h2 : (2 : A) ≠ 0) :
    ∃ e₁ e₂ e₃ : A, TwoDivRoots (E⁄A) e₁ e₂ e₃ := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := exists_vieta ((E⁄A).b₂ / 4) ((E⁄A).b₄ / 2) ((E⁄A).b₆ / 4)
  have h4 := four_ne_zero_of_two h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  exact ⟨e₁, e₂, e₃, by linear_combination h₂, by linear_combination h₁, by linear_combination h₀⟩

end Roots
end
end BSDResearch
end

/- ===== begin DegreeOne.lean (local BSD library) ===== -/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
/- ===== end DegreeOne.lean ===== -/

/- ===== begin ShaBridge.lean (local BSD library) ===== -/
section

/-
# Injection of the registry Tate–Shafarevich group into the explicit cocycle quotient

`WeierstrassCurve.Affine.tateShafarevich` (registry, continuous cohomology) is mapped
injectively into `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha` (explicit cocycles modulo
global coboundaries), compatibly with multiplication by natural numbers.
-/

open CategoryTheory WeierstrassCurve NumberField IsDedekindDomain ContinuousCohomology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

/-- **Easy direction of the local condition.** If the class of `z` restricts to zero in
`H¹(G_V, E(K̄))`, then `inhom z` is locally trivial at `V` in the sense of the explicit
statement: a witness among global algebraic points is pushed into the local geometric points,
for *every* embedding `j` of algebraic closures. -/
theorem locallyTrivial_of_restriction (z : Z1 E) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0) :
    locallyTrivial E (coc E z) V := by
  intro j
  obtain ⟨(Q : Affine.Point (E⁄(AlgebraicClosure K))), hQ⟩ := inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map (algebraMap K V)) z h
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) g₀ j.toRingHom (fun r ↦ by
    rw [hg₀K]
    exact (j.commutes r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  refine ⟨Affine.Point.map (W' := E) j
    (Affine.Point.map (W' := E) (ρ'⁻¹).toAlgHom (Q + coc E z ρ')), fun τ σ hτσ ↦ ?_⟩
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) τ * ρ' = ρ' * σ := by
    apply AlgEquiv.ext
    intro x
    apply g₀.injective
    show g₀ ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x))
    rw [hg₀, ← hρ, ← hρ]
    exact hτσ x
  have key := crossed_conj (fun a : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Affine.Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Affine.Point.map_id' m)
    (coc E z) (fun a b ↦ inhom_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K V) τ) ρ' σ hrs Q (hQ τ)
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hτσ x).symm
  have e1 (R : Affine.Point (E⁄(AlgebraicClosure K))) :
      Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom R) =
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom
          (Affine.Point.map (W' := E) j R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  rw [key, map_sub, e1]

theorem sub_coboundary (z z' : Z1 E) (h : cls E z = cls E z') :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      coc E z σ - coc E z' σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  have h0 : cls E (z - z') = 0 := by rw [cls_sub, h, sub_self]
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h0
  exact ⟨a, fun σ ↦ (inhom_sub z z' σ).symm.trans (ha σ)⟩

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

variable [NumberField K]

/-- The explicit locally trivial cocycle of a cycle whose class is in the registry group. -/
def toCocycle (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    locallyTrivialCocycles E := by
  refine ⟨coc E z, fun P ↦ ?_, fun σ τ ↦ inhom_mul z σ τ, fun v ↦ ?_, fun v ↦ ?_⟩
  · have : DiscreteTopology (Affine.galoisRepresentation E).V :=
      ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
    exact (continuous_inhom z).isOpen_preimage {P} (isOpen_discrete _)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.1 v)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.2 v)

end

end BSDResearch.ShaBridge

end
/- ===== end ShaBridge.lean ===== -/

/- ===== BEGIN NEW: Greenberg approximation for torsion classes (written for this file) ===== -/
section
namespace BSDResearch.Greenberg
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical Topology
noncomputable section

/- ### Curve algebra -/

section Alg
variable {Ω : Type*} [Field Ω] [CharZero Ω] (W : Affine Ω)

omit [CharZero Ω] in
theorem psi_eq {x y : Ω} (h : W.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  have h := (W.equation_iff x y).mp h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination 4 * h

theorem nonsing_of_sq [W.IsElliptic] {x s : Ω}
    (h : s ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) :
    W.Nonsingular x ((s - W.a₁ * x - W.a₃) / 2) := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp
  rw [W.equation_iff]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
  linear_combination h / 4

theorem exists_y [IsAlgClosed Ω] [W.IsElliptic] (x : Ω) : ∃ y, W.Nonsingular x y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) two_pos
  exact ⟨_, nonsing_of_sq W hs⟩

omit [CharZero Ω] in
theorem same_x {x y x' y' : Ω} (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (hx : x = x') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' ∨
      Affine.Point.some x y h = -Affine.Point.some x' y' h' := by
  subst hx
  rcases Affine.Y_eq_of_X_eq h.1 h'.1 rfl with hy | hy
  · subst hy; exact Or.inl rfl
  · right
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hy⟩

omit [CharZero Ω] in
theorem two_smul_iff {x y : Ω} (h : W.Nonsingular x y) (h0 : 2 * y + W.a₁ * x + W.a₃ = 0) :
    2 • Affine.Point.some x y h = 0 := by
  rw [two_nsmul]
  apply Affine.Point.add_of_Y_eq rfl
  rw [Affine.negY]
  linear_combination h0

theorem half_pt [IsAlgClosed Ω] [W.IsElliptic] {X Y u : Ω} (hP : W.Nonsingular X Y)
    (hu : 4 * u ^ 3 + W.b₂ * u ^ 2 + 2 * W.b₄ * u + W.b₆ ≠ 0)
    (hX : X * (4 * u ^ 3 + W.b₂ * u ^ 2 + 2 * W.b₄ * u + W.b₆) =
      u ^ 4 - W.b₄ * u ^ 2 - 2 * W.b₆ * u - W.b₈) :
    ∃ v, ∃ h : W.Nonsingular u v, 2 • Affine.Point.some u v h = Affine.Point.some X Y hP := by
  obtain ⟨v, h⟩ := exists_y W u
  have hpsi := psi_eq W h.1
  have hη : 2 * v + W.a₁ * u + W.a₃ ≠ 0 := fun h0 ↦ hu (by rw [← hpsi, h0]; ring)
  have hd : v - W.negY u v = 2 * v + W.a₁ * u + W.a₃ := by rw [Affine.negY]; ring
  have hne : v ≠ W.negY u v := fun hh ↦ hη (by rw [← hd, sub_eq_zero]; exact hh)
  have heq := (W.equation_iff u v).mp h.1
  have hx : W.addX u u (W.slope u u v v) = X := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hη)
    have hX' := hX
    rw [← hpsi] at hX'
    have hL : W.slope u u v v * (2 * v + W.a₁ * u + W.a₃) =
        3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ - W.a₁ * v := by
      rw [Affine.slope_of_Y_ne rfl hne, hd, div_mul_cancel₀ _ hη]
    rw [hX', Affine.addX]
    generalize W.slope u u v v = L at hL
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (L * (2 * v + W.a₁ * u + W.a₃) + (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ -
      W.a₁ * v) + W.a₁ * (2 * v + W.a₁ * u + W.a₃)) * hL +
      (-(W.a₁ ^ 2 + 4 * W.a₂ + 8 * u)) * heq
  have h2 : ∃ x' y' h', x' = X ∧
      2 • Affine.Point.some u v h = Affine.Point.some (W' := W) x' y' h' := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
    exact ⟨_, _, _, hx, rfl⟩
  obtain ⟨x', y', h', hx', h2⟩ := h2
  rcases same_x W h' hP hx' with hs | hs
  · exact ⟨v, h, h2.trans hs⟩
  · refine ⟨W.negY u v, (Affine.nonsingular_neg u v).mpr h, ?_⟩
    have h3 : Affine.Point.some u (W.negY u v) ((Affine.nonsingular_neg u v).mpr h) =
      -Affine.Point.some u v h := rfl
    rw [h3, smul_neg, h2, hs, neg_neg]

theorem exists_half_all [IsAlgClosed Ω] [W.IsElliptic] {e₁ e₂ e₃ : Ω}
    (he : TwoDivRoots W e₁ e₂ e₃) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  have h2 : (2 : Ω) ≠ 0 := two_ne_zero
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    exact hΔ (by rw [he.Δ_eq]; ring)
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    exact hΔ (by rw [he.Δ_eq]; ring)
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    exact hΔ (by rw [he.Δ_eq]; ring)
  -- the following is the merged `exists_two_nsmul_eq` of @carterleffen
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

end Alg

/- ### Descent of a half with rational x-coordinate -/

section Desc
variable {K : Type*} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
variable {F : Type*} [Field F] [Algebra K F]

theorem descend_half {X Y u : F} (hP : Affine.Nonsingular (E⁄F) X Y)
    (h2P : 2 • (Affine.Point.some X Y hP : pts E F) ≠ 0)
    (hu : 4 * u ^ 3 + (E⁄F).b₂ * u ^ 2 + 2 * (E⁄F).b₄ * u + (E⁄F).b₆ ≠ 0)
    (hX : X * (4 * u ^ 3 + (E⁄F).b₂ * u ^ 2 + 2 * (E⁄F).b₄ * u + (E⁄F).b₆) =
      u ^ 4 - (E⁄F).b₄ * u ^ 2 - 2 * (E⁄F).b₆ * u - (E⁄F).b₈) :
    ∃ R : pts E F, 2 • R = Affine.Point.some X Y hP := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (C F) := charZero_of_injective_algebraMap (algebraMap F (C F)).injective
  let ι : F →ₐ[K] C F := IsScalarTower.toAlgHom K F (C F)
  have b2 : (E⁄(C F)).b₂ = ι (E⁄F).b₂ := by rw [bc_b₂, bc_b₂, AlgHom.commutes]
  have b4 : (E⁄(C F)).b₄ = ι (E⁄F).b₄ := by rw [bc_b₄, bc_b₄, AlgHom.commutes]
  have b6 : (E⁄(C F)).b₆ = ι (E⁄F).b₆ := by rw [bc_b₆, bc_b₆, AlgHom.commutes]
  have b8 : (E⁄(C F)).b₈ = ι (E⁄F).b₈ := by
    have h1 : (E⁄(C F)).b₈ = algebraMap K (C F) E.b₈ := E.map_b₈ _
    have h3 : (E⁄F).b₈ = algebraMap K F E.b₈ := E.map_b₈ _
    rw [h1, h3, AlgHom.commutes]
  let P : pts E F := Affine.Point.some X Y hP
  have hP' : Affine.Nonsingular (E⁄(C F)) (ι X) (ι Y) := (E.baseChange_nonsingular ι.injective X Y).mpr hP
  have hιP : gmap ι P = Affine.Point.some (ι X) (ι Y) hP' := rfl
  obtain ⟨v, hv, h2R⟩ := half_pt (E⁄(C F)) (u := ι u) hP'
    (by
      rw [b2, b4, b6]
      have := (map_ne_zero ι).mpr hu
      simpa only [map_add, map_mul, map_pow, map_ofNat] using this)
    (by
      rw [b2, b4, b6, b8]
      have := congrArg ι hX
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using this)
  let R : pts E (C F) := Affine.Point.some (ι u) v hv
  have h2R' : 2 • R = gmap ι P := h2R
  have hfix (τ : Gal(C F/F)) (S : pts E F) :
      gmap (E := E) (τ.restrictScalars K).toAlgHom (gmap ι S) = gmap ι S := by
    have hc : (τ.restrictScalars K).toAlgHom.comp ι = ι := AlgHom.ext fun x ↦ τ.commutes x
    exact (Affine.Point.map_map (W' := E) ι (τ.restrictScalars K).toAlgHom S).trans (by rw [hc])
  have hinv : ∀ τ : Gal(C F/F), gmap (E := E) (τ.restrictScalars K).toAlgHom R = R := by
    intro τ
    have hs : gmap (E := E) (τ.restrictScalars K).toAlgHom R = R ∨
        gmap (E := E) (τ.restrictScalars K).toAlgHom R = -R :=
      same_x (E⁄(C F)) _ hv (τ.commutes u)
    refine hs.resolve_right fun hn ↦ h2P ?_
    have h1 : gmap (E := E) (τ.restrictScalars K).toAlgHom (2 • R) = 2 • (-R) := by
      rw [map_nsmul, hn]
    rw [smul_neg, h2R', hfix] at h1
    have h3 : gmap ι (2 • P) = 0 := by
      rw [map_nsmul, two_nsmul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    exact Affine.Point.map_injective (W' := E) ι (h3.trans (map_zero _).symm)
  obtain ⟨Q, hQ⟩ := local_fixed_descends R hinv
  refine ⟨Q, Affine.Point.map_injective (W' := E) ι ?_⟩
  change gmap ι (2 • Q) = gmap ι P
  have hQ' : gmap ι Q = R := hQ
  rw [map_nsmul, hQ', h2R']

/- ### Points coming from the algebraic closure of the base field -/

variable (j : C K →ₐ[K] C F)

theorem alg_of_x {x y : C F} (h : Affine.Nonsingular (E⁄(C F)) x y) (x₀ : C K) (hx : x = j x₀) :
    ∃ P₀ : pts E (C K), gmap j P₀ = (Affine.Point.some x y h : pts E (C F)) := by
  have : CharZero (C K) := charZero_of_injective_algebraMap (algebraMap K (C K)).injective
  obtain ⟨y₀, h₀⟩ := exists_y (E⁄(C K)) x₀
  have h' : Affine.Nonsingular (E⁄(C F)) (j x₀) (j y₀) := (E.baseChange_nonsingular j.injective x₀ y₀).mpr h₀
  let P₀ : pts E (C K) := Affine.Point.some x₀ y₀ h₀
  have h₁ : gmap j P₀ = (Affine.Point.some (j x₀) (j y₀) h' : pts E (C F)) := rfl
  rcases same_x (E⁄(C F)) h h' hx with hs | hs
  · exact ⟨P₀, h₁.trans hs.symm⟩
  · exact ⟨-P₀, by rw [map_neg, h₁]; exact hs.symm⟩

theorem alg_of_two_torsion (T : pts E (C F)) (hT : 2 • T = 0) : ∃ P₀, gmap (E := E) j P₀ = T := by
  have : CharZero (C K) := charZero_of_injective_algebraMap (algebraMap K (C K)).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (C F) := charZero_of_injective_algebraMap (algebraMap F (C F)).injective
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_twoDivRoots E (A := C K) two_ne_zero
  rcases two_torsion_cases (twoDivRoots_map E j he) two_ne_zero T hT with
    rfl | ⟨x, y, h, rfl, hx, -⟩
  · exact ⟨0, map_zero _⟩
  · rcases hx with hx | hx | hx
    exacts [alg_of_x E j h e₁ hx, alg_of_x E j h e₂ hx, alg_of_x E j h e₃ hx]

theorem alg_of_two (T : pts E (C F)) (hT : ∃ P₀, gmap (E := E) j P₀ = 2 • T) :
    ∃ P₀, gmap (E := E) j P₀ = T := by
  have : CharZero (C K) := charZero_of_injective_algebraMap (algebraMap K (C K)).injective
  obtain ⟨P₀, hP₀⟩ := hT
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_twoDivRoots E (A := C K) two_ne_zero
  obtain ⟨Q₀, hQ₀⟩ := exists_half_all (E⁄(C K)) he P₀
  have hQ₀' : 2 • (Q₀ : pts E (C K)) = P₀ := hQ₀
  obtain ⟨T₀, hT₀⟩ := alg_of_two_torsion E j (T - gmap j Q₀) (by
    rw [nsmul_sub, ← map_nsmul, hQ₀', hP₀, sub_self])
  exact ⟨T₀ + Q₀, by rw [map_add, hT₀, sub_add_cancel]⟩

theorem alg_of_two_pow (n : ℕ) (T : pts E (C F)) (hT : ∃ P₀, gmap (E := E) j P₀ = 2 ^ n • T) :
    ∃ P₀, gmap (E := E) j P₀ = T := by
  induction n generalizing T with
  | zero => simpa using hT
  | succ n ih =>
    apply alg_of_two
    apply ih
    rwa [← mul_nsmul', ← pow_succ]

end Desc

/- ### Approximation in a complete field -/

/-- The output of the approximation: all that the curve argument needs. -/
def Approx (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ b₂ b₄ b₆ b₈ x η : F, η ^ 2 = 4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆ → η ≠ 0 →
    (∀ k : K, algebraMap K F k ≠ x) →
    ∃ (k : K) (s w : F), s ^ 2 = 4 * (algebraMap K F k) ^ 3 + b₂ * (algebraMap K F k) ^ 2 +
        2 * b₄ * algebraMap K F k + b₆ ∧ w ≠ 0 ∧
      1 - b₄ * w ^ 2 - 2 * b₆ * w ^ 3 - b₈ * w ^ 4 ≠ 0 ∧
      (4 * w + b₂ * w ^ 2 + 2 * b₄ * w ^ 3 + b₆ * w ^ 4) *
        ((η + s) ^ 2 - (x - algebraMap K F k) ^ 2 * (b₂ + 4 * x + 4 * algebraMap K F k)) =
      4 * (x - algebraMap K F k) ^ 2 * (1 - b₄ * w ^ 2 - 2 * b₆ * w ^ 3 - b₈ * w ^ 4)

theorem approx_nontriv {K F : Type*} [Field K] [NontriviallyNormedField F] [CompleteSpace F]
    [CharZero F] [Algebra K F] (hd : DenseRange (algebraMap K F)) : Approx K F := by
  intro b₂ b₄ b₆ b₈ x η hη h0 hx
  let N : Polynomial F := .C 4 * .X + .C b₂ * .X ^ 2 + .C (2 * b₄) * .X ^ 3 + .C b₆ * .X ^ 4
  let M : Polynomial F := 1 - .C b₄ * .X ^ 2 - .C (2 * b₆) * .X ^ 3 - .C b₈ * .X ^ 4
  have hN (w : F) : N.eval w = 4 * w + b₂ * w ^ 2 + 2 * b₄ * w ^ 3 + b₆ * w ^ 4 := by simp [N]
  have hM (w : F) : M.eval w = 1 - b₄ * w ^ 2 - 2 * b₆ * w ^ 3 - b₈ * w ^ 4 := by simp [M]
  have hN0 : N.eval 0 = 0 := by rw [hN]; ring
  have hM0 : M.eval 0 = 1 := by rw [hM]; ring
  have hder : HasStrictDerivAt (fun w ↦ N.eval w / M.eval w) 4 0 := by
    have h1 := (N.hasStrictDerivAt 0).fun_div (M.hasStrictDerivAt 0) (by rw [hM0]; exact one_ne_zero)
    have h2 : N.derivative.eval 0 = 4 := by simp [N]
    rw [hM0, hN0, h2] at h1
    refine h1.congr_deriv ?_
    ring
  have hopen := hder.map_nhds_eq (four_ne_zero_of_two two_ne_zero)
  rw [hN0, zero_div] at hopen
  have hgood : {w : F | M.eval w ≠ 0} ∈ 𝓝 (0 : F) :=
    M.continuous.continuousAt.eventually_ne (by rw [hM0]; exact one_ne_zero)
  have himg : (fun w ↦ N.eval w / M.eval w) '' {w : F | M.eval w ≠ 0} ∈ 𝓝 (0 : F) := by
    rw [← hopen]
    exact Filter.image_mem_map hgood
  let D : F × F → F := fun p ↦ (η + p.2) ^ 2 - (x - p.1) ^ 2 * (b₂ + 4 * x + 4 * p.1)
  have hDc : Continuous D := by fun_prop
  have hD0 : D (x, η) ≠ 0 := by
    have : D (x, η) = (2 * η) ^ 2 := by simp only [D]; ring
    rw [this]
    exact pow_ne_zero 2 (mul_ne_zero two_ne_zero h0)
  have hG : ContinuousAt (fun p : F × F ↦ 4 * (x - p.1) ^ 2 / D p) (x, η) :=
    ContinuousAt.div (by fun_prop) hDc.continuousAt hD0
  have hG0 : 4 * (x - (x, η).1) ^ 2 / D (x, η) = 0 := by simp
  have hev : ∀ᶠ p in 𝓝 (x, η), 4 * (x - p.1) ^ 2 / D p ∈
      (fun w ↦ N.eval w / M.eval w) '' {w : F | M.eval w ≠ 0} ∧ D p ≠ 0 :=
    (hG.eventually_mem (by rw [hG0]; exact himg)).and (hDc.continuousAt.eventually_ne hD0)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp hev
  have hsq : HasStrictDerivAt (fun s : F ↦ s ^ 2) (2 * η) η := by
    refine (hasStrictDerivAt_pow 2 η).congr_deriv ?_
    simp
  have hsqo := hsq.map_nhds_eq (mul_ne_zero two_ne_zero h0)
  have himg2 : (fun s : F ↦ s ^ 2) '' {s | pb s} ∈ 𝓝 (η ^ 2) := by
    rw [← hsqo]
    exact Filter.image_mem_map hpb
  have hΨ : Continuous (fun t : F ↦ 4 * t ^ 3 + b₂ * t ^ 2 + 2 * b₄ * t + b₆) := by fun_prop
  have hev2 : ∀ᶠ t in 𝓝 x, 4 * t ^ 3 + b₂ * t ^ 2 + 2 * b₄ * t + b₆ ∈
      (fun s : F ↦ s ^ 2) '' {s | pb s} :=
    hΨ.continuousAt.eventually_mem (by rw [← hη]; exact himg2)
  obtain ⟨_, ⟨k, rfl⟩, hk, s, hs, hsk⟩ := Dense.inter_nhds_nonempty hd (hpa.and hev2)
  obtain ⟨⟨w, hw, hwe⟩, hD⟩ := hab hk hs
  have hwe' : N.eval w / M.eval w =
      4 * (x - algebraMap K F k) ^ 2 / D (algebraMap K F k, s) := hwe
  rw [div_eq_div_iff hw hD, hN, hM] at hwe'
  refine ⟨k, s, w, hsk, ?_, ?_, hwe'⟩
  · rintro rfl
    have : 4 * (x - algebraMap K F k) ^ 2 = 0 := by linear_combination -hwe'
    exact hx k (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp this).resolve_left (four_ne_zero_of_two two_ne_zero)))).symm
  · rw [← hM]; exact hw

theorem approx_normed {K F : Type*} [Field K] [NF : NormedField F] [CompleteSpace F]
    [CharZero F] [Algebra K F] (hd : DenseRange (algebraMap K F)) : Approx K F := by
  by_cases hnt : ∃ x : F, x ≠ 0 ∧ ‖x‖ ≠ 1
  · let _ : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne hnt
    exact approx_nontriv (F := F) hd
  · intro b₂ b₄ b₆ b₈ x η _ _ hx
    exfalso
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Dense.inter_nhds_nonempty hd (Metric.ball_mem_nhds x one_pos)
    have hk' : ‖algebraMap K F k - x‖ < 1 := mem_ball_iff_norm.mp hk
    push Not at hnt
    exact hk'.ne (hnt _ (sub_ne_zero.mpr (hx k)))

theorem approx_inf {K : Type*} [Field K] [NumberField K] (v : InfinitePlace K) :
    Approx K v.Completion := by
  have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  refine approx_normed ?_
  have h := InfinitePlace.Completion.denseRange_coe v
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨WithAbs.equiv v.1 x, rfl⟩

theorem approx_fin {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Approx K (v.adicCompletion K) := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact approx_normed (v.denseRange_algebraMap K)

/- ### Local points are algebraic points up to multiples of a power of two -/

section Weak
variable {K : Type*} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
variable {F : Type*} [Field F] [Algebra K F] (hF : Approx K F) (j : C K →ₐ[K] C F)

/-- The embedding of the rational points over a field into its geometric points. -/
private abbrev inc (F : Type*) [Field F] [Algebra K F] :=
  gmap (E := E) (IsScalarTower.toAlgHom K F (C F))

include hF in
theorem weak_two (Q : pts E F) : ∃ Q' R : pts E F,
    (∃ P₀, gmap (E := E) j P₀ = inc E F Q') ∧ Q = Q' + 2 • R := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have halg (Q : pts E F) (hQ : ∃ P₀, gmap (E := E) j P₀ = inc E F Q) : ∃ Q' R : pts E F,
      (∃ P₀, gmap (E := E) j P₀ = inc E F Q') ∧ Q = Q' + 2 • R := ⟨Q, 0, hQ, by simp⟩
  cases Q with
  | zero => exact halg _ ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | some x y h =>
  by_cases hη : 2 * y + (E⁄F).a₁ * x + (E⁄F).a₃ = 0
  · apply halg
    apply alg_of_two_torsion
    rw [← map_nsmul]
    exact (congrArg _ (two_smul_iff (E⁄F) h hη)).trans (map_zero _)
  by_cases hx : ∃ k : K, algebraMap K F k = x
  · obtain ⟨k, rfl⟩ := hx
    apply halg
    refine alg_of_x E j ((E.baseChange_nonsingular (IsScalarTower.toAlgHom K F (C F)).injective _ _).mpr h)
      (algebraMap K (C K) k) ?_
    rw [AlgHom.commutes, AlgHom.commutes]
  push Not at hx
  obtain ⟨k, s, w, hs, hw, hM, heq⟩ := hF (E⁄F).b₂ (E⁄F).b₄ (E⁄F).b₆ (E⁄F).b₈ x _
    (psi_eq (E⁄F) h.1) hη hx
  have h' := nonsing_of_sq (E⁄F) hs
  let Q : pts E F := Affine.Point.some x y h
  let Q' : pts E F := Affine.Point.some _ _ h'
  have hQ' : ∃ P₀, gmap (E := E) j P₀ = inc E F Q' := by
    refine alg_of_x E j ((E.baseChange_nonsingular (IsScalarTower.toAlgHom K F (C F)).injective _ _).mpr h')
      (algebraMap K (C K) k) ?_
    rw [AlgHom.commutes, AlgHom.commutes]
  change ∃ Q' R : pts E F, (∃ P₀, gmap (E := E) j P₀ = inc E F Q') ∧ Q = Q' + 2 • R
  by_cases h2 : 2 • (Q - Q') = 0
  · obtain ⟨P₁, hP₁⟩ := hQ'
    obtain ⟨P₂, hP₂⟩ := alg_of_two_torsion E j (inc E F (Q - Q')) (by
      rw [← map_nsmul, h2, map_zero])
    exact ⟨Q, 0, ⟨P₁ + P₂, by rw [map_add, hP₁, hP₂, ← map_add]; congr 1; abel⟩, by simp⟩
  have hxk : x - algebraMap K F k ≠ 0 := sub_ne_zero.mpr fun hh ↦ hx k hh.symm
  have hD : ∃ X Y hXY, X * (4 * (x - algebraMap K F k) ^ 2) =
        ((2 * y + (E⁄F).a₁ * x + (E⁄F).a₃ + s) ^ 2 -
          (x - algebraMap K F k) ^ 2 * ((E⁄F).b₂ + 4 * x + 4 * algebraMap K F k)) ∧
      Q - Q' = Affine.Point.some (W' := E⁄F) X Y hXY := by
    rw [sub_eq_add_neg]
    change ∃ X Y hXY, _ ∧ (Affine.Point.some x y h : pts E F) +
      Affine.Point.some _ _ ((Affine.nonsingular_neg _ _).mpr h') = _
    rw [Affine.Point.add_of_X_ne (sub_ne_zero.mp hxk)]
    refine ⟨_, _, _, ?_, rfl⟩
    rw [Affine.slope_of_X_ne (sub_ne_zero.mp hxk), Affine.addX, Affine.negY]
    simp only [WeierstrassCurve.b₂]
    field_simp
    ring
  obtain ⟨X, Y, hXY, hX, hDe⟩ := hD
  rw [hDe] at h2
  have hXN : X * (4 * w + (E⁄F).b₂ * w ^ 2 + 2 * (E⁄F).b₄ * w ^ 3 + (E⁄F).b₆ * w ^ 4) =
      1 - (E⁄F).b₄ * w ^ 2 - 2 * (E⁄F).b₆ * w ^ 3 - (E⁄F).b₈ * w ^ 4 := by
    apply mul_right_cancel₀ (mul_ne_zero (four_ne_zero_of_two two_ne_zero) (pow_ne_zero 2 hxk))
    linear_combination (4 * w + (E⁄F).b₂ * w ^ 2 + 2 * (E⁄F).b₄ * w ^ 3 + (E⁄F).b₆ * w ^ 4) * hX
      + heq
  have hu1 : 4 * w⁻¹ ^ 3 + (E⁄F).b₂ * w⁻¹ ^ 2 + 2 * (E⁄F).b₄ * w⁻¹ + (E⁄F).b₆ =
      w⁻¹ ^ 4 * (4 * w + (E⁄F).b₂ * w ^ 2 + 2 * (E⁄F).b₄ * w ^ 3 + (E⁄F).b₆ * w ^ 4) := by
    field_simp
  have hu2 : w⁻¹ ^ 4 - (E⁄F).b₄ * w⁻¹ ^ 2 - 2 * (E⁄F).b₆ * w⁻¹ - (E⁄F).b₈ =
      w⁻¹ ^ 4 * (1 - (E⁄F).b₄ * w ^ 2 - 2 * (E⁄F).b₆ * w ^ 3 - (E⁄F).b₈ * w ^ 4) := by
    field_simp
  obtain ⟨R, hR⟩ := descend_half E (u := w⁻¹) hXY h2
    (by
      rw [hu1]
      refine mul_ne_zero (pow_ne_zero 4 (inv_ne_zero hw)) fun h0 ↦ hM ?_
      rw [← hXN, h0, mul_zero])
    (by rw [hu1, hu2, ← hXN]; ring)
  exact ⟨Q', R, hQ', by rw [hR, ← hDe]; abel⟩

include hF in
theorem weak_two_pow (n : ℕ) (Q : pts E F) : ∃ Q' R : pts E F,
    (∃ P₀, gmap (E := E) j P₀ = inc E F Q') ∧ Q = Q' + 2 ^ n • R := by
  induction n with
  | zero => exact ⟨0, Q, ⟨0, (map_zero _).trans (map_zero _).symm⟩, by simp⟩
  | succ n ih =>
    obtain ⟨Q₁, R₁, ⟨P₁, hP₁⟩, h₁⟩ := ih
    obtain ⟨Q₂, R₂, ⟨P₂, hP₂⟩, h₂⟩ := weak_two E hF j R₁
    refine ⟨Q₁ + 2 ^ n • Q₂, R₂, ⟨P₁ + 2 ^ n • P₂, ?_⟩, ?_⟩
    · rw [map_add, map_add, map_nsmul, map_nsmul, hP₁, hP₂]
    · rw [h₁, h₂, pow_succ, mul_nsmul', nsmul_add, add_assoc]

include hF in
/-- **Approximation.** A torsion valued cocycle that is a coboundary over the local geometric
points is a coboundary of a global algebraic point on the decomposition group. -/
theorem algebraic_witness {n : ℕ} (d : locallyTrivialCocycles E)
    (hd : ∀ σ, 2 ^ n • d.val σ = 0) (hl : locallyTrivial E d.val F) :
    ∃ P₀ : pts E (C K), ∀ (τ : Gal(C F/F)) (σ : Gal(C K/K)), (∀ x, τ (j x) = j (σ x)) →
      d.val σ = gmap (E := E) σ.toAlgHom P₀ - P₀ := by
  obtain ⟨P, R, hR, hP⟩ := local_kummer_point d hd hl j
  obtain ⟨Q', R', ⟨P₁, hP₁⟩, hQ'⟩ := weak_two_pow E hF j n R
  obtain ⟨P₀, hP₀⟩ := alg_of_two_pow E j n (P - inc E F R') ⟨P₁, by
    rw [nsmul_sub, ← hR, ← map_nsmul, ← map_sub, hP₁, hQ', add_sub_cancel_right]⟩
  refine ⟨P₀, fun τ σ h ↦ Affine.Point.map_injective (W' := E) j ?_⟩
  change gmap (E := E) j (d.val σ) = gmap (E := E) j _
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (h x).symm
  have e1 : gmap (E := E) j (gmap (E := E) σ.toAlgHom P₀) =
      gmap (E := E) (τ.restrictScalars K).toAlgHom (gmap (E := E) j P₀) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  have e2 : gmap (E := E) (τ.restrictScalars K).toAlgHom (inc E F R') = inc E F R' := by
    have hc : (τ.restrictScalars K).toAlgHom.comp (IsScalarTower.toAlgHom K F (C F)) =
      IsScalarTower.toAlgHom K F (C F) := AlgHom.ext fun x ↦ τ.commutes x
    exact (Affine.Point.map_map (W' := E) _ (τ.restrictScalars K).toAlgHom R').trans (by rw [hc])
  rw [map_sub, e1, hP₀, map_sub, e2, hP τ σ h]
  abel

end Weak

/- ### From explicit cocycles to registered classes -/

section Class
open CategoryTheory TopRep ContRepresentation ContinuousCohomology ShaBridge

universe u v w

theorem exists_cycle_of_d {k : Type u} [Ring k] [TopologicalSpace k]
    (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) (x : K.X i) (hx : K.d i (i + 1) x = 0) :
    ∃ z : K.cycles i, K.iCycles i z = x := by
  let e := Limits.IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.inv (K.iCycles i) = TopModuleCat.kerι (K.d i (i + 1)) :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingParallelPair.zero
  exact ⟨e.inv ⟨x, hx⟩, (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom he _).trans (TopModuleCat.kerι_apply _ _))⟩

theorem exists_cycle {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) (c : G → X) (hc : Continuous c)
    (hmul : ∀ σ τ, c (σ * τ) = c σ + X.ρ σ (c τ)) : ∃ z : cocycles X 1, ∀ σ, inhom X z σ = c σ := by
  let f : C(G, C(G, X)) := ContinuousMap.curry ⟨fun p : G × G ↦ c p.2 - c p.1,
    (hc.comp continuous_snd).sub (hc.comp continuous_fst)⟩
  have hf (x y : G) : f x y = c y - c x := rfl
  have hmem : f ∈ ((resolution' X).X 1).ρ.invariants := by
    intro g
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    change X.ρ g (f (g⁻¹ * x) (g⁻¹ * y)) = f x y
    have hm (a : G) : c a = c g + X.ρ g (c (g⁻¹ * a)) := by
      rw [← hmul, mul_inv_cancel_left]
    rw [hf, hf, map_sub, hm x, hm y]
    abel
  let s : (homogeneousCochains X).X 1 := ⟨f, hmem⟩
  obtain ⟨z, hz⟩ := exists_cycle_of_d (homogeneousCochains X) 1 s (by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    apply ContinuousMap.ext
    intro t
    refine (d₁_apply X s x y t).trans ?_
    change f y t - (f x t - f x y) = 0
    rw [hf, hf, hf]
    abel)
  have h1 : c 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one] at h
    exact left_eq_add.mp h
  refine ⟨z, fun σ ↦ ?_⟩
  change ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [hz]
  change f 1 σ = _
  rw [hf, h1, sub_zero]

variable {K : Type u} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]

theorem restrict_zero {n : ℕ} (d : locallyTrivialCocycles E) (hd : ∀ σ, 2 ^ n • d.val σ = 0)
    (V : Type u) [Field V] [Algebra K V] (hV : Approx K V) (hl : locallyTrivial E d.val V)
    (z : Z1 E) (hz : ∀ σ, coc E z σ = d.val σ) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0 := by
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := { g₀ with
    commutes' := fun r ↦ (hg₀K r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r).symm }
  obtain ⟨P₀, hP₀⟩ := algebraic_witness E hV j d hd hl
  refine (map_π (Field.absoluteGaloisGroup.map (algebraMap K V)) z).trans
    (π_eq_zero_of_inhom _ P₀ fun τ ↦
      (inhom_cocyclesMap (Field.absoluteGaloisGroup.map (algebraMap K V)) z τ).trans ?_)
  exact (hz _).trans (hP₀ τ _ fun x ↦ (hg₀ τ x).symm)

theorem exists_class {n : ℕ} (d : locallyTrivialCocycles E) (hd : ∀ σ, 2 ^ n • d.val σ = 0) :
    ∃ z : Z1 E, (∀ σ, coc E z σ = d.val σ) ∧ cls E z ∈ E.tateShafarevich := by
  have : DiscreteTopology (Affine.galoisRepresentation E).V :=
    ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨z, hz⟩ := exists_cycle.{0, u, u} (Affine.galoisRepresentation E) d.val
    (continuous_discrete_rng.mpr d.property.1) d.property.2.1
  refine ⟨z, hz, (mem_tateShafarevich _ _ _ _).mpr fun v ↦ ?_,
    (mem_tateShafarevich _ _ _ _).mpr fun v ↦ ?_⟩
  · exact restrict_zero E d hd _ (approx_inf v) (d.property.2.2.1 v) z hz
  · exact restrict_zero E d hd _ (approx_fin v) (d.property.2.2.2 v) z hz

/-- The Kummer count. -/
theorem kummer_card (hP : Finite E.Point) (hS : Finite E.tateShafarevich) (n : ℕ)
    (S : Finset (Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K))))
    (hloc : ∀ c ∈ S, ∃ d : locallyTrivialCocycles E, d.val = c ∧ ∀ σ, 2 ^ n • d.val σ = 0)
    (hdist : ∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure K)), 2 ^ n • T = 0 ∧
          ∀ σ : Field.absoluteGaloisGroup K,
            c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → c = d) :
    S.card ≤ Nat.card E.Point * Nat.card E.tateShafarevich := by
  have hcls (c : S) : ∃ z : Z1 E, (∀ σ, coc E z σ = c.1 σ) ∧ cls E z ∈ E.tateShafarevich := by
    obtain ⟨d, hd, h⟩ := hloc c.1 c.2
    obtain ⟨z, hz⟩ := exists_class E d h
    exact ⟨z, by rw [← hd]; exact hz⟩
  have htor (c : S) (σ) : 2 ^ n • c.1 σ = 0 := by
    obtain ⟨d, hd, h⟩ := hloc c.1 c.2
    rw [← hd]
    exact h σ
  choose z hz hzS using hcls
  let f : S → E.tateShafarevich := fun c ↦ ⟨cls E (z c), hzS c⟩
  have hf (c d : S) (h : f c = f d) : ∃ P : pts E (C K), ∀ σ : Field.absoluteGaloisGroup K,
      c.1 σ - d.1 σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
    obtain ⟨P, hP⟩ := sub_coboundary E (z c) (z d) (congrArg Subtype.val h)
    exact ⟨P, fun σ ↦ by rw [← hP σ, hz, hz]⟩
  -- a representative of each nonempty fibre
  let r : E.tateShafarevich → S → S := fun t c ↦ if h : ∃ c₀ : S, f c₀ = t then h.choose else c
  have hr (c : S) : f (r (f c) c) = f c := by
    have h : ∃ c₀ : S, f c₀ = f c := ⟨c, rfl⟩
    simp only [r, dif_pos h]
    exact h.choose_spec
  have hr2 (c d : S) (h : f c = f d) : r (f c) c = r (f d) d := by
    have h1 : ∃ c₀ : S, f c₀ = f d := ⟨d, rfl⟩
    rw [h]
    simp only [r, dif_pos h1]
  choose P hP' using fun c : S ↦ hf c (r (f c) c) (hr c).symm
  have hQ (c : S) : ∃ Q : pts E K, inc E K Q = 2 ^ n • P c := by
    refine local_fixed_descends (V := K) (2 ^ n • P c) fun τ ↦ ?_
    have h1 : gmap (E := E) (τ.restrictScalars K).toAlgHom (P c) - P c =
      c.1 τ - (r (f c) c).1 τ := (hP' c τ).symm
    have h2 := congrArg (2 ^ n • ·) h1
    simp only [nsmul_sub] at h2
    have h0 : 2 ^ n • c.1 τ - 2 ^ n • (r (f c) c).1 τ = 0 :=
      (congrArg₂ (· - ·) (htor c τ) (htor (r (f c) c) τ)).trans (sub_zero 0)
    have h3 := h2.trans h0
    rw [← map_nsmul] at h3
    exact sub_eq_zero.mp h3
  choose Q hQ using hQ
  have hEK : (E⁄K) = E := E.map_id
  have hfin : Finite (pts E K) := by
    change Finite (Affine.Point (E⁄K))
    rw [hEK]
    exact hP
  have hcard : Nat.card (pts E K) = Nat.card E.Point := by
    change Nat.card (Affine.Point (E⁄K)) = _
    rw [hEK]
  have hinj : Function.Injective (fun c : S ↦ (Q c, f c)) := by
    intro c d hcd
    have hq : Q c = Q d := congrArg Prod.fst hcd
    have hff : f c = f d := congrArg Prod.snd hcd
    apply Subtype.ext
    refine hdist c.1 c.2 d.1 d.2 ⟨P c - P d, ?_, fun σ ↦ ?_⟩
    · rw [nsmul_sub, ← hQ, ← hQ, hq, sub_self]
    · have h1 := hP' c σ
      have h2 := hP' d σ
      rw [← hr2 c d hff] at h2
      rw [map_sub, show c.1 σ - d.1 σ = (c.1 σ - (r (f c) c).1 σ) - (d.1 σ - (r (f c) c).1 σ) by abel,
        h1, h2]
      abel
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, hcard, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

end Class
end
end BSDResearch.Greenberg
end

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H2 := by
  intro E _ hP hS n S hloc hdist
  exact BSDResearch.Greenberg.kummer_card E hP hS n S
    (fun c hc ↦ ⟨⟨c, (hloc c hc).1, (hloc c hc).2.1, (hloc c hc).2.2.2.1, (hloc c hc).2.2.2.2⟩,
      rfl, (hloc c hc).2.2.1⟩) hdist

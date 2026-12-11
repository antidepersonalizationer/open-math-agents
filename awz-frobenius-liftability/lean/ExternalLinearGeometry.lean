import LinearFamilyGeometry
import LinearFamilyPolynomial
import HypersurfaceTwists
import ToricGeometry

/-! Cited, generic geometric tools for linear systems. Chart coefficients
are computed from the ACTUAL bundle map, a ring coordinate and a frame in
LinearFamilyGeometry; no classification or nonvanishing is stored in a
presentation field. The Jacobian calculation and nonzero annihilator are
checked separately in the internal polynomial modules. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def p1SplitBundle (n : ℕ) (a : Fin n → ℤ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  ⨁ fun i : Fin n => p1LineBundle K (a i)

namespace External

/-- EXTERNAL: the standard affine cover of P¹ and the standard frames of
O(a) on it, Hartshorne II.2 and II.5; also the construction of O(a) by
homogeneous localizations in II.5. These data do not depend on a bundle map. -/
theorem p1_line_atlas (a : ℤ) : Nonempty (P1LineAtlas K a) := by
  sorry

/-- EXTERNAL: a Cartier equation of bidegree (a,1) is a row of sections
of O(a), and its zero scheme is Proj of the symmetric algebra of the
cokernel of the dual row. This is the standard relative hyperplane
description (Hartshorne II.7, projectivization of a quotient, and II.6,
effective Cartier divisors). No generation or toricity is asserted. -/
theorem bidegree_one_linear_presentation {m d : Fin 2 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hm : m 0 = 1) (hd : d 1 = 1) :
    ∃ φ : P1LinearMap K (m 1) (d 0 : ℤ), φ ≠ 0 ∧
      ∃ e : H.scheme ≅ linearFamilyScheme K φ,
        e.hom ≫ linearFamilyStructureMap K φ = H.structureMap := by
  sorry

/-- EXTERNAL: stalkwise surjectivity, Nakayama and the Nullstellensatz,
on an actual affine cover with actual coefficient polynomials;
Hartshorne II.5 and I.1. This applies to every row of sections. -/
theorem bundle_row_epi_iff [IsAlgClosed K] {n : ℕ} {a : ℤ}
    (A : P1LineAtlas K a) (φ : P1LinearMap K n a) :
    Epi φ.hom ↔
      (∀ t : K, ∃ i, (coefficientOnChart K A.first φ i).eval t ≠ 0) ∧
      (∀ t : K, ∃ i, (coefficientOnChart K A.second φ i).eval t ≠ 0) := by
  sorry

/-- EXTERNAL: the generic Jacobian criterion, Hartshorne I.5, on the
projective affine charts of a nonzero fiber-linear equation. It is
stated with raw partial derivatives; their evaluation and the resulting
basepoint-free deduction are proved in the internal polynomial modules. -/
theorem smooth_linear_family_raw_jacobian [IsAlgClosed K] {n : ℕ} {a : ℤ}
    (φ : P1LinearMap K n a) (hφ : φ ≠ 0)
    (C : P1LineChart K a) [Smooth (linearFamilyStructureMap K φ)] :
    ∀ (t : K) (y : Fin (n + 1) → K), y ≠ 0 →
      MvPolynomial.eval (fun z : Option (Fin (n + 1)) => z.elim t y)
        (AWZ.linearFamilyEquation (coefficientOnChart K C φ)) = 0 →
      ∃ j : Option (Fin (n + 1)), MvPolynomial.eval (fun z => z.elim t y)
        (MvPolynomial.pderiv j (AWZ.linearFamilyEquation (coefficientOnChart K C φ))) ≠ 0 := by
  sorry

/-- EXTERNAL: dualizing a locally split surjection of vector bundles,
then taking its cokernel, produces a vector bundle; Hartshorne II.5. -/
theorem linear_quotient_locally_free {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) [Epi φ.hom] :
    Scheme.Modules.isFiniteLocallyFree (projectiveSpace K 1) (linearFamilyQuotient K φ).obj := by
  sorry

/-- EXTERNAL: rank additivity in that locally split sequence. -/
theorem linear_quotient_rank {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) [Epi φ.hom]
    (hE : Scheme.Modules.isFiniteLocallyFree (projectiveSpace K 1) (linearFamilyQuotient K φ).obj)
    (x : projectiveSpace K 1) :
    FiniteLocallyFreeSheaf.rank
      (⟨(linearFamilyQuotient K φ).obj, hE⟩ : FiniteLocallyFreeSheaf _) x = n := by
  sorry

/-- EXTERNAL: Birkhoff--Grothendieck splitting on P¹, in its algebraic
form over a field. The rank is specified, so the conclusion has exactly
n line summands. This theorem is independent of any hypersurface. -/
theorem p1_vector_bundle_splits (E : FiniteLocallyFreeSheaf (projectiveSpace K 1))
    (n : ℕ) (hE : ∀ x, E.rank x = n) :
    ∃ a : Fin n → ℤ, Nonempty (E ≅ p1SplitBundle K n a) := by
  sorry

/-- EXTERNAL: the projectivization of a sum of equivariant line bundles
on a toric base is toric; Cox--Little--Schenck, Toric Varieties, §7.3.
Here the base is P¹ and the line bundles are its standard O(a_i). -/
theorem split_p1_projective_bundle_toric (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℤ) :
    IsToric ((projectiveSpace K 1).projectiveBundleToBase
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K n a)) ≫
        (projectiveSpaceOver K 1).hom) := by
  sorry

/-- EXTERNAL: isomorphism invariance of an actual torus action with an
equivariant dense open orbit; Cox--Little--Schenck, §3.1. -/
theorem toric_iso {X Y : Scheme.{u}} (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K)
    (e : X ≅ Y) (he : e.hom ≫ sY = sX) : IsToric sX ↔ IsToric sY := by
  sorry

/-- EXTERNAL: a linear hyperplane is projective space, and projective
space is toric; Hartshorne I.2 and Cox--Little--Schenck, §3.1. -/
theorem ordinary_hyperplane_toric {m d : Fin 1 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hm : 1 ≤ m 0) (hd : d 0 = 1) :
    IsToric H.structureMap := by
  sorry

/-- EXTERNAL: the actual projective-space model of a linear hyperplane,
Hartshorne I.2; recorded as well as its toricity so that the geometric
description in Main Theorem A(4a) is covered explicitly. -/
theorem ordinary_hyperplane_model {m d : Fin 1 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hm : 1 ≤ m 0) (hd : d 0 = 1) :
    ∃ e : H.scheme ≅ projectiveSpace K (m 0 - 1),
      e.hom ≫ (projectiveSpaceOver K (m 0 - 1)).hom = H.structureMap := by
  sorry

end External
end AWZ.Geometry

import ConfigurationQuotient
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Generic representation-theoretic background, independent of any
polarization or chamber. These interfaces say only how torus characters
are read from polynomial weights, and how the determinant character of
GL2 is recovered from an even-degree SL2 invariant. They assert no
restriction isomorphism, no toricity and no Frobenius conclusion. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ.Geometry.External
universe u v w
variable (R : Type u) [CommRing R]

/-- EXTERNAL: the character decomposition of a polynomial representation
of a split torus; Cox-Little-Schenck, Toric Varieties, Sections 1.1 and
3.1, and the standard diagonalizable-group weight decomposition.
Functorial testing over all coefficient algebras is essential here. -/
theorem polynomial_multigraded_iff_torus_character
    {ι : Type v} {σ : Type w} [Fintype ι] [DecidableEq ι]
    (w : σ → ι → ℕ) (deg : ι → ℕ) (f : MvPolynomial σ R) :
    f.IsWeightedHomogeneous w deg ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] (t : ι → Sˣ) (x : σ → S),
        aeval (fun i => (∏ j, (t j : S) ^ w i j) * x i) f =
          (∏ j, (t j : S) ^ deg j) * aeval x f := by
  sorry

/-- EXTERNAL: GL2/SL2 is Gm by determinant. An SL2 invariant of ordinary
degree 2h has determinant character h. This is standard relative
invariant theory (Mumford-Fogarty-Kirwan, GIT, Chapter 2); it is valid in
characteristic two as a statement about group schemes and functorial
invariants, not just rational points of a fixed field. -/
theorem sl2_invariant_gl2_character {n : ℕ} (f : ConfigurationPolynomial R n) (h : ℕ)
    (hhom : f.IsHomogeneous (2 * h)) (hinv : IsConfigurationInvariant R f)
    {S : Type u} [CommRing S] [Algebra R S] (a b c d : S)
    (hdet : IsUnit (a * d - b * c)) (x y : Fin n → S) :
    configurationEval R (fun i => a * x i + b * y i) (fun i => c * x i + d * y i) f =
      (a * d - b * c) ^ h * configurationEval R x y f := by
  sorry

end AWZ.Geometry.External

import BlowupSectionClasses
import CurvePullback
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The cited geometric background for point blowups. None of the
non-liftability statements, polynomial degree contradictions or class
computations from this manuscript is admitted in this file. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

/-- EXTERNAL: blowing up distinct rational points in a smooth variety is
smooth of the same dimension; Hartshorne II.7, point-blowup charts. -/
theorem standard_point_blowup_smooth (d : ℕ) (hd : 2 ≤ d) :
    SmoothOfRelativeDimension d (standardPointBlowupStructureMap K d) := by
  sorry

/-- EXTERNAL: a blowup in a coherent ideal of projective space is
projective and hence proper; Hartshorne II.7. -/
theorem standard_point_blowup_proper (d : ℕ) (hd : 2 ≤ d) :
    IsProper (standardPointBlowupStructureMap K d) := by
  sorry

/-- EXTERNAL: the blowup is an isomorphism away from its finitely many
centers and is nonempty in positive dimension; Hartshorne II.7. -/
theorem standard_point_blowup_nonempty (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (standardPointBlowup K d) := by
  sorry

/-- EXTERNAL: the inverse image of each point ideal defines its
exceptional effective Cartier divisor; Hartshorne II.7. -/
theorem standard_exceptional_cartier (d : ℕ) (hd : 2 ≤ d) :
    ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier := by
  sorry

/-- EXTERNAL: the exceptional divisors are P^(d-1), in particular
smooth; Hartshorne II.7. -/
theorem standard_exceptional_smooth (d : ℕ) (hd : 2 ≤ d) (i : Option (Fin (d + 1))) :
    Smooth ((standardExceptionalIdeal K d i).subschemeι ≫ standardPointBlowupStructureMap K d) := by
  sorry

/-- EXTERNAL: exceptional divisors over distinct centers are disjoint,
as follows from the blowup projection; Hartshorne II.7. -/
theorem standard_exceptional_disjoint (d : ℕ) (hd : 2 ≤ d) :
    Pairwise (fun i j => Disjoint (standardExceptionalIdeal K d i).support
      (standardExceptionalIdeal K d j).support) := by
  sorry

/-- EXTERNAL: the exceptional normal line is O(-1) on P^(d-1), and
H0(P^(d-1),O(-q))=0 for q>0; Hartshorne II.7 and III.5.1.
This is the usual generic negative-normal calculation for a point blowup. -/
theorem standard_exceptional_negative (d : ℕ) (hd : 2 ≤ d)
    (hE : ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier)
    (i : Option (Fin (d + 1))) (q : ℕ) (hq : 1 ≤ q) :
    ¬ HasNonzeroSectionClass ((divisorNormalClass (standardExceptionalIdeal K d i) (hE i)) ^ (q : ℤ)) := by
  sorry

/-- EXTERNAL: canonical divisor of the blowup at smooth points,
K_B=-(d+1)H+(d-1)sum E_i; Hartshorne II.8 and III.7.2, or the
Jacobian determinant of the standard blowup charts. The subsequent
twist by the compatibility multiplicity is computed internally. -/
theorem standard_point_blowup_canonical (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (standardPointBlowupStructureMap K d)]
    (hE : ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier) :
    LineBundleClass.mk (standardBlowupCanonicalBundle K d) =
      standardBlowupHyperplaneClass K d ^ (-(d : ℤ) - 1) *
        ∏ i, standardExceptionalClass K d i (hE i) ^ (-((d : ℤ) - 1)) := by
  sorry

/-- EXTERNAL: the standard description of sections on a point blowup
as homogeneous polynomials with prescribed point multiplicities;
Hartshorne II.5 (homogeneous ideals and their sheaves), II.7 (blowups).
The degrees and multiplicities are arbitrary. No nonexistence result is
included: the manuscript's polynomial obstruction is a separate proof. -/
theorem standard_blowup_polynomial_sections (d : ℕ) (hd : 2 ≤ d)
    (hE : ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier)
    (D : ℕ) (m : Option (Fin (d + 1)) → ℕ)
    (h : HasNonzeroSectionClass (standardBlowupPolynomialClass K d D hE m)) :
    ∃ G : MvPolynomial (Fin (d + 1)) K, G ≠ 0 ∧ G.IsHomogeneous D ∧
      (∀ i, G ∈ AWZ.coordinatePointIdeal i ^ (m (some i))) ∧
      G ∈ (AWZ.diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^ (m none) := by
  sorry

/-- EXTERNAL: PGL_(d+1) acts transitively on ordered projective frames,
and blowing up is functorial under an isomorphism; classical projective
linear algebra and Hartshorne II.7. The conclusion is an actual scheme
isomorphism over K, with no Frobenius or splitting claim. -/
theorem projective_frame_blowup_model (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (d + 2) → Fin (d + 1) → K) (hQ : InGeneralLinearPosition K d Q) :
    ∃ e : pointBlowup K d Q ≅ standardPointBlowup K d,
      e.hom ≫ standardPointBlowupStructureMap K d = pointBlowupStructureMap K d Q := by
  sorry

section CompatibleSection
variable (p : ℕ) [Fact p.Prime] [CharP K p] [hPerfect : PerfectRing K p]
include hPerfect

/-- EXTERNAL: AWZ II, Lemmas 3.3 and 3.1 (arXiv:2102.02788): a
Frobenius lifting is compatible with a disjoint smooth divisor having
the stated negative normal sections, and the induced splitting section
vanishes to order p-1 along it. The line bundle is required to be the
actual canonical bundle. No point configuration or polynomial is assumed. -/
theorem negative_divisors_compatible_section {X : Scheme.{u}} [Nonempty X]
    (s : X ⟶ fieldBase K) (n : ℕ) [SmoothOfRelativeDimension n s] [IsProper s]
    (ω : InvertibleSheaf X) (hω : Nonempty (ω.obj ≅ differentialForms K s n))
    {ι : Type*} [Fintype ι] (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsEffectiveCartier)
    (hSmooth : ∀ i, Smooth ((J i).subschemeι ≫ s))
    (hDisjoint : Pairwise (fun i j => Disjoint (J i).support (J j).support))
    (hNeg : ∀ i q, 1 ≤ q → q ≤ p →
      ¬ HasNonzeroSectionClass ((divisorNormalClass (J i) (hJ i)) ^ (q : ℤ)))
    (hLift : GloballyFLiftable p K X s) :
    HasNonzeroSectionClass ((LineBundleClass.mk ω) ^ (1 - (p : ℤ)) *
      ∏ i, LineBundleClass.mk (hJ i).toInvertibleSheaf ^ ((p : ℤ) - 1)) := by
  sorry

/-- EXTERNAL: base change of a Frobenius lifting along a perfect field
extension (AWZ II, Section 5), together with flat base change of blowups
(Hartshorne II.7). The standard centers have only coordinates 0 and 1,
so their model after field extension is the same standard configuration.
No non-liftability assertion is included in this reference. -/
theorem standard_blowup_lift_baseChange (L : Type u) [Field L] [Algebra K L]
    [CharP L p] [PerfectRing L p] (d : ℕ)
    (h : GloballyFLiftable p K (standardPointBlowup K d) (standardPointBlowupStructureMap K d)) :
    GloballyFLiftable p L (standardPointBlowup L d) (standardPointBlowupStructureMap L d) := by
  sorry

end CompatibleSection
end AWZ.Geometry.External

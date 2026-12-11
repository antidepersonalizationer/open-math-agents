import TwoPointSectionMaps

/-! The monomial section ring of the two-point torus quotient. It is
defined independently of the heavy-pair condition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped DirectSum
open MvPolynomial CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

instance sliceSectionGraded (W : ConfigurationPolarization m) :
    SetLike.GradedMonoid (sliceSection R W) where
  one_mem := by
    change IsWeightedHomogeneous sliceVariableDegree (1 : SlicePolynomial R m)
      (fun i => 0 * sliceDegree W i)
    have h : (fun i => 0 * sliceDegree W i) = (0 : Fin (m + 4) → ℕ) := by ext i; simp
    rw [h]
    exact isWeightedHomogeneous_one R _
  mul_mem := by
    intro i j f g hf hg
    change (f * g).IsWeightedHomogeneous sliceVariableDegree (fun a => (i + j) * sliceDegree W a)
    convert hf.mul hg using 1
    ext a
    exact Nat.add_mul i j _

abbrev SliceSectionRing (W : ConfigurationPolarization m) := ⨁ k : ℕ, sliceSection R W k

def sliceSectionGrading (W : ConfigurationPolarization m) :=
  DirectSum.summand R (fun k : ℕ => ↥(sliceSection R W k))

instance sliceSubmoduleAddSubgroup (W : ConfigurationPolarization m) :
    AddSubgroupClass (Submodule R (SliceSectionRing R W)) (SliceSectionRing R W) :=
  @Submodule.addSubgroupClass R (SliceSectionRing R W) inferInstance inferInstance inferInstance

instance sliceSectionGradedAlgebra (W : ConfigurationPolarization m) :
    GradedAlgebra (sliceSectionGrading R W) := by
  unfold sliceSectionGrading
  exact DirectSum.instGradedAlgebraSummand

def sliceQuotient (W : ConfigurationPolarization m) : Scheme.{u} := Proj (sliceSectionGrading R W)

def sliceCoefficientHom (W : ConfigurationPolarization m) :
    R →+* ↥(sliceSectionGrading R W 0) where
  toFun r := ⟨algebraMap R (SliceSectionRing R W) r, by
    rw [DirectSum.algebraMap_apply]
    exact DirectSum.of_mem_summand 0 _⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_one' := by apply Subtype.ext; exact map_one _
  map_add' a b := by apply Subtype.ext; exact map_add _ a b
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a b

def sliceQuotientStructureMap (W : ConfigurationPolarization m) :
    sliceQuotient R W ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (sliceSectionGrading R W) ≫ Spec.map (CommRingCat.ofHom (sliceCoefficientHom R W))

end AWZ.Geometry

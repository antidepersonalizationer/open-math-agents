import GeometryFoundations
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.WittVector.Truncated.Basic

/-! The special fiber of a flat W_2 lifting is an actual first-order
thickening, so it has the same underlying topological space. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable {p : ℕ} {K : Type u} [Field K] [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem reduction_eq_constantCoeff :
    (WittBase.reduction (p := p) (R := K)) =
      (TruncatedWittVector.constantCoeff : WittBase.W2 p K →+* K) := by
  ext x
  exact (WittBase.reduction_coeff x).trans (TruncatedWittVector.constantCoeff_apply x).symm

omit [CharP K p] in
theorem reduction_surjective :
    Function.Surjective (WittBase.reduction (p := p) (R := K)) := by
  rw [reduction_eq_constantCoeff]
  exact TruncatedWittVector.constantCoeff_surjective

variable [PerfectRing K p]

theorem reduction_ker_square_zero :
    (RingHom.ker (WittBase.reduction (p := p) (R := K))) ^ 2 = ⊥ := by
  rw [reduction_eq_constantCoeff, TruncatedWittVector.ker_constantCoeff,
    Ideal.span_singleton_pow]
  have hp : (p : WittBase.W2 p K) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero _ (p ^ 2)
  rw [hp, Ideal.span_singleton_zero]

instance baseReduction_firstOrderThickening :
    IsFirstOrderThickening (baseReduction p K) := by
  apply (IsFirstOrderThickening.SpecMap_iff
    (CommRingCat.ofHom (WittBase.reduction (p := p) (R := K))) reduction_surjective).mpr
  exact (pow_two _).symm.trans reduction_ker_square_zero

instance FlatWittLift.specialFiber_firstOrderThickening {X : Scheme.{u}}
    {s : X ⟶ fieldBase K} (A : FlatWittLift p K X s) :
    IsFirstOrderThickening A.specialFiber :=
  MorphismProperty.of_isPullback (P := @IsFirstOrderThickening) A.fiberSquare.flip
    (baseReduction_firstOrderThickening (p := p) (K := K))

theorem FlatWittLift.specialFiber_isHomeomorph {X : Scheme.{u}}
    {s : X ⟶ fieldBase K} (A : FlatWittLift p K X s) :
    IsHomeomorph A.specialFiber :=
  IsUniversalHomeomorphism.isHomeomorph A.specialFiber

end AWZ.Geometry

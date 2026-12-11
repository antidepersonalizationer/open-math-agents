import ExternalTangentGeometry
import CohomologyRanks

/-! Restrictions and rank inequalities for the actual tangent-normal
sequence. These generic arguments are applied to the two remaining cases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}
variable (H : MultiprojectiveHypersurface K m d)

def ambientTangentKernelIso (a : Fin r → ℤ) :
    (ambientTangentTwistBundle K m a).obj ⊗ H.ideal.sheaf ≅
      (ambientTangentTwistBundle K m (a + fun i => -(d i : ℤ))).obj :=
  (α_ _ _ _) ≪≫
    (Iso.refl _ ⊗ᵢ ((Iso.refl _ ⊗ᵢ H.idealIsoNegative) ≪≫ multiTwistTensorIso K m a _))

def ambientTangentRestrictionEquiv (a : Fin r → ℤ) (q : ℕ)
    (h₀ : Subsingleton (Cohomology
      (ambientTangentTwistBundle K m (a + fun i => -(d i : ℤ))).obj q))
    (h₁ : Subsingleton (Cohomology
      (ambientTangentTwistBundle K m (a + fun i => -(d i : ℤ))).obj (q + 1))) :
    Cohomology (ambientTangentTwistBundle K m a).obj q ≃ₗ[K]
      Cohomology ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj
        (ambientTangentTwistBundle K m a)).obj q := by
  have hv₀ := (cohomologyBaseLinearEquivOfIso K (H.ambientTangentKernelIso a) q).injective.subsingleton
  have hv₁ := (cohomologyBaseLinearEquivOfIso K (H.ambientTangentKernelIso a) (q + 1)).injective.subsingleton
  exact DivisorRestriction.cohomologyRestrictionEquiv H.ideal
    (ambientTangentTwistBundle K m a) K q hv₀ hv₁

theorem lineRestriction_h0_dimension (a : Fin r → ℤ)
    (h₁ : Subsingleton (Cohomology
      (multiTwist K m (a + fun i => -(d i : ℤ))).obj 1)) :
    Module.finrank K (Cohomology (H.twist a).obj 0) +
      Module.finrank K (Cohomology (multiTwist K m (a + fun i => -(d i : ℤ))).obj 0) =
      Module.finrank K (Cohomology (multiTwist K m a).obj 0) := by
  have : IsProper (H.scheme ↘ fieldBase K) := H.isProper
  have : IsProper (multiprojectiveSpace K m ↘ fieldBase K) := multiprojective_proper K m
  let F := (InvertibleSheaf.toFiniteLocallyFree _).obj (multiTwist K m a)
  let S := DivisorRestriction.sequence H.ideal F
  have hv := (cohomologyBaseLinearEquivOfIso K (H.lineRestrictionKernelIso a) 1).injective.subsingleton
  have hfk : Module.Finite K (Cohomology
      (multiTwist K m (a + fun i => -(d i : ℤ))).obj 0) := finite_cohomology_of_isProper K _ 0
  have hf₀ : Module.Finite K (Cohomology S.X₁ 0) :=
    Module.Finite.equiv (cohomologyBaseLinearEquivOfIso K (H.lineRestrictionKernelIso a) 0).symm
  have hf₁ : Module.Finite K (Cohomology S.X₂ 0) := by
    change Module.Finite K (Cohomology (multiTwist K m a).obj 0)
    exact finite_cohomology_of_isProper K _ 0
  have hfX : Module.Finite K (Cohomology
      ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj F).obj 0) := by
    change Module.Finite K (Cohomology (H.twist a).obj 0)
    exact finite_cohomology_of_isProper K _ 0
  have hf₂ : Module.Finite K (Cohomology S.X₃ 0) :=
    Module.Finite.equiv (DivisorRestriction.lastCohomologyEquiv H.ideal F K 0).symm
  have h := cohomology_h0_dimension_eq (K := K) S
    (DivisorRestriction.sequence_shortExact H.ideal F) hv
  rw [(DivisorRestriction.lastCohomologyEquiv H.ideal F K 0).finrank_eq] at h
  change Module.finrank K (Cohomology ((multiTwist K m a).obj ⊗ H.ideal.sheaf) 0) +
    Module.finrank K (Cohomology (H.twist a).obj 0) =
    Module.finrank K (Cohomology (multiTwist K m a).obj 0) at h
  rw [(cohomologyBaseLinearEquivOfIso K (H.lineRestrictionKernelIso a) 0).finrank_eq] at h
  omega

def TangentNormalData.complex {a : Fin r → ℤ} (E : H.TangentNormalData a) :
    ShortComplex H.scheme.Modules := ShortComplex.mk E.f E.g E.zero

theorem tangent_normal_h0_h1_bound (a : Fin r → ℤ) :
    Module.finrank K (Cohomology (H.twist ((fun i => (d i : ℤ)) + a)).obj 0) ≤
      Module.finrank K (Cohomology ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj
        (ambientTangentTwistBundle K m a)).obj 0) +
      Module.finrank K (Cohomology (H.tangentTwistBundle a).obj 1) := by
  have : IsProper (H.scheme ↘ fieldBase K) := H.isProper
  let E := (External.tangent_normal_exists K H a).some
  let S := E.complex
  have : Module.Finite K (Cohomology S.X₁ 1) := by
    change Module.Finite K (Cohomology (H.tangentTwistBundle a).obj 1)
    exact finite_cohomology_of_isProper K _ 1
  have : Module.Finite K (Cohomology S.X₂ 0) := by
    change Module.Finite K (Cohomology
      ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientTangentTwistBundle K m a)).obj 0)
    exact finite_cohomology_of_isProper K _ 0
  have : Module.Finite K (Cohomology S.X₃ 0) := by
    change Module.Finite K (Cohomology (H.twist ((fun i => (d i : ℤ)) + a)).obj 0)
    exact finite_cohomology_of_isProper K _ 0
  exact cohomology_h0_h1_dimension_bound (K := K) S E.shortExact

end AWZ.Geometry.MultiprojectiveHypersurface

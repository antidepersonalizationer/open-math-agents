import CohomologyExactBounds

/-! Exact rank computations for the actual boundary of the long
cohomology sequence. No geometric dimensions are postulated. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K]

theorem exact_linear_dimension_eq {A B C : Type*}
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hex : LinearMap.range f = LinearMap.ker g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.finrank K A + Module.finrank K C = Module.finrank K B := by
  have h := g.finrank_range_add_finrank_ker
  rw [← hex, LinearMap.finrank_range_of_inj hf,
    LinearMap.range_eq_top.mpr hg, finrank_top] at h
  omega

theorem cohomology_h0_dimension_eq {X : Scheme.{u}} [X.Over (fieldBase K)]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Module.Finite K (Cohomology S.X₁ 0)] [Module.Finite K (Cohomology S.X₂ 0)]
    [Module.Finite K (Cohomology S.X₃ 0)]
    (h₁ : Subsingleton (Cohomology S.X₁ 1)) :
    Module.finrank K (Cohomology S.X₁ 0) + Module.finrank K (Cohomology S.X₃ 0) =
      Module.finrank K (Cohomology S.X₂ 0) := by
  have : Mono S.f := hS.mono_f
  apply exact_linear_dimension_eq
    (cohomologyMapBaseLinear K X S.f 0) (cohomologyMapBaseLinear K X S.g 0)
  · exact (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap
      hS 0).linearMap_ker_eq.symm
  · simpa only [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
      using TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_injective S.f
  · simpa only [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
      using TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_surjective hS 0 1 rfl h₁

theorem cohomology_h0_h1_dimension_bound {X : Scheme.{u}} [X.Over (fieldBase K)]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Module.Finite K (Cohomology S.X₂ 0)] [Module.Finite K (Cohomology S.X₃ 0)]
    [Module.Finite K (Cohomology S.X₁ 1)] :
    Module.finrank K (Cohomology S.X₃ 0) ≤
      Module.finrank K (Cohomology S.X₂ 0) + Module.finrank K (Cohomology S.X₁ 1) := by
  apply AWZ.exact_segment_dimension_bound
    (cohomologyMapBaseLinear K X S.g 0)
    (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδBaseLinear K X hS 0 1 rfl)
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear
    K X hS 0).linearMap_ker_eq.symm

end AWZ.Geometry

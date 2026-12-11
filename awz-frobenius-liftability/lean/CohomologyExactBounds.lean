import GeometryBott
import HypersurfaceConormal
import CohomologyFiniteness
import LinearAlgebra
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Dimension comparisons for the actual sheaf cohomology sequence.
The numerical cohomology computations are separate obligations; none is
postulated as an axiom in this file. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (fieldBase K)]

theorem cohomology_exact_segment_dimension_bound (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional K (Cohomology S.X₁ i)]
    [FiniteDimensional K (Cohomology S.X₂ i)]
    [FiniteDimensional K (Cohomology S.X₃ i)] :
    Module.finrank K (Cohomology S.X₂ i) ≤
      Module.finrank K (Cohomology S.X₁ i) + Module.finrank K (Cohomology S.X₃ i) := by
  have hex : Function.Exact (cohomologyMapBaseLinear K X S.f i)
      (cohomologyMapBaseLinear K X S.g i) := by
    simpa only [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
      using TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap hS i
  exact AWZ.exact_segment_dimension_bound _ _ hex.linearMap_ker_eq.symm

/-- If the quotient cohomology vanishes, the first cohomology map is onto.
Only finite-dimensionality of the source is needed for the dimension bound. -/
theorem cohomology_middle_rank_le_of_quotient_vanishing (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional K (Cohomology S.X₁ i)]
    [Subsingleton (Cohomology S.X₃ i)] :
    Module.finrank K (Cohomology S.X₂ i) ≤ Module.finrank K (Cohomology S.X₁ i) := by
  have hex : Function.Exact (cohomologyMapBaseLinear K X S.f i)
      (cohomologyMapBaseLinear K X S.g i) := by
    simpa only [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
      using TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap hS i
  have hs : Function.Surjective (cohomologyMapBaseLinear K X S.f i) := by
    intro y
    exact (hex y).mp (Subsingleton.elim _ _)
  exact LinearMap.finrank_le_finrank_of_surjective hs

namespace MultiprojectiveHypersurface
variable {r : ℕ} {m d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)

/-- The sheaf in the last term is precisely the Bott coefficient sheaf. -/
def twistedExteriorConormalLastIso :
    H.twistedExteriorConormalSequence.X₃ ≅ bottSheaf H.structureMap 2 H.idealLine.dual :=
  (bottSheafTensorIso H.structureMap 2 H.idealLine.dual).symm

/-- The dimension comparison from the actual exterior-square conormal sequence,
in every degree and characteristic. Finiteness has been proved geometrically. -/
theorem exterior_conormal_dimension_bound (i : ℕ) :
    Module.finrank K (Cohomology H.twistedExteriorConormalSequence.X₂ i) ≤
      Module.finrank K (Cohomology (H.scheme.relativeDifferentials K) i) +
        Module.finrank K (Cohomology (bottSheaf H.structureMap 2 H.idealLine.dual) i) := by
  have := H.twistedExteriorConormal_first_finite i
  have := H.twistedExteriorConormal_middle_finite i
  have := H.twistedExteriorConormal_last_finite i
  have hb := cohomology_exact_segment_dimension_bound (K := K)
    H.twistedExteriorConormalSequence H.twistedExteriorConormalSequence_shortExact i
  rw [H.twistedExteriorConormalSequence_first,
    (cohomologyBaseLinearEquivOfIso K H.twistedExteriorConormalLastIso i).finrank_eq] at hb
  exact hb

/-- A lower bound without natural-number subtraction ambiguity. -/
theorem exterior_conormal_cohomology_lower_bound (i : ℕ) :
    Module.finrank K (Cohomology H.twistedExteriorConormalSequence.X₂ i) -
      Module.finrank K (Cohomology (H.scheme.relativeDifferentials K) i) ≤
        Module.finrank K (Cohomology (bottSheaf H.structureMap 2 H.idealLine.dual) i) := by
  have := H.exterior_conormal_dimension_bound i
  omega

/-- Bott vanishing forces the middle term of the exterior-square conormal
sequence to have no larger first cohomology than the cotangent bundle. -/
theorem exterior_conormal_rank_le_of_bott
    (hL : (LineBundleClass.mk H.idealLine.dual).IsAmple)
    (hb : BottVanishing H.structureMap) :
    Module.finrank K (Cohomology H.twistedExteriorConormalSequence.X₂ 1) ≤
      Module.finrank K (Cohomology (H.scheme.relativeDifferentials K) 1) := by
  have : Smooth (H.scheme ↘ fieldBase K) := H.smooth
  have : IsProper (H.scheme ↘ fieldBase K) := H.isProper
  have ht := hb H.idealLine.dual hL 1 2 (by omega)
  let e := cohomologyBaseLinearEquivOfIso K H.twistedExteriorConormalLastIso 1
  have : Subsingleton (Cohomology H.twistedExteriorConormalSequence.X₃ 1) :=
    e.injective.subsingleton
  have : FiniteDimensional K (Cohomology H.twistedExteriorConormalSequence.X₁ 1) := by
    rw [H.twistedExteriorConormalSequence_first]
    exact cotangent_finite_cohomology K H.scheme 1
  exact cohomology_middle_rank_le_of_quotient_vanishing
    H.twistedExteriorConormalSequence H.twistedExteriorConormalSequence_shortExact 1

end MultiprojectiveHypersurface
end AWZ.Geometry

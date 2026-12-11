import GeometryBott
import HypersurfaceConormal
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! Finiteness of the actual cohomology groups used in the paper.
This is deduced from properness and coherence, with no admitted finiteness
assumption attached to a hypersurface. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (fieldBase K)]
  [Smooth (X ↘ fieldBase K)] [IsProper (X ↘ fieldBase K)]

omit [IsProper (X ↘ fieldBase K)] in
theorem differentialForms_finitePresentation (j : ℕ) :
    (differentialForms K (X ↘ fieldBase K) j).IsFinitePresentation := by
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj K X j]
  infer_instance

theorem bottSheaf_finite_cohomology (L : InvertibleSheaf X) (i j : ℕ) :
    Module.Finite K (Cohomology (bottSheaf (X ↘ fieldBase K) j L) i) := by
  have := differentialForms_finitePresentation K X j
  have h := finite_cohomology_of_isProper K
    (differentialForms K (X ↘ fieldBase K) j ⊗ L.obj) i
  exact Module.Finite.equiv
    (cohomologyBaseLinearEquivOfIso K (bottSheafTensorIso (X ↘ fieldBase K) j L) i).symm

theorem cotangent_finite_cohomology (i : ℕ) :
    Module.Finite K (Cohomology (X.relativeDifferentials K) i) := by
  have h : (X.relativeDifferentials K).IsFinitePresentation := by
    exact (FiniteLocallyFreeSheaf.relativeDifferentials K X).property.2
  exact finite_cohomology_of_isProper K _ i

namespace MultiprojectiveHypersurface
variable {K} {r : ℕ} {m d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)

theorem twistedExteriorConormal_first_finite (i : ℕ) :
    Module.Finite K (Cohomology H.twistedExteriorConormalSequence.X₁ i) := by
  have : Smooth (H.scheme ↘ fieldBase K) := H.smooth
  have : IsProper (H.scheme ↘ fieldBase K) := H.isProper
  rw [H.twistedExteriorConormalSequence_first]
  exact cotangent_finite_cohomology K H.scheme i

theorem twistedExteriorConormal_last_finite (i : ℕ) :
    Module.Finite K (Cohomology H.twistedExteriorConormalSequence.X₃ i) := by
  have : Smooth (H.scheme ↘ fieldBase K) := H.smooth
  have : IsProper (H.scheme ↘ fieldBase K) := H.isProper
  have : Module.Finite K (Cohomology (bottSheaf H.structureMap 2 H.idealLine.dual) i) :=
    bottSheaf_finite_cohomology K H.scheme H.idealLine.dual i 2
  exact Module.Finite.equiv
    (cohomologyBaseLinearEquivOfIso K
      (bottSheafTensorIso H.structureMap 2 H.idealLine.dual) i)

theorem twistedExteriorConormal_middle_finite (i : ℕ) :
    Module.Finite K (Cohomology H.twistedExteriorConormalSequence.X₂ i) := by
  have := H.twistedExteriorConormal_first_finite i
  have := H.twistedExteriorConormal_last_finite i
  exact finite_cohomology_X₂ K H.scheme H.twistedExteriorConormalSequence_shortExact i

end MultiprojectiveHypersurface

end AWZ.Geometry

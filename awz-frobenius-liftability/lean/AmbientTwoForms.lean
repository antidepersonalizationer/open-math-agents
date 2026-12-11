import HypersurfaceCohomology
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-! The second cohomology comparison in Lemma 3.1. The divisor line is
the actual dual of its invertible ideal, and all restriction/tensor/dual
comparisons are constructed before passing to cohomology. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)

def ambientDifferentialFormsBundle (j : ℕ) :
    FiniteLocallyFreeSheaf (multiprojectiveSpace K m) := by
  have : Smooth (multiprojectiveSpace K m ↘ fieldBase K) := multiprojective_smooth K m
  exact FiniteLocallyFreeSheaf.differentialForms K (multiprojectiveSpace K m) j

namespace MultiprojectiveHypersurface
variable {K m} {d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)

def ambientTwistedTwoFormsBundle : FiniteLocallyFreeSheaf (multiprojectiveSpace K m) :=
  ambientDifferentialFormsBundle K m 2 ⊗
    (InvertibleSheaf.toFiniteLocallyFree _).obj H.cartier.toInvertibleSheaf.dual

/-- Ω²_P(D) tensored with O_P(-D) is Ω²_P. -/
def ambientTwistedTwoFormsKernelIso :
    H.ambientTwistedTwoFormsBundle.obj ⊗ H.ideal.sheaf ≅
      (ambientDifferentialFormsBundle K m 2).obj :=
  (α_ _ _ _) ≪≫
    (Iso.refl _ ⊗ᵢ
      ((β_ H.cartier.toInvertibleSheaf.dual.obj H.cartier.toInvertibleSheaf.obj) ≪≫
        H.cartier.toInvertibleSheaf.evaluationDualIso)) ≪≫ (ρ_ _)

/-- Restriction, exterior powers, and duals commute in the middle term. -/
def ambientTwistedTwoFormsRestrictionIso :
    ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj H.ambientTwistedTwoFormsBundle).obj ≅
      H.twistedExteriorConormalSequence.X₂ :=
  asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback H.inclusion)
    (ambientDifferentialFormsBundle K m 2).obj H.cartier.toInvertibleSheaf.dual.obj) ≪≫
    (Iso.refl _ ⊗ᵢ
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible H.scheme).ι.mapIso
        (InvertibleSheaf.pullbackDualIso H.inclusion H.cartier.toInvertibleSheaf))) ≪≫
    H.twistedExteriorConormalMiddleIso.symm

/-- After ambient Bott vanishing, H¹ of the middle term is H²(Ω²_P).
The only inputs here are the two specified ambient vanishing statements. -/
def twistedMiddleCohomologyEquiv
    (h₁ : Subsingleton (Cohomology H.ambientTwistedTwoFormsBundle.obj 1))
    (h₂ : Subsingleton (Cohomology H.ambientTwistedTwoFormsBundle.obj 2)) :
    Cohomology H.twistedExteriorConormalSequence.X₂ 1 ≃ₗ[K]
      Cohomology (ambientDifferentialFormsBundle K m 2).obj 2 :=
  (cohomologyBaseLinearEquivOfIso K H.ambientTwistedTwoFormsRestrictionIso.symm 1).trans
    ((DivisorRestriction.cohomologyConnectingEquiv H.ideal H.ambientTwistedTwoFormsBundle K
      1 h₁ h₂).trans
        (cohomologyBaseLinearEquivOfIso K H.ambientTwistedTwoFormsKernelIso 2))

end MultiprojectiveHypersurface
end AWZ.Geometry

import MultiprojectiveGeometry
import SheafExteriorSquare
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic

/-! The global exterior-square conormal sequence of the actual hypersurface.
The first and last terms are identified with the ideal line tensored with
the cotangent bundle and the sheaf of differential two-forms, respectively. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}
variable (H : MultiprojectiveHypersurface K m d)

def idealLine : InvertibleSheaf H.scheme :=
  (InvertibleSheaf.pullback H.inclusion).obj H.cartier.toInvertibleSheaf

def idealLineIsoNegTwist :
    H.idealLine ≅ (InvertibleSheaf.pullback H.inclusion).obj
      (multiTwist K m (fun i => -(d i : ℤ))) :=
  (InvertibleSheaf.pullback H.inclusion).mapIso H.multidegree.some

def cotangentBundle : FiniteLocallyFreeSheaf H.scheme := by
  have : Smooth (H.scheme ↘ fieldBase K) := H.smooth
  exact FiniteLocallyFreeSheaf.relativeDifferentials K H.scheme

def exteriorConormalSequence : ShortComplex H.scheme.Modules :=
  let L := H.idealLine
  let Q := H.cotangentBundle
  let S := H.conormalSequence
  let f : L.obj ⟶ S.X₂ := S.f
  let g : S.X₂ ⟶ Q.obj := S.g
  have hz : f ≫ g = 0 := S.zero
  have hs : (ShortComplex.mk f g hz).ShortExact := H.conormalSequence_shortExact
  AWZ.SheafExteriorSquare.complex L Q hs

theorem exteriorConormalSequence_shortExact : H.exteriorConormalSequence.ShortExact :=
  AWZ.SheafExteriorSquare.complex_shortExact H.idealLine H.cotangentBundle
    H.conormalSequence_shortExact

theorem exteriorConormalSequence_first : H.exteriorConormalSequence.X₁ =
    H.idealLine.obj ⊗ H.scheme.relativeDifferentials K := rfl

theorem exteriorConormalSequence_middle : H.exteriorConormalSequence.X₂ =
    (_root_.SheafOfModules.exteriorPower H.scheme.sheaf 2).obj
      ((Scheme.Modules.pullback H.inclusion).obj
        ((multiprojectiveSpace K m).relativeDifferentials K)) := rfl

theorem exteriorConormalSequence_last : H.exteriorConormalSequence.X₃ =
    differentialForms K H.structureMap 2 := rfl

/-- The middle term is the restriction of the ambient two-forms. -/
def exteriorConormalMiddleIso : H.exteriorConormalSequence.X₂ ≅
    (Scheme.Modules.pullback H.inclusion).obj
      (differentialForms K (multiprojectiveOver K m).hom 2) :=
  (asIso ((Scheme.Modules.pullbackExteriorPowerComparison H.inclusion 2).app
    ((multiprojectiveSpace K m).relativeDifferentials K))).symm

/-- The exterior-square conormal sequence after tensoring by the divisor line. -/
def twistedExteriorConormalSequence : ShortComplex H.scheme.Modules :=
  AWZ.SheafExteriorSquare.twistedComplex H.idealLine H.cotangentBundle
    H.conormalSequence_shortExact

theorem twistedExteriorConormalSequence_shortExact :
    H.twistedExteriorConormalSequence.ShortExact :=
  AWZ.SheafExteriorSquare.twistedComplex_shortExact H.idealLine H.cotangentBundle
    H.conormalSequence_shortExact

theorem twistedExteriorConormalSequence_first :
    H.twistedExteriorConormalSequence.X₁ = H.scheme.relativeDifferentials K := rfl

def twistedExteriorConormalMiddleIso : H.twistedExteriorConormalSequence.X₂ ≅
    (Scheme.Modules.pullback H.inclusion).obj
      (differentialForms K (multiprojectiveOver K m).hom 2) ⊗ H.idealLine.dual.obj :=
  H.exteriorConormalMiddleIso ⊗ᵢ Iso.refl H.idealLine.dual.obj

theorem twistedExteriorConormalSequence_last : H.twistedExteriorConormalSequence.X₃ =
    differentialForms K H.structureMap 2 ⊗ H.idealLine.dual.obj := rfl

end AWZ.Geometry.MultiprojectiveHypersurface

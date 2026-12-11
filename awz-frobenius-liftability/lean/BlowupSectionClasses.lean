import PointBlowups
import BlowupCanonicalArithmetic
import GeometryBott
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic

/-! Actual section conditions on line-bundle classes of the standard
point blowup, for the geometric-to-polynomial comparison. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def HasNonzeroSectionClass {X : Scheme.{u}} (c : LineBundleClass X) : Prop :=
  ∃ L : InvertibleSheaf X, LineBundleClass.mk L = c ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0

def divisorNormalClass {X : Scheme.{u}} (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier) :
    LineBundleClass J.subscheme :=
  LineBundleClass.mk ((InvertibleSheaf.pullback J.subschemeι).obj hJ.toInvertibleSheaf.dual)

def standardBlowupHyperplaneClass (d : ℕ) : LineBundleClass (standardPointBlowup K d) :=
  LineBundleClass.mk ((InvertibleSheaf.pullback
    (pointUnionIdeal K d (standardProjectiveFrame K d)).blowupToBase).obj (projectiveTwist K d 1))

def standardExceptionalIdeal (d : ℕ) (i : Option (Fin (d + 1))) :
    (standardPointBlowup K d).IdealSheafData :=
  (projectivePointIdeal K d (standardProjectiveFrame K d i)).comap
    (pointUnionIdeal K d (standardProjectiveFrame K d)).blowupToBase

def standardExceptionalClass (d : ℕ) (i : Option (Fin (d + 1)))
    (h : (standardExceptionalIdeal K d i).IsEffectiveCartier) :
    LineBundleClass (standardPointBlowup K d) := LineBundleClass.mk h.toInvertibleSheaf

def standardBlowupPolynomialClass (d D : ℕ)
    (h : ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier)
    (m : Option (Fin (d + 1)) → ℕ) : LineBundleClass (standardPointBlowup K d) :=
  standardBlowupHyperplaneClass K d ^ (D : ℤ) *
    ∏ i, standardExceptionalClass K d i (h i) ^ (m i : ℤ)

def standardBlowupCanonicalBundle (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d (standardPointBlowupStructureMap K d)] :
    InvertibleSheaf (standardPointBlowup K d) := by
  letI : (standardPointBlowup K d).Over (fieldBase K) := ⟨standardPointBlowupStructureMap K d⟩
  have : SmoothOfRelativeDimension d (standardPointBlowup K d ↘ fieldBase K) := hSmooth
  exact (standardPointBlowup K d).canonicalBundle K d

end AWZ.Geometry

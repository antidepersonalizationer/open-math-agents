import PaperLibProjectiveBundle
import ProjectiveCohomology
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! Actual projective families cut out by one fiber-linear equation.
This file only constructs objects; it assumes no smoothness, generation,
splitting, toricity or classification result. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def p1FreeBundle (n : ℕ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  ⨁ (fun _ : Fin (n + 1) => (InvertibleSheaf.toFiniteLocallyFree _).obj
    (InvertibleSheaf.trivial (projectiveSpace K 1)))

def p1LineBundle (a : ℤ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveTwist K 1 a)

abbrev P1LinearMap (n : ℕ) (a : ℤ) := p1FreeBundle K n ⟶ p1LineBundle K a

def coefficientDualMap {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :=
  FiniteLocallyFreeSheaf.dualFunctor.map φ.op

def linearFamilyQuotient {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :
    QuasicoherentSheaf (projectiveSpace K 1) :=
  cokernel ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace K 1)).map
    (coefficientDualMap K φ))

def linearFamilyScheme {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) : Scheme.{u} :=
  (projectiveSpace K 1).projectiveBundle (linearFamilyQuotient K φ)

def linearFamilyStructureMap {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :
    linearFamilyScheme K φ ⟶ fieldBase K :=
  (projectiveSpace K 1).projectiveBundleToBase (linearFamilyQuotient K φ) ≫
    (projectiveSpaceOver K 1).hom

/-- An actual affine coordinate and a frame of O(a) on an open of P¹. -/
structure P1LineChart (a : ℤ) where
  openSet : (projectiveSpace K 1).Opens
  affine : IsAffineOpen openSet
  coordinate : Γ(projectiveSpace K 1, openSet) ≃+* Polynomial K
  overBase : ∀ c : K, coordinate
    (((projectiveSpace K 1).baseRingToStructurePresheaf K).app (Opposite.op openSet) c) = Polynomial.C c
  frame : Module.Basis (Fin 1) Γ(projectiveSpace K 1, openSet)
    Γ((projectiveTwist K 1 a).obj, openSet)

structure P1LineAtlas (a : ℤ) where
  first : P1LineChart K a
  second : P1LineChart K a
  cover : first.openSet ⊔ second.openSet = ⊤

def coefficientSection {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) (i : Fin (n + 1)) :
    _root_.SheafOfModules.unit (projectiveSpace K 1).ringCatSheaf ⟶ (projectiveTwist K 1 a).obj :=
  (InvertibleSheaf.trivialObjIsoUnit (projectiveSpace K 1)).inv ≫
    (biproduct.ι (fun _ : Fin (n + 1) => (InvertibleSheaf.toFiniteLocallyFree _).obj
      (InvertibleSheaf.trivial (projectiveSpace K 1))) i).hom ≫ φ.hom

def coefficientOnChart {n : ℕ} {a : ℤ} (C : P1LineChart K a)
    (φ : P1LinearMap K n a) (i : Fin (n + 1)) : Polynomial K :=
  C.coordinate (C.frame.repr (((Scheme.Modules.sectionsFunctor C.openSet).map
    (coefficientSection K φ i)) (1 : Γ(projectiveSpace K 1, C.openSet))) 0)

end AWZ.Geometry

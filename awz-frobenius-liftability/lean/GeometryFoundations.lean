import WittBase
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Limits

/-! Actual schemes, Witt liftings and Frobenius splittings.
The predicates in this file are defined by morphisms and structure-sheaf
sections, not by the numerical classification that the paper aims to prove. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AWZ
namespace Geometry

universe u

/-- Absolute Frobenius described on all sections of the actual structure sheaf. -/
structure IsAbsoluteFrobenius (p : ℕ) {X : Scheme.{u}} (f : X ⟶ X) : Prop where
  onPoints : ∀ x : X, f x = x
  onSections : ∀ (U : X.Opens) (s : Γ(X, U)),
    f.appLE U U (fun x hx => by
      change f x ∈ U
      rw [onPoints x]
      exact hx) s = s ^ p

variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p]

abbrev fieldBase : Scheme.{u} := Spec (CommRingCat.of K)
abbrev wittBase : Scheme.{u} := Spec (CommRingCat.of (WittBase.W2 p K))

def baseReduction : fieldBase K ⟶ wittBase p K :=
  Spec.map (CommRingCat.ofHom (WittBase.reduction (p := p) (R := K)))

def baseFrobenius : wittBase p K ⟶ wittBase p K :=
  Spec.map (CommRingCat.ofHom (WittBase.frobenius (p := p) (K := K)))

/-- A flat W_2(K)-lifting, with its special-fiber identification expressed
as a genuine pullback square of schemes. -/
structure FlatWittLift (X : Scheme.{u}) (s : X ⟶ fieldBase K) where
  model : Scheme.{u}
  structureMap : model ⟶ wittBase p K
  flat : AlgebraicGeometry.Flat structureMap
  specialFiber : X ⟶ model
  fiberSquare : IsPullback specialFiber s structureMap (baseReduction p K)

/-- A semilinear Frobenius endomorphism on an actual flat Witt lifting. -/
structure GlobalFrobeniusLift (X : Scheme.{u}) (s : X ⟶ fieldBase K)
    extends FlatWittLift p K X s where
  frobeniusLift : model ⟶ model
  overWittFrobenius : frobeniusLift ≫ structureMap = structureMap ≫ baseFrobenius p K
  specialFrobenius : X ⟶ X
  absoluteFrobenius : IsAbsoluteFrobenius p specialFrobenius
  reductionCommutes : specialFiber ≫ frobeniusLift = specialFrobenius ≫ specialFiber

def GloballyFLiftable (X : Scheme.{u}) (s : X ⟶ fieldBase K) : Prop :=
  Nonempty (GlobalFrobeniusLift p K X s)

variable {p K}

/-- A morphism of flat liftings lying over a given morphism of special fibers. -/
structure FlatWittLift.Hom {X Y : Scheme.{u}}
    {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K} (f : X ⟶ Y)
    (A : FlatWittLift p K X sX) (B : FlatWittLift p K Y sY) where
  toHom : A.model ⟶ B.model
  overBase : toHom ≫ B.structureMap = A.structureMap
  overSpecialFiber : A.specialFiber ≫ toHom = f ≫ B.specialFiber

/-- Comparison of liftings, including the special-fiber identification. -/
structure FlatWittLift.Isom {X : Scheme.{u}} {s : X ⟶ fieldBase K}
    (A B : FlatWittLift p K X s) where
  iso : A.model ≅ B.model
  overBase : iso.hom ≫ B.structureMap = A.structureMap
  overSpecialFiber : A.specialFiber ≫ iso.hom = B.specialFiber

/-- An O_X-linear retraction of absolute Frobenius, expressed directly on
the actual structure sheaf. Naturality is required on every open inclusion. -/
structure FrobeniusSplitting (p : ℕ) (X : Scheme.{u}) where
  sections : ∀ U : X.Opens, Γ(X, U) →+ Γ(X, U)
  retract : ∀ (U : X.Opens) (r : Γ(X, U)), sections U (r ^ p) = r
  semilinear : ∀ (U : X.Opens) (r t : Γ(X, U)),
    sections U (r ^ p * t) = r * sections U t
  naturality : ∀ (U V : X.Opens) (h : V ≤ U) (r : Γ(X, U)),
    sections V (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE h).op (sections U r)

/-- The compatibility square defining morphisms of Frobenius-split schemes. -/
def SplittingCompatible {X Y : Scheme.{u}} (f : X ⟶ Y)
    (σX : FrobeniusSplitting p X) (σY : FrobeniusSplitting p Y) : Prop :=
  ∀ (U : Y.Opens) (r : Γ(Y, U)),
    f.app U (σY.sections U r) = σX.sections (f ⁻¹ᵁ U) (f.app U r)

end Geometry
end AWZ

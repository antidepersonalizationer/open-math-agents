import GeometryTransport
import Mathlib.AlgebraicGeometry.Properties

/-! The only admissions here are the explicitly cited external results used
in Section 2. None asserts asymmetric extension or small-modification
invariance; those must be proved from these inputs. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p]
  [hPerfect : PerfectRing K p]

/-- Codimension at least two, expressed by the dimensions of the actual
local rings at points omitted by an open immersion. -/
def ComplementCodimensionAtLeastTwo {U Y : Scheme.{u}} (j : U ⟶ Y) : Prop :=
  ∀ y : Y, y ∉ Set.range j → (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)

/-- The object, morphism, and comparison parts of the external canonical
Witt-lifting construction. All fields refer to actual schemes and liftings. -/
structure CanonicalLiftingData where
  lift : ∀ (X : Scheme.{u}) (s : X ⟶ fieldBase K), FrobeniusSplitting p X →
    FlatWittLift p K X s
  map : ∀ {X Y : Scheme.{u}} {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K}
    (f : X ⟶ Y), f ≫ sY = sX → ∀ (σX : FrobeniusSplitting p X)
    (σY : FrobeniusSplitting p Y), SplittingCompatible f σX σY →
    FlatWittLift.Hom f (lift X sX σX) (lift Y sY σY)
  comparison : ∀ {X : Scheme.{u}} {s : X ⟶ fieldBase K}
    (σ : FrobeniusSplitting p X) (A : GlobalFrobeniusLift p K X s),
    FlatWittLift.Isom (lift X s σ) A.toFlatWittLift

namespace External

include hPerfect

/-- EXTERNAL: Zdanowicz, IMRN 2018, Theorem 3.6; Achinger--Witaszek--Zdanowicz,
Frobenius liftability of algebraic varieties II (arXiv:2102.02788),
Theorems 2.4 and 2.7. The comparison is for the SAME canonical lifting
construction as the functor, not for an arbitrary choice of flat lifting. -/
theorem canonicalLiftingData_exists : Nonempty (CanonicalLiftingData p K) := by
  sorry

/-- EXTERNAL: AWZ II, Proposition 2.2(b), induced splitting for a smooth
scheme with a global Frobenius lifting. -/
theorem splitting_of_frobenius_lift {X : Scheme.{u}} {s : X ⟶ fieldBase K}
    [Smooth s] (A : GlobalFrobeniusLift p K X s) : Nonempty (FrobeniusSplitting p X) := by
  sorry

omit hPerfect in
/-- EXTERNAL: algebraic Hartogs, Stacks Project Tag 0AY6 (and Tag 0E9I),
specialized to the structure sheaf of a smooth finite-type scheme over a
field. Restriction is an isomorphism on EVERY open, not just globally. -/
theorem hartogs_sections {U Y : Scheme.{u}} (sY : Y ⟶ fieldBase K)
    [Smooth sY] [CompactSpace Y] (j : U ⟶ Y) [IsOpenImmersion j]
    (hcodim : ComplementCodimensionAtLeastTwo j) :
    ∀ V : Y.Opens, IsIso (j.app V) := by
  sorry

/-- EXTERNAL: AWZ II, Theorem 2.10(a.iii), specialized to a smooth target
of finite type. Its open subscheme is smooth and hence S_2. The target flat
lifting and a lifting of the open immersion are REQUIRED inputs. -/
theorem frobenius_extension_given_target {U Y : Scheme.{u}}
    (sY : Y ⟶ fieldBase K) [Smooth sY] [CompactSpace Y]
    (j : U ⟶ Y) [IsOpenImmersion j]
    (hcodim : ComplementCodimensionAtLeastTwo j)
    (A : GlobalFrobeniusLift p K U (j ≫ sY)) (B : FlatWittLift p K Y sY)
    (f : FlatWittLift.Hom j A.toFlatWittLift B) :
    Nonempty (GlobalFrobeniusLift p K Y sY) := by
  sorry

end External
end AWZ.Geometry

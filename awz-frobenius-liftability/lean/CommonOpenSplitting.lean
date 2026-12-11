import AsymmetricExtension
import OpenSplittingRestriction

/-! The splitting part of the codimension-two comparison, constructed
from actual section retractions, independently of Frobenius liftings. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable {p : ℕ} {K : Type u} [Field K]

theorem splitting_codimension_two_extension
    {U X Y : Scheme.{u}} (sY : Y ⟶ fieldBase K) [Smooth sY] [CompactSpace Y]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (hcodim : ComplementCodimensionAtLeastTwo j)
    (hX : Nonempty (FrobeniusSplitting p X)) : Nonempty (FrobeniusSplitting p Y) := by
  obtain ⟨σ⟩ := hX
  exact ⟨extendSplitting j (External.hartogs_sections K sY j hcodim) (σ.restrictOpen i)⟩

theorem small_modification_splitting_invariance
    {U X Y : Scheme.{u}} (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K)
    [Smooth sX] [Smooth sY] [CompactSpace X] [CompactSpace Y]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (hX : ComplementCodimensionAtLeastTwo i) (hY : ComplementCodimensionAtLeastTwo j) :
    Nonempty (FrobeniusSplitting p X) ↔ Nonempty (FrobeniusSplitting p Y) := by
  constructor
  · exact splitting_codimension_two_extension sY i j hY
  · exact splitting_codimension_two_extension sX j i hX

end AWZ.Geometry

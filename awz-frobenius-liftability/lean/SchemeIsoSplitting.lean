import SchemeSplittingExtension

/-! Transport of actual structure-sheaf splittings across an isomorphism. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable {p : ℕ} {X Y : Scheme.{u}}

def FrobeniusSplitting.transport (e : X ≅ Y) (σ : FrobeniusSplitting p X) :
    FrobeniusSplitting p Y :=
  extendSplitting e.hom (fun _ => inferInstance) σ

theorem nonempty_frobeniusSplitting_iso (e : X ≅ Y) :
    Nonempty (FrobeniusSplitting p X) ↔ Nonempty (FrobeniusSplitting p Y) := by
  constructor
  · rintro ⟨σ⟩
    exact ⟨σ.transport e⟩
  · rintro ⟨σ⟩
    exact ⟨σ.transport e.symm⟩

end AWZ.Geometry

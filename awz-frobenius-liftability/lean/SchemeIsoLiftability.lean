import OpenLiftRestriction

/-! Transport on the special fiber, using the already checked open
restriction construction. No isomorphism-invariance axiom is needed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem globallyFLiftable_iso {X Y : Scheme.{u}}
    (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K)
    (e : X ≅ Y) (he : e.hom ≫ sY = sX) :
    GloballyFLiftable p K X sX ↔ GloballyFLiftable p K Y sY := by
  have heInv : e.inv ≫ sX = sY := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  constructor
  · rintro ⟨A⟩
    have h := A.restrict e.inv
    exact ⟨heInv ▸ h⟩
  · rintro ⟨A⟩
    have h := A.restrict e.hom
    exact ⟨he ▸ h⟩

end AWZ.Geometry

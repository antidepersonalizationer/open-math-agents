import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ResidueField

/-! A small adapter for testing an actual closed locus at a residue point. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u

theorem preimmersion_residueFieldMap_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro r
  obtain ⟨a, rfl⟩ := X.residue_surjective x r
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
  refine ⟨Y.residue (f x) b, ?_⟩
  have h := congrArg (fun g : Y.presheaf.stalk (f x) ⟶ X.residueField x => g b)
    (Scheme.residue_residueFieldMap f x)
  simpa only [CommRingCat.comp_apply, hb] using h

theorem residue_point_factors_of_mem_closed_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (y : Y) (hy : y ∈ Set.range f) :
    ∃ g : Spec (Y.residueField y) ⟶ X, g ≫ f = Y.fromSpecResidueField y := by
  obtain ⟨x, rfl⟩ := hy
  haveI := preimmersion_residueFieldMap_isIso f x
  refine ⟨Spec.map (inv (f.residueFieldMap x)) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField x,
    ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

end AWZ.Geometry

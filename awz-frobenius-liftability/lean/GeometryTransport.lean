import GeometryFoundations

/-! Transport of actual Witt liftings and their morphisms.
These constructions retain the structure map and the identification of the
special fiber; an isomorphism of abstract schemes alone is not sufficient. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable {p : ℕ} {K : Type u} [Field K] [Fact p.Prime] [CharP K p]
variable {X Y Z : Scheme.{u}}
  {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K} {sZ : Z ⟶ fieldBase K}

def FlatWittLift.Hom.id (A : FlatWittLift p K X sX) : Hom (𝟙 X) A A where
  toHom := 𝟙 A.model
  overBase := Category.id_comp _
  overSpecialFiber := by simp

def FlatWittLift.Hom.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {A : FlatWittLift p K X sX} {B : FlatWittLift p K Y sY}
    {C : FlatWittLift p K Z sZ} (a : Hom f A B) (b : Hom g B C) :
    Hom (f ≫ g) A C where
  toHom := a.toHom ≫ b.toHom
  overBase := by rw [Category.assoc, b.overBase, a.overBase]
  overSpecialFiber := by
    rw [← Category.assoc, a.overSpecialFiber, Category.assoc,
      b.overSpecialFiber, Category.assoc]

omit [CharP K p] in
theorem FlatWittLift.Isom.inv_overBase {A B : FlatWittLift p K X sX}
    (e : A.Isom B) : e.iso.inv ≫ A.structureMap = B.structureMap := by
  rw [← e.overBase, ← Category.assoc, e.iso.inv_hom_id, Category.id_comp]

omit [CharP K p] in
theorem FlatWittLift.Isom.inv_overSpecialFiber {A B : FlatWittLift p K X sX}
    (e : A.Isom B) : B.specialFiber ≫ e.iso.inv = A.specialFiber := by
  rw [← e.overSpecialFiber, Category.assoc, e.iso.hom_inv_id, Category.comp_id]

def FlatWittLift.Isom.symm {A B : FlatWittLift p K X sX}
    (e : A.Isom B) : B.Isom A where
  iso := e.iso.symm
  overBase := e.inv_overBase
  overSpecialFiber := e.inv_overSpecialFiber

/-- Conjugate the lifted endomorphism while keeping the same special fiber. -/
def GlobalFrobeniusLift.transport (A : GlobalFrobeniusLift p K X sX)
    (B : FlatWittLift p K X sX) (e : A.toFlatWittLift.Isom B) :
    GlobalFrobeniusLift p K X sX where
  toFlatWittLift := B
  frobeniusLift := e.iso.inv ≫ A.frobeniusLift ≫ e.iso.hom
  overWittFrobenius := by
    rw [Category.assoc, Category.assoc, e.overBase, A.overWittFrobenius,
      ← Category.assoc, e.inv_overBase]
  specialFrobenius := A.specialFrobenius
  absoluteFrobenius := A.absoluteFrobenius
  reductionCommutes := by
    rw [← Category.assoc, e.inv_overSpecialFiber, ← Category.assoc,
      A.reductionCommutes, Category.assoc, e.overSpecialFiber]

/-- Precompose a morphism of flat liftings with a comparison isomorphism. -/
def FlatWittLift.Hom.precomposeIsom {f : X ⟶ Y}
    {A A' : FlatWittLift p K X sX} {B : FlatWittLift p K Y sY}
    (a : Hom f A B) (e : A'.Isom A) : Hom f A' B where
  toHom := e.iso.hom ≫ a.toHom
  overBase := by rw [Category.assoc, a.overBase, e.overBase]
  overSpecialFiber := by
    rw [← Category.assoc, e.overSpecialFiber, a.overSpecialFiber]

end AWZ.Geometry

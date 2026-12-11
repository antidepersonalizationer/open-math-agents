import GeometryFoundations
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-! Bott vanishing stated with the actual sheaves of relative differential
forms, ample invertible sheaves, and Zariski sheaf cohomology. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- The coefficient sheaf Ω^j_(X/K) ⊗ L appearing in Bott vanishing. -/
def bottSheaf (s : X ⟶ fieldBase K) (j : ℕ) (L : InvertibleSheaf X) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf (differentialForms K s j) L.obj

/-- Compatibility between the explicit sheaf tensor product and the monoidal one. -/
def bottSheafTensorIso (s : X ⟶ fieldBase K) (j : ℕ) (L : InvertibleSheaf X) :
    bottSheaf s j L ≅ differentialForms K s j ⊗ L.obj :=
  TauCeti.SheafOfModules.tensorProductIso X.sheaf (differentialForms K s j) L.obj ≪≫
    ((differentialForms K s j).tensorUnderlyingIso L.obj).symm

/-- Vanishing in every positive cohomological degree, for every ample line bundle. -/
def BottVanishing (s : X ⟶ fieldBase K) : Prop :=
  ∀ (L : InvertibleSheaf X), (LineBundleClass.mk L).IsAmple →
    ∀ (i j : ℕ), 0 < i →
      Subsingleton (Scheme.Modules.Cohomology (bottSheaf s j L) i)

/-- A nonzero positive-degree cohomology group is an obstruction to Bott vanishing. -/
theorem not_bottVanishing_of_nontrivial (s : X ⟶ fieldBase K)
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple)
    (i j : ℕ) (hi : 0 < i)
    [Nontrivial (Scheme.Modules.Cohomology (bottSheaf s j L) i)] :
    ¬ BottVanishing s := by
  intro h
  have := h L hL i j hi
  exact not_subsingleton (Scheme.Modules.Cohomology (bottSheaf s j L) i) inferInstance

end AWZ.Geometry

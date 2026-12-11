import GeometryFoundations
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.CategoryTheory.Monoidal.Mod

/-! A toric variety is a normal scheme with an action of an actual split
torus and an equivariant dense open embedding of that torus. No numerical
classification criterion occurs in this definition. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

structure ToricStructure (s : X ⟶ fieldBase K) where
  normal : IsNormalScheme X
  integral : IsIntegral X
  separated : IsSeparated s
  locallyFiniteType : LocallyOfFiniteType s
  compact : CompactSpace X
  torus : Grp (Over (fieldBase K))
  split : TauCeti.GroupScheme.IsSplitTorus torus
  action : ModObj torus.X (Over.mk s)
  embedding : torus.X ⟶ Over.mk s
  openImmersion : IsOpenImmersion embedding.left
  dense : DenseRange embedding.left
  equivariant : letI := action
    letI : ModObj torus.X torus.X := ModObj.regular torus.X
    IsModHom torus.X embedding

def IsToric (s : X ⟶ fieldBase K) : Prop := Nonempty (ToricStructure s)

end AWZ.Geometry

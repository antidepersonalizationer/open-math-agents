import CommonOpenSplitting

/-! A common open with codimension-two complements. This stores only
actual schemes, open immersions and codimension statements. Existence
of such a comparison is a separate geometric theorem. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

structure CommonOpenComparison (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K) where
  common : Scheme.{u}
  left : common ⟶ X
  right : common ⟶ Y
  left_open : IsOpenImmersion left
  right_open : IsOpenImmersion right
  overBase : left ≫ sX = right ≫ sY
  left_codim : ComplementCodimensionAtLeastTwo left
  right_codim : ComplementCodimensionAtLeastTwo right

attribute [instance] CommonOpenComparison.left_open CommonOpenComparison.right_open

theorem CommonOpenComparison.splitting_iff {p : ℕ}
    {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K}
    [Smooth sX] [Smooth sY] [CompactSpace X] [CompactSpace Y]
    (C : CommonOpenComparison sX sY) :
    Nonempty (FrobeniusSplitting p X) ↔ Nonempty (FrobeniusSplitting p Y) :=
  small_modification_splitting_invariance sX sY C.left C.right C.left_codim C.right_codim

theorem CommonOpenComparison.liftability_iff {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K}
    [Smooth sX] [Smooth sY] [CompactSpace X] [CompactSpace Y]
    (C : CommonOpenComparison sX sY) :
    GloballyFLiftable p K X sX ↔ GloballyFLiftable p K Y sY :=
  small_modification_invariance sX sY C.left C.right C.overBase C.left_codim C.right_codim

end AWZ.Geometry

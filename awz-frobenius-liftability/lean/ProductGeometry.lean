import MultiprojectiveGeometry
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import CohomologyFiniteness

/-! Products and Hodge numbers of actual schemes and line bundles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def productOver (A B : Over (fieldBase K)) : Over (fieldBase K) :=
  Over.mk (pullback.snd A.hom B.hom ≫ B.hom)

def productLine (A B : Over (fieldBase K))
    (L : InvertibleSheaf A.left) (M : InvertibleSheaf B.left) :
    InvertibleSheaf (productOver K A B).left :=
  ((InvertibleSheaf.pullback (pullback.fst A.hom B.hom)).obj L).tensorProduct
    ((InvertibleSheaf.pullback (pullback.snd A.hom B.hom)).obj M)

/-- Actual dimensions of actual Zariski cohomology, with the ground-field
action fixed by the explicitly supplied structure morphism. -/
def hodgeNumber (A : Over (fieldBase K)) (L : InvertibleSheaf A.left) (p q : ℕ) : ℕ :=
  letI : A.left.Over (fieldBase K) := ⟨A.hom⟩
  Module.finrank K (Cohomology (bottSheaf A.hom p L) q)

/-- The finite set of allocations of a total degree over the factors. -/
abbrev DegreeAllocation (r d : ℕ) :=
  {e : Fin r → Fin (d + 1) // ∑ i, (e i : ℕ) = d}

noncomputable instance degreeAllocation_fintype (r d : ℕ) : Fintype (DegreeAllocation r d) :=
  Fintype.ofFinite _

instance productOver_smooth (A B : Over (fieldBase K)) [Smooth A.hom] [Smooth B.hom] :
    Smooth (productOver K A B).hom := by
  change Smooth (pullback.snd A.hom B.hom ≫ B.hom)
  infer_instance

instance productOver_proper (A B : Over (fieldBase K)) [IsProper A.hom] [IsProper B.hom] :
    IsProper (productOver K A B).hom := by
  change IsProper (pullback.snd A.hom B.hom ≫ B.hom)
  infer_instance

/-- Changing a line bundle by an isomorphism changes no Hodge number. -/
theorem hodgeNumber_congr (A : Over (fieldBase K))
    {L M : InvertibleSheaf A.left} (e : L.obj ≅ M.obj) (p q : ℕ) :
    hodgeNumber K A L p q = hodgeNumber K A M p q := by
  letI : A.left.Over (fieldBase K) := ⟨A.hom⟩
  let e' : bottSheaf A.hom p L ≅ bottSheaf A.hom p M :=
    bottSheafTensorIso A.hom p L ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫
      (bottSheafTensorIso A.hom p M).symm
  exact (cohomologyBaseLinearEquivOfIso K e' q).finrank_eq

theorem hodgeNumber_zero_iff (A : Over (fieldBase K))
    [Smooth A.hom] [IsProper A.hom] (L : InvertibleSheaf A.left) (p q : ℕ) :
    hodgeNumber K A L p q = 0 ↔
      Subsingleton (Cohomology (bottSheaf A.hom p L) q) := by
  letI : A.left.Over (fieldBase K) := ⟨A.hom⟩
  have : Smooth (A.left ↘ fieldBase K) := inferInstanceAs (Smooth A.hom)
  have : IsProper (A.left ↘ fieldBase K) := inferInstanceAs (IsProper A.hom)
  have : Module.Finite K (Cohomology (bottSheaf A.hom p L) q) :=
    bottSheaf_finite_cohomology K A.left L q p
  exact Module.finrank_zero_iff

end AWZ.Geometry

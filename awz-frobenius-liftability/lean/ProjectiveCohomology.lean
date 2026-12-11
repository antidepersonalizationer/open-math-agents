import ExternalProjectiveCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-! The factorwise calculations used in the manuscript, from the cited
Euler sequence and the checked line-bundle cohomology in Tau Ceti. -/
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

instance projective_over_field (n : ℕ) : (projectiveSpace K n).Over (fieldBase K) :=
  ⟨(projectiveSpaceOver K n).hom⟩

instance projective_smooth (n : ℕ) : Smooth (projectiveSpaceOver K n).hom := by
  change Smooth (TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K))
  exact SmoothOfRelativeDimension.smooth n _

instance projective_proper (n : ℕ) : IsProper (projectiveSpaceOver K n).hom :=
  inferInstanceAs (IsProper (TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K)))

def projectiveTwistZeroIsoTrivial (n : ℕ) :
    (projectiveTwist K n 0).obj ≅ (InvertibleSheaf.trivial (projectiveSpace K n)).obj :=
  (Proj.unitIsoTwistingSheafZero
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))).symm ≪≫
      (InvertibleSheaf.trivialObjIsoUnit _).symm

def bottSheafZeroIso {X : Scheme.{u}} (s : X ⟶ fieldBase K)
    (L : InvertibleSheaf X) : bottSheaf s 0 L ≅ L.obj :=
  bottSheafTensorIso s 0 L ≪≫
    (differentialFormsZeroIso K s ⊗ᵢ Iso.refl L.obj) ≪≫ (λ_ L.obj)

theorem projective_hodge_zero_twist (n : ℕ) (hn : 1 ≤ n) (p q : ℕ) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n 0) p q =
      if p = q ∧ p ≤ n then 1 else 0 := by
  rw [hodgeNumber_congr K _ (projectiveTwistZeroIsoTrivial K n)]
  exact External.projective_hodge K n hn p q

theorem line_cohomology_below_dim_negative (n : ℕ) (hn : 1 ≤ n)
    (a : ℤ) (ha : a < 0) (q : ℕ) (hq : q < n) :
    Subsingleton (Cohomology (projectiveTwist K n a).obj q) := by
  letI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  change Subsingleton (Cohomology (Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) a) q)
  rcases q with _ | q
  · exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      ha (Pi.basisFun K (Fin (n + 1)))
  · exact (Pi.basisFun K (Fin (n + 1))).subsingleton_cohomology_twistingSheaf_of_lt_card
      a (by omega) (by simp only [Fintype.card_fin]; omega)

theorem line_cohomology_small_negative (n : ℕ) (hn : 1 ≤ n)
    (a : ℤ) (ha : -(n : ℤ) ≤ a) (ha' : a < 0) (q : ℕ) :
    Subsingleton (Cohomology (projectiveTwist K n a).obj q) := by
  rcases q with _ | q
  · exact line_cohomology_below_dim_negative K n hn a ha' 0 (by omega)
  · exact (Pi.basisFun K (Fin (n + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simp only [Fintype.card_fin]; omega) (by omega)

theorem negative_cotangent_cohomology_below_dim (n : ℕ) (hn : 1 ≤ n)
    (a : ℤ) (ha : a < 0) (q : ℕ) (hq : q < n) :
    Subsingleton (Cohomology
      (bottSheaf (projectiveSpaceOver K n).hom 1 (projectiveTwist K n a)) q) := by
  let E := (External.projective_euler_exists K n a).some
  let S := ShortComplex.mk E.f E.g E.zero
  have middle_vanishing (j : ℕ) (hj : j < n) : Subsingleton (Cohomology S.X₂ j) := by
    letI : ∀ _ : Fin (n + 1), Subsingleton
        (Cohomology (projectiveTwist K n (a - 1)).obj j) :=
      fun _ => line_cohomology_below_dim_negative K n hn (a - 1) (by omega) j hj
    exact (cohomologyBiproductLinearEquiv K
      (fun _ : Fin (n + 1) => (projectiveTwist K n (a - 1)).obj) j).injective.subsingleton
  rcases q with _ | q
  · have := middle_vanishing 0 (by omega)
    have : Mono E.f := E.shortExact.mono_f
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_injective E.f).subsingleton
  · exact TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁ E.shortExact
      q (q + 1) rfl (line_cohomology_below_dim_negative K n hn a ha q (by omega))
        (middle_vanishing (q + 1) hq)

theorem negative_twisted_hodge_zero (n : ℕ) (hn : 1 ≤ n)
    (a : ℤ) (ha : a < 0) (p : ℕ) (hp : p ≤ 1) (q : ℕ) (hq : q < n) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n a) p q = 0 := by
  apply (hodgeNumber_zero_iff K _ _ p q).mpr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
  · have := line_cohomology_below_dim_negative K n hn a ha q hq
    exact (cohomologyBaseLinearEquivOfIso K
      (bottSheafZeroIso K (projectiveSpaceOver K n).hom (projectiveTwist K n a)) q).injective.subsingleton
  · exact negative_cotangent_cohomology_below_dim K n hn a ha q hq

end AWZ.Geometry

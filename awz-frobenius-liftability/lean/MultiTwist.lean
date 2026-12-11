import ProjectiveCohomology
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! Tensor, dual, and zero comparisons for the actual multidegree line
bundles. The equalities of isomorphism classes are proved before extracting
actual sheaf isomorphisms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

theorem tensorFold_class {X : Scheme.{u}} (ls : List (InvertibleSheaf X)) :
    LineBundleClass.mk (ls.foldr InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial X)) =
      (ls.map LineBundleClass.mk).prod := by
  induction ls with
  | nil => exact LineBundleClass.mk_trivial
  | cons L ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, LineBundleClass.mk_tensorProduct, ih]

theorem projectiveTwist_class (n : ℕ) (a : ℤ) :
    LineBundleClass.mk (projectiveTwist K n a) =
      LineBundleClass.mk (projectiveTwist K n 1) ^ a :=
  TauCeti.SymmetricAlgebra.lineBundleClass_twistingSheaf_eq_zpow K (Fin (n + 1) → K) a

theorem multiTwist_class {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    LineBundleClass.mk (multiTwist K m a) =
      ∏ i, LineBundleClass.pullback (multiprojectiveProjection K m i)
        (LineBundleClass.mk (projectiveTwist K (m i) 1)) ^ a i := by
  unfold multiTwist
  rw [tensorFold_class, List.map_ofFn, Fin.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  rw [← LineBundleClass.pullback_mk, projectiveTwist_class]
  exact map_zpow (LineBundleClass.pullbackHom (multiprojectiveProjection K m i)) _ _

theorem multiTwist_class_add {r : ℕ} (m : Fin r → ℕ) (a b : Fin r → ℤ) :
    LineBundleClass.mk ((multiTwist K m a).tensorProduct (multiTwist K m b)) =
      LineBundleClass.mk (multiTwist K m (a + b)) := by
  simp only [LineBundleClass.mk_tensorProduct, multiTwist_class, Pi.add_apply,
    zpow_add, Finset.prod_mul_distrib]

theorem multiTwist_class_zero {r : ℕ} (m : Fin r → ℕ) :
    LineBundleClass.mk (multiTwist K m (fun _ => 0)) = 1 := by
  simp only [multiTwist_class, zpow_zero, Finset.prod_const_one]

theorem multiTwist_class_dual {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    LineBundleClass.mk (multiTwist K m a).dual =
      LineBundleClass.mk (multiTwist K m (-a)) := by
  rw [← LineBundleClass.inv_mk]
  simp only [multiTwist_class, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

def multiTwistZeroIso {r : ℕ} (m : Fin r → ℕ) :
    (multiTwist K m (fun _ => 0)).obj ≅ (InvertibleSheaf.trivial _).obj :=
  (LineBundleClass.mk_eq_mk_iff.mp
    ((multiTwist_class_zero K m).trans LineBundleClass.mk_trivial.symm)).some

def multiTwistTensorIso {r : ℕ} (m : Fin r → ℕ) (a b : Fin r → ℤ) :
    (multiTwist K m a).obj ⊗ (multiTwist K m b).obj ≅
      (multiTwist K m (a + b)).obj :=
  ((multiTwist K m a).tensorProductObjIso (multiTwist K m b)).symm ≪≫
    (LineBundleClass.mk_eq_mk_iff.mp (multiTwist_class_add K m a b)).some

def multiTwistDualIso {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    (multiTwist K m a).dual.obj ≅ (multiTwist K m (-a)).obj :=
  (LineBundleClass.mk_eq_mk_iff.mp (multiTwist_class_dual K m a)).some

end AWZ.Geometry

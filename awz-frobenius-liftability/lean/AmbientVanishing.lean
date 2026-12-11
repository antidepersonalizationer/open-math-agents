import MultiTwist
import DegreeAllocationCounts
import AmbientTwoForms

/-! Discharge the explicit ambient-cohomology hypotheses previously left
in HypersurfaceCohomology and AmbientTwoForms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def bottSheafTrivialIso {X : Scheme.{u}} (s : X ⟶ fieldBase K) (p : ℕ) :
    bottSheaf s p (InvertibleSheaf.trivial X) ≅ differentialForms K s p :=
  bottSheafTensorIso s p _ ≪≫
    (Iso.refl _ ⊗ᵢ InvertibleSheaf.trivialObjIsoUnit X) ≪≫ (ρ_ _)

theorem ambient_hodge_diagonal {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) (p : ℕ) :
    Module.finrank K (Cohomology (differentialForms K (multiprojectiveOver K m).hom p) p) =
      allocationCount m p := by
  calc
    _ = hodgeNumber K (multiprojectiveOver K m) (InvertibleSheaf.trivial _) p p :=
      (cohomologyBaseLinearEquivOfIso K (bottSheafTrivialIso K _ p) p).finrank_eq.symm
    _ = hodgeNumber K (multiprojectiveOver K m) (multiTwist K m (fun _ => 0)) p p :=
      (hodgeNumber_congr K _ (multiTwistZeroIso K m) p p).symm
    _ = _ := multi_hodge_diagonal K m hm p

theorem ambient_cotangent_h1 {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) :
    Module.finrank K (Cohomology (ambientCotangentBundle K m).obj 1) = r := by
  calc
    _ = Module.finrank K (Cohomology
        (differentialForms K (multiprojectiveOver K m).hom 1) 1) :=
      (cohomologyBaseLinearEquivOfIso K
        (differentialFormsOneIso K (multiprojectiveSpace K m)) 1).finrank_eq.symm
    _ = allocationCount m 1 := ambient_hodge_diagonal K m hm 1
    _ = r := allocationCount_one m hm

theorem ambient_twoForms_h2 {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) :
    Module.finrank K (Cohomology (ambientDifferentialFormsBundle K m 2).obj 2) =
      (Finset.univ.filter (fun i => 2 ≤ m i)).card + r.choose 2 :=
  (ambient_hodge_diagonal K m hm 2).trans (allocationCount_two m hm)

namespace MultiprojectiveHypersurface
variable {K} {r : ℕ} {m d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)

def idealIsoNegative : H.ideal.sheaf ≅ (multiTwist K m (fun i => -(d i : ℤ))).obj :=
  (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso H.multidegree.some

def idealSquareIsoNegative : H.ideal.sheaf ⊗ H.ideal.sheaf ≅
    (multiTwist K m ((fun i => -(d i : ℤ)) + (fun i => -(d i : ℤ)))).obj :=
  (H.idealIsoNegative ⊗ᵢ H.idealIsoNegative) ≪≫ multiTwistTensorIso K m _ _

def idealDualIsoPositive : H.cartier.toInvertibleSheaf.dual.obj ≅
    (multiTwist K m (fun i => (d i : ℤ))).obj :=
  ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso
    (InvertibleSheaf.dualCongr H.multidegree.some)) ≪≫
    multiTwistDualIso K m (fun i => -(d i : ℤ)) ≪≫
    eqToIso (congrArg (fun a => (multiTwist K m a).obj) (by funext i; simp))

theorem ambient_ideal_vanishing (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (q : ℕ) (hq : q < ∑ i, m i) : Subsingleton (Cohomology H.ideal.sheaf q) := by
  have hv := (hodgeNumber_zero_iff K (multiprojectiveOver K m) _ 0 q).mp
    (multi_negative_hodge_zero K m hm (fun i => -(d i : ℤ)) (fun i => by have := hd i; omega)
      0 (by omega) q hq)
  let e := H.idealIsoNegative ≪≫
    (bottSheafZeroIso K (multiprojectiveOver K m).hom _).symm
  exact (cohomologyBaseLinearEquivOfIso K e q).injective.subsingleton

theorem ambient_idealSquare_vanishing (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (q : ℕ) (hq : q < ∑ i, m i) :
    Subsingleton (Cohomology (H.ideal.sheaf ⊗ H.ideal.sheaf) q) := by
  have hv := (hodgeNumber_zero_iff K (multiprojectiveOver K m) _ 0 q).mp
    (multi_negative_hodge_zero K m hm ((fun i => -(d i : ℤ)) + (fun i => -(d i : ℤ)))
      (fun i => by dsimp; have := hd i; omega) 0 (by omega) q hq)
  let e := H.idealSquareIsoNegative ≪≫
    (bottSheafZeroIso K (multiprojectiveOver K m).hom _).symm
  exact (cohomologyBaseLinearEquivOfIso K e q).injective.subsingleton

theorem ambient_cotangentIdeal_vanishing (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (q : ℕ) (hq : q < ∑ i, m i) :
    Subsingleton (Cohomology ((ambientCotangentBundle K m).obj ⊗ H.ideal.sheaf) q) := by
  have hv := (hodgeNumber_zero_iff K (multiprojectiveOver K m) _ 1 q).mp
    (multi_negative_hodge_zero K m hm (fun i => -(d i : ℤ)) (fun i => by have := hd i; omega)
      1 (by omega) q hq)
  let e : (ambientCotangentBundle K m).obj ⊗ H.ideal.sheaf ≅
      bottSheaf (multiprojectiveOver K m).hom 1 (multiTwist K m (fun i => -(d i : ℤ))) :=
    ((differentialFormsOneIso K (multiprojectiveSpace K m)).symm ⊗ᵢ H.idealIsoNegative) ≪≫
      (bottSheafTensorIso _ _ _).symm
  exact (cohomologyBaseLinearEquivOfIso K e q).injective.subsingleton

theorem ambient_twistedTwoForms_vanishing (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology H.ambientTwistedTwoFormsBundle.obj q) := by
  have hv := (hodgeNumber_zero_iff K (multiprojectiveOver K m) _ 2 q).mp
    (multi_positive_hodge_zero K m hm (fun i => (d i : ℤ)) (fun i => by have := hd i; omega) 2 q hq)
  let e : H.ambientTwistedTwoFormsBundle.obj ≅
      bottSheaf (multiprojectiveOver K m).hom 2 (multiTwist K m (fun i => (d i : ℤ))) :=
    (Iso.refl _ ⊗ᵢ H.idealDualIsoPositive) ≪≫ (bottSheafTensorIso _ _ _).symm
  exact (cohomologyBaseLinearEquivOfIso K e q).injective.subsingleton

end MultiprojectiveHypersurface
end AWZ.Geometry

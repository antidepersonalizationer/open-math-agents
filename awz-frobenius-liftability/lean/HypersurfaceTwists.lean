import AmbientVanishing
import ExternalAmpleness

/-! Twists, tensor restriction, and the twisted conormal sequence.
All maps here are built from the actual sheaf functors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}

def ambientBottBundle (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)
    (p : ℕ) (a : Fin r → ℤ) : FiniteLocallyFreeSheaf (multiprojectiveSpace K m) :=
  ambientDifferentialFormsBundle K m p ⊗
    (InvertibleSheaf.toFiniteLocallyFree _).obj (multiTwist K m a)

def ambientBottBundleIso (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)
    (p : ℕ) (a : Fin r → ℤ) :
    (ambientBottBundle K m p a).obj ≅
      bottSheaf (multiprojectiveOver K m).hom p (multiTwist K m a) :=
  (bottSheafTensorIso _ _ _).symm

theorem ambientBottBundle_vanishing (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)
    (p : ℕ) (a : Fin r → ℤ) (q : ℕ)
    (h : hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q = 0) :
    Subsingleton (Cohomology (ambientBottBundle K m p a).obj q) := by
  have := (hodgeNumber_zero_iff K _ _ p q).mp h
  exact (cohomologyBaseLinearEquivOfIso K (ambientBottBundleIso K m p a) q).injective.subsingleton

theorem multiLine_vanishing (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)
    (a : Fin r → ℤ) (q : ℕ)
    (h : hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) 0 q = 0) :
    Subsingleton (Cohomology (multiTwist K m a).obj q) := by
  have := (hodgeNumber_zero_iff K _ _ 0 q).mp h
  exact (cohomologyBaseLinearEquivOfIso K
    (bottSheafZeroIso K (multiprojectiveOver K m).hom _) q).symm.injective.subsingleton

def shortExactConnectingEquiv (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (fieldBase K)] (S : ShortComplex X.Modules) (hS : S.ShortExact) (q : ℕ)
    (h₀ : Subsingleton (Cohomology S.X₂ q))
    (h₁ : Subsingleton (Cohomology S.X₂ (q + 1))) :
    Cohomology S.X₃ q ≃ₗ[K] Cohomology S.X₁ (q + 1) :=
  LinearEquiv.ofBijective
    (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδBaseLinear K X hS q (q + 1) rfl)
    (by
      rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyδBaseLinear]
      exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_bijective hS q (q + 1) rfl h₀ h₁)

namespace MultiprojectiveHypersurface
variable (H : MultiprojectiveHypersurface K m d)

def twist (a : Fin r → ℤ) : InvertibleSheaf H.scheme :=
  (InvertibleSheaf.pullback H.inclusion).obj (multiTwist K m a)

def twistTensorIso (a b : Fin r → ℤ) :
    (H.twist a).obj ⊗ (H.twist b).obj ≅ (H.twist (a + b)).obj :=
  (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback H.inclusion)
    (multiTwist K m a).obj (multiTwist K m b).obj)).symm ≪≫
    (Scheme.Modules.pullback H.inclusion).mapIso (multiTwistTensorIso K m a b)

theorem twist_ample (a : Fin r → ℤ) (ha : ∀ i, 0 < a i) :
    (LineBundleClass.mk (H.twist a)).IsAmple := by
  rw [twist, ← LineBundleClass.pullback_mk]
  exact (External.multiTwist_ample K m a ha).pullback H.inclusion

def ambientBottKernelIso (p : ℕ) (a : Fin r → ℤ) :
    (ambientBottBundle K m p a).obj ⊗ H.ideal.sheaf ≅
      (ambientBottBundle K m p (a + fun i => -(d i : ℤ))).obj :=
  (α_ _ _ _) ≪≫
    (Iso.refl _ ⊗ᵢ ((Iso.refl _ ⊗ᵢ H.idealIsoNegative) ≪≫ multiTwistTensorIso K m a _))

def twistedConormalSequence (a : Fin r → ℤ) : ShortComplex H.scheme.Modules :=
  H.conormalSequence.map (tensorRight (H.twist a).obj)

theorem twistedConormalSequence_shortExact (a : Fin r → ℤ) :
    (H.twistedConormalSequence a).ShortExact := by
  unfold twistedConormalSequence
  have : (tensorRight (H.twist a).obj).IsEquivalence := by
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  exact H.conormalSequence_shortExact.map_of_exact _

def twistedConormalFirstIso (a : Fin r → ℤ) :
    (H.twistedConormalSequence a).X₁ ≅ (H.twist ((fun i => -(d i : ℤ)) + a)).obj :=
  (((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible H.scheme).ι.mapIso
    H.idealLineIsoNegTwist) ⊗ᵢ Iso.refl _) ≪≫ H.twistTensorIso _ a

def twistedConormalMiddleIso (a : Fin r → ℤ) :
    ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientBottBundle K m 1 a)).obj ≅
      (H.twistedConormalSequence a).X₂ :=
  asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback H.inclusion)
    (ambientDifferentialFormsBundle K m 1).obj (multiTwist K m a).obj) ≪≫
    ((Scheme.Modules.pullback H.inclusion).mapIso
      (differentialFormsOneIso K (multiprojectiveSpace K m)) ⊗ᵢ Iso.refl _)

def twistedConormalLastIso (a : Fin r → ℤ) :
    (H.twistedConormalSequence a).X₃ ≅ bottSheaf H.structureMap 1 (H.twist a) :=
  ((differentialFormsOneIso K H.scheme).symm ⊗ᵢ Iso.refl _) ≪≫
    (bottSheafTensorIso _ _ _).symm

def lineRestrictionKernelIso (a : Fin r → ℤ) :
    (multiTwist K m a).obj ⊗ H.ideal.sheaf ≅
      (multiTwist K m (a + fun i => -(d i : ℤ))).obj :=
  (Iso.refl _ ⊗ᵢ H.idealIsoNegative) ≪≫ multiTwistTensorIso K m a _

def lineRestrictionConnectingEquiv (a : Fin r → ℤ) (q : ℕ)
    (h₀ : Subsingleton (Cohomology (multiTwist K m a).obj q))
    (h₁ : Subsingleton (Cohomology (multiTwist K m a).obj (q + 1))) :
    Cohomology (H.twist a).obj q ≃ₗ[K]
      Cohomology (multiTwist K m (a + fun i => -(d i : ℤ))).obj (q + 1) :=
  (DivisorRestriction.cohomologyConnectingEquiv H.ideal
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (multiTwist K m a)) K q h₀ h₁).trans
      (cohomologyBaseLinearEquivOfIso K (H.lineRestrictionKernelIso a) (q + 1))

theorem ambientBottRestriction_vanishing (a : Fin r → ℤ) (p q : ℕ)
    (h₀ : Subsingleton (Cohomology (ambientBottBundle K m p a).obj q))
    (h₁ : Subsingleton
      (Cohomology (ambientBottBundle K m p (a + fun i => -(d i : ℤ))).obj (q + 1))) :
    Subsingleton (Cohomology
      ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientBottBundle K m p a)).obj q) := by
  have hk := (cohomologyBaseLinearEquivOfIso K (H.ambientBottKernelIso p a) (q + 1)).injective.subsingleton
  have hz := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃
    (DivisorRestriction.sequence_shortExact H.ideal (ambientBottBundle K m p a))
    q (q + 1) rfl h₀ hk
  exact (DivisorRestriction.lastCohomologyEquiv H.ideal (ambientBottBundle K m p a) K q).symm.injective.subsingleton

end MultiprojectiveHypersurface
end AWZ.Geometry

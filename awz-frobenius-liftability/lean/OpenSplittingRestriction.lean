import GeometryFoundations
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Restriction of a structure-sheaf Frobenius splitting to an actual
open immersion. This is needed before the codimension-two extension
argument for the configuration quotients. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace AWZ.Geometry
universe u
variable {p : ℕ} {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

def openSectionEquiv (V : U.Opens) : Γ(X, j ''ᵁ V) ≃+* Γ(U, V) :=
  (j.appIso V).commRingCatIsoToRingEquiv

theorem openSectionEquiv_symm_naturality (V W : U.Opens) (h : W ≤ V) (r : Γ(U, V)) :
    (openSectionEquiv j W).symm (U.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE (j.image_mono h)).op ((openSectionEquiv j V).symm r) := by
  have hm : j.opensFunctor.op.map (homOfLE h).op = (homOfLE (j.image_mono h)).op :=
    Subsingleton.elim _ _
  have hnat := congrArg (fun f : Γ(U, V) ⟶ Γ(X, j ''ᵁ W) => f r)
    (j.appIso_inv_naturality (homOfLE h).op)
  simpa only [hm, CommRingCat.comp_apply, openSectionEquiv,
    CategoryTheory.Iso.commRingCatIsoToRingEquiv, RingEquiv.ofRingHom_symm,
    RingEquiv.ofRingHom_apply] using hnat

def restrictedSectionSplitting (σ : FrobeniusSplitting p X) (V : U.Opens) :
    Γ(U, V) →+ Γ(U, V) :=
  (openSectionEquiv j V).toAddMonoidHom.comp
    ((σ.sections (j ''ᵁ V)).comp (openSectionEquiv j V).symm.toAddMonoidHom)

@[simp] theorem openSectionEquiv_symm_restricted (σ : FrobeniusSplitting p X)
    (V : U.Opens) (r : Γ(U, V)) :
    (openSectionEquiv j V).symm (restrictedSectionSplitting j σ V r) =
      σ.sections (j ''ᵁ V) ((openSectionEquiv j V).symm r) :=
  (openSectionEquiv j V).symm_apply_apply _

def FrobeniusSplitting.restrictOpen (σ : FrobeniusSplitting p X) : FrobeniusSplitting p U where
  sections := restrictedSectionSplitting j σ
  retract V r := by
    apply (openSectionEquiv j V).symm.injective
    rw [openSectionEquiv_symm_restricted, map_pow, σ.retract]
  semilinear V r t := by
    apply (openSectionEquiv j V).symm.injective
    rw [openSectionEquiv_symm_restricted, map_mul, map_pow, σ.semilinear,
      map_mul, openSectionEquiv_symm_restricted]
  naturality V W h r := by
    apply (openSectionEquiv j W).symm.injective
    rw [openSectionEquiv_symm_restricted, openSectionEquiv_symm_naturality,
      σ.naturality (j ''ᵁ V) (j ''ᵁ W) (j.image_mono h),
      openSectionEquiv_symm_naturality, openSectionEquiv_symm_restricted]

end AWZ.Geometry

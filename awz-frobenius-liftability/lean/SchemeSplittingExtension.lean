import GeometryFoundations

/-! The structure-sheaf part of Proposition 2.2 on actual schemes.
The only input is the Hartogs isomorphism on sections; the splitting,
its semilinearity, retraction, naturality and compatibility are constructed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace AWZ.Geometry
universe u
variable {p : ℕ} {U Y : Scheme.{u}} (j : U ⟶ Y)
    (hHartogs : ∀ V : Y.Opens, IsIso (j.app V))

def sectionEquiv (V : Y.Opens) : Γ(Y, V) ≃+* Γ(U, j ⁻¹ᵁ V) := by
  letI := hHartogs V
  exact (asIso (j.app V)).commRingCatIsoToRingEquiv

@[simp] theorem sectionEquiv_apply (V : Y.Opens) (r : Γ(Y, V)) :
    sectionEquiv j hHartogs V r = j.app V r := rfl

theorem sectionEquiv_naturality (V W : Y.Opens) (h : W ≤ V) (r : Γ(Y, V)) :
    sectionEquiv j hHartogs W (Y.presheaf.map (homOfLE h).op r) =
      U.presheaf.map ((Opens.map j.base).map (homOfLE h)).op
        (sectionEquiv j hHartogs V r) := by
  exact congrArg (fun g : Γ(Y, V) ⟶ Γ(U, j ⁻¹ᵁ W) => g r)
    (j.naturality (homOfLE h).op)

def extendedSectionSplitting (σ : FrobeniusSplitting p U) (V : Y.Opens) :
    Γ(Y, V) →+ Γ(Y, V) :=
  (sectionEquiv j hHartogs V).symm.toAddMonoidHom.comp
    ((σ.sections (j ⁻¹ᵁ V)).comp (sectionEquiv j hHartogs V).toAddMonoidHom)

@[simp] theorem sectionEquiv_extendedSectionSplitting
    (σ : FrobeniusSplitting p U) (V : Y.Opens) (r : Γ(Y, V)) :
    sectionEquiv j hHartogs V (extendedSectionSplitting j hHartogs σ V r) =
      σ.sections (j ⁻¹ᵁ V) (sectionEquiv j hHartogs V r) :=
  (sectionEquiv j hHartogs V).apply_symm_apply _

def extendSplitting (σ : FrobeniusSplitting p U) : FrobeniusSplitting p Y where
  sections := extendedSectionSplitting j hHartogs σ
  retract V r := by
    apply (sectionEquiv j hHartogs V).injective
    rw [sectionEquiv_extendedSectionSplitting, map_pow, σ.retract]
  semilinear V r t := by
    apply (sectionEquiv j hHartogs V).injective
    rw [sectionEquiv_extendedSectionSplitting, map_mul, map_pow, σ.semilinear,
      map_mul, sectionEquiv_extendedSectionSplitting]
  naturality V W h r := by
    apply (sectionEquiv j hHartogs W).injective
    rw [sectionEquiv_extendedSectionSplitting,
      sectionEquiv_naturality j hHartogs V W h]
    have hm : (Opens.map j.base).map (homOfLE h) =
        homOfLE (j.preimage_mono h) := Subsingleton.elim _ _
    rw [hm, σ.naturality (j ⁻¹ᵁ V) (j ⁻¹ᵁ W) (j.preimage_mono h)]
    rw [sectionEquiv_naturality j hHartogs V W h,
      sectionEquiv_extendedSectionSplitting, hm]

theorem extendSplitting_compatible (σ : FrobeniusSplitting p U) :
    SplittingCompatible j σ (extendSplitting j hHartogs σ) := by
  intro V r
  exact sectionEquiv_extendedSectionSplitting j hHartogs σ V r

theorem extendSplitting_unique (σ : FrobeniusSplitting p U)
    (τ : FrobeniusSplitting p Y) (hτ : SplittingCompatible j σ τ) :
    ∀ V : Y.Opens, τ.sections V = (extendSplitting j hHartogs σ).sections V := by
  intro V
  ext r
  apply (sectionEquiv j hHartogs V).injective
  change sectionEquiv j hHartogs V (τ.sections V r) =
    sectionEquiv j hHartogs V (extendedSectionSplitting j hHartogs σ V r)
  rw [sectionEquiv_extendedSectionSplitting]
  exact hτ V r

end AWZ.Geometry

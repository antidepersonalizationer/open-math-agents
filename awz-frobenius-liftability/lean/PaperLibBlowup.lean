/-
Source: Google DeepMind's public PaperLib, Apache License, Version 2.0.
Adapted from google-deepmind/formal-papers, commit
7308d778fb017668cbed66cd6ebb2cd693f6d181,
PaperLib/AlgebraicGeometry/Blowup/UniversalProperty.lean, sections 1-2.
See third-party/DeepMind-PaperLib-LICENSE for the license.
Only imports and packaging have been changed. No admitted theorem is
introduced by this excerpt; all terms are rechecked in the pinned toolchain.
-/
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Pullback

noncomputable section
open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry
/-- Universal-property predicate for a blowup along a quasi-coherent ideal sheaf: a scheme
morphism `π : B ⟶ X` satisfies `IsBlowupAlong I π` if the inverse image ideal sheaf `I.comap π`
defines an effective Cartier divisor on `B` and every morphism `f : T ⟶ X` along which `I.comap f`
is effective Cartier factors uniquely through `π`. -/
@[mk_iff]
class IsBlowupAlong {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) : Prop where
  /-- The inverse image ideal sheaf `I.comap π` cuts out an effective Cartier divisor on `B`. -/
  isEffectiveCartier_comap : (I.comap π).IsEffectiveCartier
  /-- Every morphism `f : T ⟶ X` pulling `I` back to an effective Cartier divisor on `T` factors
  uniquely through `π`. -/
  existsUnique_lift :
    ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ X), (I.comap f).IsEffectiveCartier → ∃! g : T ⟶ B, g ≫ π = f

namespace IsBlowupAlong

section Lift

variable {X B T : Scheme.{u}} {I : X.IdealSheafData}

/-- Universal lift `T ⟶ B` of a morphism `f : T ⟶ X` along a blowup `π : B ⟶ X` when `I.comap f`
is an effective Cartier divisor on `T`. -/
noncomputable def lift (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) : T ⟶ B :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose

/-- Composing the universal lift `IsBlowupAlong.lift I π f hf` with `π` recovers `f`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) :
    lift I π f hf ≫ π = f :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose_spec.1

/-- Any morphism `g : T ⟶ B` satisfying `g ≫ π = f` when `I.comap f` is effective Cartier equals
`IsBlowupAlong.lift I π f hf`. -/
theorem eq_lift {π : B ⟶ X} [IsBlowupAlong I π] {f : T ⟶ X}
    (hf : (I.comap f).IsEffectiveCartier) {g : T ⟶ B} (hg : g ≫ π = f) :
    g = lift I π f hf :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose_spec.2 g hg

/-- Uniqueness of morphisms into a blowup `π : B ⟶ X`: two morphisms `g₁ g₂ : T ⟶ B` with
`g₁ ≫ π = g₂ ≫ π` agree whenever `I.comap (g₁ ≫ π)` is effective Cartier on `T`. -/
theorem hom_ext (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] {g₁ g₂ : T ⟶ B}
    (h : g₁ ≫ π = g₂ ≫ π) (hf : (I.comap (g₁ ≫ π)).IsEffectiveCartier) :
    g₁ = g₂ :=
  (eq_lift hf rfl).trans (eq_lift hf h.symm).symm

/-- Two morphisms `g₁ g₂ : T ⟶ B` with `g₁ ≫ π = g₂ ≫ π` agree whenever `g₁` is flat, since the
effective Cartier divisor `I.comap π` pulls back along flat morphisms. -/
theorem hom_ext_of_flat (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] {g₁ g₂ : T ⟶ B}
    [Flat g₁] (h : g₁ ≫ π = g₂ ≫ π) :
    g₁ = g₂ :=
  hom_ext I π h (by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (isEffectiveCartier_comap (I := I) (π := π)).comap g₁)

/-- Lifting the blowup projection `π : B ⟶ X` along itself yields the identity `𝟙 B`. -/
@[simp, grind =]
theorem lift_self (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : (I.comap π).IsEffectiveCartier) :
    lift I π π h = 𝟙 B :=
  (eq_lift h (Category.id_comp π)).symm

/-- Naturality of the universal blowup lift in the source scheme `T`. -/
theorem comp_lift {T' : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : T' ⟶ T) (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier)
    (hhf : (I.comap (h ≫ f)).IsEffectiveCartier) :
    h ≫ lift I π f hf = lift I π (h ≫ f) hhf :=
  eq_lift hhf (by rw [Category.assoc, lift_comp])

/-- Naturality of the universal blowup lift along a flat source morphism `h : T' ⟶ T`. -/
theorem comp_lift_of_flat {T' : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : T' ⟶ T) [Flat h] (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) :
    h ≫ lift I π f hf =
      lift I π (h ≫ f) (by rw [Scheme.IdealSheafData.comap_comp]; exact hf.comap h) :=
  comp_lift I π h f hf _

end Lift

end IsBlowupAlong

/-! ### 2. Canonical realizations, uniqueness up to unique isomorphism, and boundary regimes -/

namespace Scheme.IdealSheafData

/-- For every scheme `X` and every quasi-coherent ideal sheaf `I : X.IdealSheafData`, the relative
`Proj` blowup projection `I.blowupToBase : I.blowup ⟶ X` unconditionally satisfies
`IsBlowupAlong I I.blowupToBase`. -/
instance instIsBlowupAlongBlowupToBase {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsBlowupAlong I I.blowupToBase where
  isEffectiveCartier_comap := I.isEffectiveCartier_comap_blowupToBase
  existsUnique_lift _ _ hf := I.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier hf

end Scheme.IdealSheafData

namespace IsBlowupAlong

section Uniqueness

variable {X B B₁ B₂ : Scheme.{u}} (I : X.IdealSheafData)

/-- Canonical `X`-isomorphism `B₁ ≅ B₂` between any two blowups `π₁ : B₁ ⟶ X` and `π₂ : B₂ ⟶ X`
of `X` along the same ideal sheaf `I`. -/
noncomputable def isoOfIsBlowupAlong (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] : B₁ ≅ B₂ where
  hom := lift I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁))
  inv := lift I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂))
  hom_inv_id := (hom_ext_of_flat I π₁ (by simp)).symm
  inv_hom_id := (hom_ext_of_flat I π₂ (by simp)).symm

/-- Forward morphism of `isoOfIsBlowupAlong` as a universal lift. -/
theorem isoOfIsBlowupAlong_hom_def (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).hom =
      lift I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁)) :=
  rfl

/-- Inverse morphism of `isoOfIsBlowupAlong` as a universal lift. -/
theorem isoOfIsBlowupAlong_inv_def (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).inv =
      lift I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂)) :=
  rfl

/-- The forward morphism of `isoOfIsBlowupAlong` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoOfIsBlowupAlong_hom_comp (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).hom ≫ π₂ = π₁ :=
  lift_comp I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁))

/-- The inverse morphism of `isoOfIsBlowupAlong` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoOfIsBlowupAlong_inv_comp (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).inv ≫ π₁ = π₂ :=
  lift_comp I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂))

/-- The canonical comparison isomorphism `isoOfIsBlowupAlong` from a blowup to itself is
`Iso.refl`. -/
@[simp, grind =]
theorem isoOfIsBlowupAlong_refl (π : B ⟶ X) [IsBlowupAlong I π] :
    isoOfIsBlowupAlong I π π = Iso.refl B := by
  ext
  exact lift_self I π (isEffectiveCartier_comap (I := I) (π := π))

/-- Uniqueness of the comparison isomorphism: any `X`-morphism `e : B₁ ⟶ B₂` between two blowups
along `I` equals `(isoOfIsBlowupAlong I π₁ π₂).hom`. -/
theorem eq_isoOfIsBlowupAlong_hom {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] {e : B₁ ⟶ B₂} (he : e ≫ π₂ = π₁) :
    e = (isoOfIsBlowupAlong I π₁ π₂).hom :=
  eq_lift (isEffectiveCartier_comap (I := I) (π := π₁)) he

/-- Any `X`-morphism `e : B₁ ⟶ B₂` between two blowups along `I` is automatically an
isomorphism. -/
theorem isIso_of_comp_eq {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] {e : B₁ ⟶ B₂} (he : e ≫ π₂ = π₁) :
    IsIso e := by
  rw [eq_isoOfIsBlowupAlong_hom I he]
  infer_instance

/-- Canonical `X`-isomorphism `B ≅ I.blowup` between a scheme `B` satisfying `IsBlowupAlong I π`
and the relative-`Proj` blowup `I.blowup`. -/
noncomputable def isoBlowup (π : B ⟶ X) [IsBlowupAlong I π] : B ≅ I.blowup :=
  isoOfIsBlowupAlong I π I.blowupToBase

/-- Definitional expansion of `IsBlowupAlong.isoBlowup`. -/
theorem isoBlowup_def (π : B ⟶ X) [IsBlowupAlong I π] :
    isoBlowup I π = isoOfIsBlowupAlong I π I.blowupToBase :=
  rfl

/-- The forward morphism of `isoBlowup` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoBlowup_hom_blowupToBase (π : B ⟶ X) [IsBlowupAlong I π] :
    (isoBlowup I π).hom ≫ I.blowupToBase = π :=
  isoOfIsBlowupAlong_hom_comp I π I.blowupToBase

/-- The inverse morphism of `isoBlowup` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoBlowup_inv_comp (π : B ⟶ X) [IsBlowupAlong I π] :
    (isoBlowup I π).inv ≫ π = I.blowupToBase :=
  isoOfIsBlowupAlong_inv_comp I π I.blowupToBase

/-- Any `X`-morphism `e : B ⟶ I.blowup` from a blowup `(B, π)` along `I` equals
`(isoBlowup I π).hom`. -/
theorem eq_isoBlowup_hom {π : B ⟶ X} [IsBlowupAlong I π] {e : B ⟶ I.blowup}
    (he : e ≫ I.blowupToBase = π) :
    e = (isoBlowup I π).hom :=
  eq_isoOfIsBlowupAlong_hom I he

end Uniqueness
end IsBlowupAlong
end AlgebraicGeometry

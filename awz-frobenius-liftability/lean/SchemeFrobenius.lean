import GeometryFoundations
import TauCeti.AlgebraicGeometry.Frobenius.Basic

/-! Identification of the sectionwise definition with the actual absolute
Frobenius morphism, including its naturality for arbitrary scheme morphisms. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AWZ.Geometry
universe u
variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}}

theorem canonicalFrobenius_isAbsolute (hX : (p : Γ(X, ⊤)) = 0) :
    IsAbsoluteFrobenius p (X.frobenius p hX) where
  onPoints := X.frobenius_apply hX
  onSections U s := by
    simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem IsAbsoluteFrobenius.eq_canonical {f : X ⟶ X}
    (hf : IsAbsoluteFrobenius p f) (hX : (p : Γ(X, ⊤)) = 0) :
    f = X.frobenius p hX := by
  have hb : f.base = (X.frobenius p hX).base := by
    ext x
    exact hf.onPoints x
  apply Scheme.Hom.ext hb
  intro U
  change f.appLE U U _ = (X.frobenius p hX).app U
  ext s
  rw [hf.onSections U s]
  symm
  have h := (canonicalFrobenius_isAbsolute hX).onSections U s
  change ((X.frobenius p hX).app U ≫ X.presheaf.map (𝟙 (Opposite.op U))) s = s ^ p at h
  have hm : X.presheaf.map (𝟙 (Opposite.op U)) = 𝟙 _ := X.presheaf.map_id _
  rw [hm] at h
  exact h

theorem IsAbsoluteFrobenius.naturality {fX : X ⟶ X} {fY : Y ⟶ Y}
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hfX : IsAbsoluteFrobenius p fX) (hfY : IsAbsoluteFrobenius p fY)
    (g : X ⟶ Y) : fX ≫ g = g ≫ fY := by
  rw [hfX.eq_canonical hX, hfY.eq_canonical hY]
  exact Scheme.frobenius_naturality hX hY g

variable {K : Type u} [Field K] [CharP K p]

omit [Fact p.Prime] in
theorem fieldBase_char : (p : Γ(fieldBase K, ⊤)) = 0 := by
  apply (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
  simpa only [map_natCast, map_zero] using (CharP.cast_eq_zero K p)

omit [Fact p.Prime] in
theorem schemeOverField_char (s : X ⟶ fieldBase K) : (p : Γ(X, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom s (fieldBase_char (p := p) (K := K))

def schemeFrobenius (s : X ⟶ fieldBase K) : X ⟶ X :=
  X.frobenius p (schemeOverField_char s)

theorem schemeFrobenius_isAbsolute (s : X ⟶ fieldBase K) :
    IsAbsoluteFrobenius p (schemeFrobenius (p := p) s) :=
  canonicalFrobenius_isAbsolute (schemeOverField_char s)

end AWZ.Geometry

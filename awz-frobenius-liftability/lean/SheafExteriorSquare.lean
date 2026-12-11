/-
Copyright (c) 2026 The Tau Ceti contributors and the AWZ formalization contributors.
Released under Apache 2.0 license.
The affine-frame gluing pattern is adapted from Tau Ceti's
AlgebraicGeometry/VectorBundle/Determinant/ShortExact.lean,
revision a802e1ff5d104bc19cc1fa2dd99cf19f3d89fc03.
-/
import ExteriorSquareExtension
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! Gluing the rank-one exterior-square extension on actual O_X-modules. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory TauCeti.AlgebraicGeometry
open Scheme.Modules
open scoped TensorProduct

namespace AWZ.SheafExteriorSquare
universe u
variable {X : Scheme.{u}} (L : InvertibleSheaf X) (Q : FiniteLocallyFreeSheaf X)
    {E : X.Modules} {f : L.obj ⟶ E} {g : E ⟶ Q.obj} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact)

local notation "D₂(" A ")" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf 2) A : X.Modules)

abbrev FrameOpens := {V : X.Opens // IsAffineOpen V ∧
  Nonempty (Module.Basis (Fin 1) Γ(X, V) Γ(L.obj, V))}

theorem isBasis_frameOpens :
    Opens.IsBasis (Set.range (Subtype.val : FrameOpens L → X.Opens)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx => ?_
  let B := (InvertibleSheaf.toFixedRankOne X).obj L
  obtain ⟨V, hV, hxV, hVW, hb⟩ :=
    FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections B hx
  have he : B.obj.obj = L.obj := rfl
  have hb' : Nonempty (Module.Basis (Fin 1) Γ(X, V) Γ(L.obj, V)) := he ▸ hb
  exact ⟨V, ⟨⟨V, hV, hb'⟩, rfl⟩, hxV, hVW⟩

def tensorSection {V : X.Opens} (l : Γ(L.obj, V)) (q : Γ(Q.obj, V)) :
    Γ(L.obj ⊗ Q.obj, V) := tmulRight L.obj q l

def wedgeSection {V : X.Opens} (l : Γ(L.obj, V)) (z : Γ(E, V)) :
    Γ(D₂(E), V) :=
  E.exteriorPowerSections V 2 (ModuleCat.exteriorPower.mk ![f.app V l, z])

def tensorSectionsEquiv {V : X.Opens} (hV : IsAffineOpen V) :
    Γ(L.obj, V) ⊗[Γ(X, V)] Γ(Q.obj, V) ≃ₗ[Γ(X, V)] Γ(L.obj ⊗ Q.obj, V) :=
  LinearEquiv.ofBijective (Functor.LaxMonoidal.μ (sectionsFunctor V) L.obj Q.obj).hom
    (bijective_μ_sectionsFunctor L.obj Q.obj hV)

@[simp] theorem tensorSectionsEquiv_tmul {V : X.Opens} (hV : IsAffineOpen V)
    (l : Γ(L.obj, V)) (q : Γ(Q.obj, V)) :
    tensorSectionsEquiv L Q hV (l ⊗ₜ q) = tensorSection L Q l q := rfl

include h in
private theorem middle_quasicoherent : E.IsQuasicoherent :=
  (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact h inferInstance inferInstance

def localMap (V : FrameOpens L) :
    Γ(L.obj ⊗ Q.obj, V.val) →ₗ[Γ(X, V.val)] Γ(D₂(E), V.val) := by
  have := middle_quasicoherent L Q h
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  exact (E.exteriorPowerSectionsEquiv V.property.1 2).toLinearMap.comp
    ((ExteriorSquare.lineInclusion
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact)
      hs.moduleCat_surjective_g V.property.2.some).comp
        (tensorSectionsEquiv L Q V.property.1).symm.toLinearMap)

theorem localMap_tensorSection (V : FrameOpens L) (l : Γ(L.obj, V.val))
    (z : Γ(E, V.val)) :
    localMap L Q h V (tensorSection L Q l (g.app V.val z)) =
      wedgeSection L (f := f) l z := by
  have := middle_quasicoherent L Q h
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  change (E.exteriorPowerSectionsEquiv V.property.1 2)
    (ExteriorSquare.lineInclusion
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact)
      hs.moduleCat_surjective_g V.property.2.some
      ((tensorSectionsEquiv L Q V.property.1).symm
        (tensorSection L Q l (g.app V.val z)))) = _
  rw [← tensorSectionsEquiv_tmul L Q V.property.1, LinearEquiv.symm_apply_apply]
  exact congrArg (E.exteriorPowerSectionsEquiv V.property.1 2)
    (ExteriorSquare.lineInclusion_tmul_map
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact)
      hs.moduleCat_surjective_g V.property.2.some l z)

include h in
theorem exists_tensorSection_lift (V : FrameOpens L) (s : Γ(L.obj ⊗ Q.obj, V.val)) :
    ∃ (l : Γ(L.obj, V.val)) (z : Γ(E, V.val)), s = tensorSection L Q l (g.app V.val z) := by
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  obtain ⟨z, hz⟩ := ExteriorSquare.exists_tmul_basis_vector hs.moduleCat_surjective_g
    V.property.2.some ((tensorSectionsEquiv L Q V.property.1).symm s)
  refine ⟨V.property.2.some 0, z, ?_⟩
  apply (tensorSectionsEquiv L Q V.property.1).symm.injective
  rw [← tensorSectionsEquiv_tmul L Q V.property.1, LinearEquiv.symm_apply_apply]
  exact hz

theorem tensorSection_restrict {V W : X.Opens} (i : W ⟶ V)
    (l : Γ(L.obj, V)) (q : Γ(Q.obj, V)) :
    (L.obj ⊗ Q.obj).presheaf.map i.op (tensorSection L Q l q) =
      tensorSection L Q (L.obj.presheaf.map i.op l) (Q.obj.presheaf.map i.op q) := by
  simp only [tensorSection, map_tmulRight]

theorem wedgeSection_restrict {V W : X.Opens} (i : W ⟶ V)
    (l : Γ(L.obj, V)) (z : Γ(E, V)) :
    D₂(E).presheaf.map i.op (wedgeSection L (f := f) l z) =
      wedgeSection L (f := f) (L.obj.presheaf.map i.op l) (E.presheaf.map i.op z) := by
  simp only [wedgeSection, exteriorPowerSections_restrict_mk]
  have he : (fun k : Fin 2 => E.presheaf.map i.op (![f.app V l, z] k)) =
      ![f.app W (L.obj.presheaf.map i.op l), E.presheaf.map i.op z] := by
    funext k
    fin_cases k
    · exact (Hom.naturality_apply f i l).symm
    · rfl
  rw [he]

theorem localMap_naturality {V W : FrameOpens L} (i : W.val ⟶ V.val)
    (s : Γ(L.obj ⊗ Q.obj, V.val)) :
    localMap L Q h W ((L.obj ⊗ Q.obj).presheaf.map i.op s) =
      D₂(E).presheaf.map i.op (localMap L Q h V s) := by
  obtain ⟨l, z, rfl⟩ := exists_tensorSection_lift L Q h V s
  rw [tensorSection_restrict, ← Hom.naturality_apply g i z,
    localMap_tensorSection, localMap_tensorSection, wedgeSection_restrict]

def inclusion : L.obj ⊗ Q.obj ⟶ D₂(E) :=
  TauCeti.SheafOfModules.homOfIsBasis (isBasis_frameOpens L) (localMap L Q h)
    (localMap_naturality L Q h)

set_option maxHeartbeats 2000000 in
theorem inclusion_app (V : FrameOpens L) (s : Γ(L.obj ⊗ Q.obj, V.val)) :
    (inclusion L Q h).app V.val s = localMap L Q h V s := by
  change (inclusion L Q h).val.app (Opposite.op V.val) s = localMap L Q h V s
  exact TauCeti.SheafOfModules.homOfIsBasis_app
    (M := L.obj ⊗ Q.obj) (N := D₂(E))
    (isBasis_frameOpens L) (localMap L Q h) (localMap_naturality L Q h) V s

theorem localMap_injective (V : FrameOpens L) : Function.Injective (localMap L Q h V) := by
  have := middle_quasicoherent L Q h
  obtain ⟨_, _⟩ := Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 Q.property V.val V.property.1
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  have : Module.Projective Γ(X, V.val)
      ((ShortComplex.mk f g w).map (sectionsFunctor V.val)).X₃ :=
    inferInstanceAs (Module.Projective Γ(X, V.val) Γ(Q.obj, V.val))
  exact (E.exteriorPowerSectionsEquiv V.property.1 2).injective.comp
    ((ExteriorSquare.lineInclusion_injective
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact)
      hs.moduleCat_injective_f hs.moduleCat_surjective_g V.property.2.some).comp
        (tensorSectionsEquiv L Q V.property.1).symm.injective)

theorem inclusion_mono : Mono (inclusion L Q h) where
  right_cancellation {Z} a b hab := by
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis (isBasis_frameOpens L)
    intro V s
    change a.app V.val s = b.app V.val s
    apply localMap_injective L Q h V
    have he := congrArg (fun k : Z ⟶ D₂(E) => k.app V.val s) hab
    change (inclusion L Q h).app V.val (a.app V.val s) =
      (inclusion L Q h).app V.val (b.app V.val s) at he
    simpa only [inclusion_app] using he

def projection : D₂(E) ⟶ D₂(Q.obj) :=
  (_root_.SheafOfModules.exteriorPower X.sheaf 2).map g

theorem projection_app_comparison {V : X.Opens}
    (z : ⋀[Γ(X, V)]^2 Γ(E, V)) :
    (projection (g := g)).app V (E.exteriorPowerSections V 2 z) =
      Q.obj.exteriorPowerSections V 2
        (exteriorPower.map 2 ((sectionsFunctor V).map g).hom z) := by
  exact (ConcreteCategory.congr_hom (E.exteriorPowerSections_naturality g V 2) z).symm

theorem projection_localMap_zero (V : FrameOpens L) (s : Γ(L.obj ⊗ Q.obj, V.val)) :
    (projection (g := g)).app V.val (localMap L Q h V s) = 0 := by
  have := middle_quasicoherent L Q h
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  let hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact
  let t := (tensorSectionsEquiv L Q V.property.1).symm s
  let z := ExteriorSquare.lineInclusion hex hs.moduleCat_surjective_g V.property.2.some t
  have hz : exteriorPower.map 2 ((sectionsFunctor V.val).map g).hom z = 0 :=
    ((ExteriorSquare.lineInclusion_exact hex hs.moduleCat_surjective_g V.property.2.some) z).mpr
      ⟨t, rfl⟩
  change (projection (g := g)).app V.val (E.exteriorPowerSections V.val 2 z) = 0
  rw [projection_app_comparison]
  exact (congrArg (Q.obj.exteriorPowerSections V.val 2) hz).trans (map_zero _)

theorem inclusion_projection_zero : inclusion L Q h ≫ projection (g := g) = 0 := by
  apply TauCeti.SheafOfModules.hom_ext_of_isBasis (isBasis_frameOpens L)
  intro V s
  change (projection (g := g)).app V.val ((inclusion L Q h).app V.val s) = 0
  rw [inclusion_app]
  exact projection_localMap_zero L Q h V s

include h in
theorem projection_app_surjective (V : FrameOpens L) :
    Function.Surjective ((projection (g := g)).app V.val) := by
  have := middle_quasicoherent L Q h
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  intro s
  obtain ⟨z, hz⟩ := ExteriorSquare.projection_surjective hs.moduleCat_surjective_g
    ((Q.obj.exteriorPowerSectionsEquiv V.property.1 2).symm s)
  refine ⟨E.exteriorPowerSections V.val 2 z, ?_⟩
  rw [projection_app_comparison]
  exact (congrArg (Q.obj.exteriorPowerSections V.val 2) hz).trans
    ((Q.obj.exteriorPowerSectionsEquiv V.property.1 2).apply_symm_apply s)

include h in
theorem projection_epi : Epi (projection (g := g)) :=
  Hom.epi_of_surjective_app_of_isBasis _ (isBasis_frameOpens L)
    (projection_app_surjective L Q h)

theorem exact_sections (V : FrameOpens L) :
    Function.Exact ((inclusion L Q h).app V.val) ((projection (g := g)).app V.val) := by
  have := middle_quasicoherent L Q h
  let hs := Scheme.Modules.shortExact_map_sectionsFunctor h V.property.1
  let hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact
  intro s
  constructor
  · intro hzero
    let z := (E.exteriorPowerSectionsEquiv V.property.1 2).symm s
    have he : E.exteriorPowerSections V.val 2 z = s :=
      (E.exteriorPowerSectionsEquiv V.property.1 2).apply_symm_apply s
    have hn := projection_app_comparison Q (g := g) z
    rw [he, hzero] at hn
    have hz : exteriorPower.map 2 ((sectionsFunctor V.val).map g).hom z = 0 := by
      apply (Q.obj.exteriorPowerSectionsEquiv V.property.1 2).injective
      exact hn.symm.trans (map_zero _).symm
    obtain ⟨t, ht⟩ :=
      ((ExteriorSquare.lineInclusion_exact hex hs.moduleCat_surjective_g V.property.2.some) z).mp hz
    refine ⟨tensorSectionsEquiv L Q V.property.1 t, ?_⟩
    rw [inclusion_app]
    change (E.exteriorPowerSectionsEquiv V.property.1 2)
      (ExteriorSquare.lineInclusion hex hs.moduleCat_surjective_g V.property.2.some
        ((tensorSectionsEquiv L Q V.property.1).symm
          (tensorSectionsEquiv L Q V.property.1 t))) = s
    rw [LinearEquiv.symm_apply_apply, ht]
    exact (E.exteriorPowerSectionsEquiv V.property.1 2).apply_symm_apply s
  · rintro ⟨t, rfl⟩
    rw [inclusion_app]
    exact projection_localMap_zero L Q h V t

def complex : ShortComplex X.Modules :=
  ShortComplex.mk (inclusion L Q h) (projection (g := g)) (inclusion_projection_zero L Q h)

theorem complex_exact : (complex L Q h).Exact := by
  apply ShortComplex.exact_of_isBasis_sectionsFunctor _ (isBasis_frameOpens L)
  rintro _ ⟨V, rfl⟩
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro s hs
  exact (exact_sections L Q h V s).mp hs

/-- The global rank-one exterior-square sequence
0 → L ⊗ Q → Λ²E → Λ²Q → 0 over an arbitrary scheme. -/
theorem complex_shortExact : (complex L Q h).ShortExact :=
  ShortComplex.ShortExact.mk' (complex_exact L Q h) (inclusion_mono L Q h)
    (projection_epi L Q h)

def cancelLineIso (M : X.Modules) : (L.obj ⊗ M) ⊗ L.dual.obj ≅ M :=
  ((β_ L.obj M) ⊗ᵢ Iso.refl L.dual.obj) ≪≫
    (α_ M L.obj L.dual.obj) ≪≫
    (Iso.refl M ⊗ᵢ L.evaluationDualIso) ≪≫ (ρ_ M)

/-- Tensor by L^∨ and cancel the ideal line in the first term. -/
def twistedComplex : ShortComplex X.Modules :=
  let S := (complex L Q h).map (tensorRight L.dual.obj)
  ShortComplex.mk ((cancelLineIso L Q.obj).inv ≫ S.f) S.g (by
    rw [Category.assoc, S.zero, Limits.comp_zero])

theorem twistedComplex_shortExact : (twistedComplex L Q h).ShortExact := by
  let S := (complex L Q h).map (tensorRight L.dual.obj)
  have hs : S.ShortExact := (complex_shortExact L Q h).map_of_exact _
  let e : S ≅ twistedComplex L Q h :=
    ShortComplex.isoMk (cancelLineIso L Q.obj) (Iso.refl _) (Iso.refl _)
      (by simp [twistedComplex, S]) (by simp [twistedComplex, S])
  exact ShortComplex.shortExact_of_iso e hs

end AWZ.SheafExteriorSquare

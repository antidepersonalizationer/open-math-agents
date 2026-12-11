import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration

/-! The characteristic-free affine algebra of the exterior-square conormal
sequence. In particular no division by two occurs. The sheaf gluing and
identification with the hypersurface coefficient sheaves are separate steps. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace AWZ
namespace ExteriorSquare
variable {R L E Q : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]
  [AddCommGroup Q] [Module R Q]
  (f : L →ₗ[R] E) (g : E →ₗ[R] Q)

theorem second_filtration_zero (b : Module.Basis (Fin 1) R L) :
    (LinearMap.range f).exteriorPowerFiltration 2 2 = ⊥ := by
  have : Subsingleton (⋀[R]^2 L) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq 2 (by simp)
  change (LinearMap.range f).exteriorPowerFiltration (2 + 0) 2 = ⊥
  rw [Submodule.exteriorPowerFiltration_range_eq_range]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

variable {f g}

def inclusion (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) :
    (⋀[R]^1 L) ⊗[R] (⋀[R]^1 Q) →ₗ[R] ⋀[R]^2 E :=
  ((LinearMap.range f).exteriorPowerFiltration 2 2).quotEquivOfEqBot
    (second_filtration_zero f b) |>.toLinearMap.comp (hfg.exteriorPowerGradedMap hg 1 1)

theorem inclusion_injective [Module.Projective R Q]
    (hfg : Function.Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) (b : Module.Basis (Fin 1) R L) :
    Function.Injective (inclusion hfg hg b) :=
  (((LinearMap.range f).exteriorPowerFiltration 2 2).quotEquivOfEqBot
    (second_filtration_zero f b)).injective.comp
      (hfg.exteriorPowerGradedMap_injective hf hg 1 1)

theorem inclusion_tmul_map (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) (a : ⋀[R]^1 L) (z : ⋀[R]^1 E) :
    inclusion hfg hg b (a ⊗ₜ exteriorPower.map 1 g z) =
      f.exteriorPowerWedge 1 1 (a ⊗ₜ z) := by
  unfold inclusion
  rw [LinearMap.comp_apply, hfg.exteriorPowerGradedMap_tmul_map]
  exact Submodule.quotEquivOfEqBot_apply_mk _ _ _

theorem range_inclusion (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) :
    LinearMap.range (inclusion hfg hg b) =
      (LinearMap.range f).exteriorPowerFiltration 2 1 := by
  unfold inclusion
  rw [LinearMap.range_comp, hfg.range_exteriorPowerGradedMap]
  rw [← Submodule.map_comp]
  have hcomp :
      (((LinearMap.range f).exteriorPowerFiltration 2 2).quotEquivOfEqBot
        (second_filtration_zero f b)).toLinearMap.comp
          ((LinearMap.range f).exteriorPowerFiltration 2 2).mkQ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Submodule.quotEquivOfEqBot_apply_mk
      ((LinearMap.range f).exteriorPowerFiltration 2 2) (second_filtration_zero f b) x
  rw [hcomp, Submodule.map_id]

/-- The affine exterior-square sequence is short exact when its original
quotient is projective and the submodule has rank one. -/
theorem exact (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) :
    Function.Exact (inclusion hfg hg b) (exteriorPower.map 2 g) := by
  rw [LinearMap.exact_iff]
  rw [range_inclusion, TauCeti.exteriorPower.ker_map_of_surjective hg,
    hfg.linearMap_ker_eq]

theorem projection_surjective (hg : Function.Surjective g) :
    Function.Surjective (exteriorPower.map 2 g) := exteriorPower.map_surjective hg

def lineInclusion (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) : L ⊗[R] Q →ₗ[R] ⋀[R]^2 E :=
  (inclusion hfg hg b).comp
    (TensorProduct.congr (exteriorPower.oneEquiv R L).symm
      (exteriorPower.oneEquiv R Q).symm).toLinearMap

theorem lineInclusion_injective [Module.Projective R Q]
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) : Function.Injective (lineInclusion hfg hg b) :=
  (inclusion_injective hfg hf hg b).comp
    (TensorProduct.congr (exteriorPower.oneEquiv R L).symm
      (exteriorPower.oneEquiv R Q).symm).injective

theorem lineInclusion_tmul_map (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) (l : L) (z : E) :
    lineInclusion hfg hg b (l ⊗ₜ g z) = exteriorPower.ιMulti R 2 ![f l, z] := by
  have hn : (exteriorPower.oneEquiv R Q).symm (g z) =
      exteriorPower.map 1 g ((exteriorPower.oneEquiv R E).symm z) := by
    simp only [exteriorPower.oneEquiv_symm_apply, exteriorPower.map_apply_ιMulti,
      Function.comp_def]
  simp only [lineInclusion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.congr_tmul, hn, inclusion_tmul_map]
  simp only [LinearMap.exteriorPowerWedge, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.id_apply, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, Function.comp_def]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem lineInclusion_exact (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) :
    Function.Exact (lineInclusion hfg hg b) (exteriorPower.map 2 g) := by
  rw [LinearMap.exact_iff]
  unfold lineInclusion
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (TensorProduct.congr (exteriorPower.oneEquiv R L).symm
      (exteriorPower.oneEquiv R Q).symm).surjective)]
  exact (exact hfg hg b).linearMap_ker_eq

/-- A tensor with a rank-one first factor has a single pure representative;
the second factor may be lifted through any surjection. -/
theorem exists_tmul_basis_vector (hg : Function.Surjective g)
    (b : Module.Basis (Fin 1) R L) (t : L ⊗[R] Q) :
    ∃ z : E, t = b 0 ⊗ₜ g z := by
  induction t using TensorProduct.inductionOn with
  | tmul l q =>
    obtain ⟨z, hz⟩ := hg q
    refine ⟨(b.repr l 0) • z, ?_⟩
    have hl : (b.repr l 0) • b 0 = l := by simpa using b.sum_repr l
    rw [map_smul, hz, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hl]
  | add t₁ t₂ ht₁ ht₂ =>
    obtain ⟨z₁, hz₁⟩ := ht₁
    obtain ⟨z₂, hz₂⟩ := ht₂
    exact ⟨z₁ + z₂, by rw [map_add, TensorProduct.tmul_add, ← hz₁, ← hz₂]⟩

end ExteriorSquare
end AWZ

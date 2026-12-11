import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Linear-algebra steps in the long exact sequences and Hartogs argument.
No exact sequence of geometric sheaves is postulated in this file. -/
set_option autoImplicit false

namespace AWZ

section ExactSegment
variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

theorem exact_segment_dimension_bound (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hex : LinearMap.range f = LinearMap.ker g) :
    Module.finrank K B ≤ Module.finrank K A + Module.finrank K C := by
  have hn := g.finrank_range_add_finrank_ker
  rw [← hex] at hn
  have hf := f.finrank_range_le
  have hg := (LinearMap.range g).finrank_le
  omega

/-- The rank inequality actually used after inserting the two computed dimensions. -/
theorem exterior_square_rank_bound (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hex : LinearMap.range f = LinearMap.ker g) (r q : ℕ)
    (hA : Module.finrank K A = r)
    (hB : Module.finrank K B = q + r.choose 2) :
    q + r.choose 2 ≤ r + Module.finrank K C := by
  have h := exact_segment_dimension_bound f g hex
  omega

end ExactSegment

section Retractions
variable {K OY OU FY FU : Type*} [Field K]
  [AddCommGroup OY] [Module K OY] [AddCommGroup OU] [Module K OU]
  [AddCommGroup FY] [Module K FY] [AddCommGroup FU] [Module K FU]

/-- A splitting is transported across the two Hartogs comparison isomorphisms. -/
def transportedSplitting (α : OY ≃ₗ[K] OU) (β : FY ≃ₗ[K] FU)
    (σ : FU →ₗ[K] OU) : FY →ₗ[K] OY :=
  α.symm.toLinearMap.comp (σ.comp β.toLinearMap)

theorem transportedSplitting_retract (α : OY ≃ₗ[K] OU) (β : FY ≃ₗ[K] FU)
    (fY : OY →ₗ[K] FY) (fU : OU →ₗ[K] FU) (σ : FU →ₗ[K] OU)
    (hsquare : β.toLinearMap.comp fY = fU.comp α.toLinearMap)
    (hσ : σ.comp fU = LinearMap.id) :
    (transportedSplitting α β σ).comp fY = LinearMap.id := by
  ext x
  have hsq : β (fY x) = fU (α x) := by
    simpa using congrArg (fun f : OY →ₗ[K] FU => f x) hsquare
  have hret : σ (fU (α x)) = α x := by
    simpa using congrArg (fun f : OU →ₗ[K] OU => f (α x)) hσ
  change α.symm (σ (β (fY x))) = x
  rw [hsq, hret, α.symm_apply_apply]

theorem transportedSplitting_compatible (α : OY ≃ₗ[K] OU) (β : FY ≃ₗ[K] FU)
    (σ : FU →ₗ[K] OU) :
    α.toLinearMap.comp (transportedSplitting α β σ) = σ.comp β.toLinearMap := by
  ext x
  simp [transportedSplitting]

end Retractions
end AWZ

#print axioms AWZ.exact_segment_dimension_bound
#print axioms AWZ.transportedSplitting_retract

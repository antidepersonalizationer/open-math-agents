import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! The internal linear-algebra/Jacobian argument used for a hypersurface
linear in the projective-fiber coordinates. The final comparison with
scheme smoothness is a separate geometric obligation. No such comparison
is assumed as a field of the hypersurface definition. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AWZ
universe u v
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem exists_nonzero_annihilator (i j : ι) (hij : i ≠ j) (g : ι → K) :
    ∃ y : ι → K, y ≠ 0 ∧ ∑ k, g k * y k = 0 := by
  by_cases hi : g i = 0
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro h
      have he := congrFun h i
      simpa using he
    · simp [Pi.single_apply, mul_ite, hi]
  · let y : ι → K := Pi.single j (g i) - Pi.single i (g j)
    refine ⟨y, ?_, ?_⟩
    · intro h
      have he := congrFun h j
      have hji : j ≠ i := Ne.symm hij
      have hz : g i = 0 := by simpa [y, hji] using he
      exact hi hz
    · simp [y, Pi.single_apply, mul_sub, mul_ite, Finset.sum_sub_distrib]
      ring

/-- The Jacobian condition on the projective zero locus of
F(t,y)=sum f_i(t)y_i, expressed in any affine coordinate of the base P¹.
It tests all nonzero homogeneous fiber vectors. -/
def LinearFamilyJacobianCondition (f : ι → Polynomial K) : Prop :=
  ∀ (t : K) (y : ι → K), y ≠ 0 → (∑ i, (f i).eval t * y i) = 0 →
    (∃ i, (f i).eval t ≠ 0) ∨ (∑ i, (f i).derivative.eval t * y i) ≠ 0

/-- A common zero of all coefficients would produce a projective fiber
point at which every partial derivative vanishes. -/
theorem coefficients_no_common_zero (i j : ι) (hij : i ≠ j)
    (f : ι → Polynomial K) (h : LinearFamilyJacobianCondition f) (t : K) :
    ∃ k, (f k).eval t ≠ 0 := by
  by_contra! hz
  obtain ⟨y, hy, hderiv⟩ := exists_nonzero_annihilator i j hij
    (fun k => (f k).derivative.eval t)
  have hzero : (∑ k, (f k).eval t * y k) = 0 := by simp [hz]
  rcases h t y hy hzero with ⟨k, hk⟩ | hderiv'
  · exact hk (hz k)
  · exact hderiv' hderiv

end AWZ

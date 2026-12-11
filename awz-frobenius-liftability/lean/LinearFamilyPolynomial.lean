import LinearFamilyJacobian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The equation and its partial derivatives, used to apply the generic
Jacobian criterion to the fiber-linear projective family. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AWZ
universe u v
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

def linearFamilyEquation (f : ι → Polynomial K) : MvPolynomial (Option ι) K :=
  ∑ i, (f i).toMvPolynomial none * MvPolynomial.X (some i)

theorem pderiv_toMvPolynomial_base (f : Polynomial K) :
    MvPolynomial.pderiv (none : Option ι) (f.toMvPolynomial none) =
      f.derivative.toMvPolynomial none := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, Polynomial.derivative_X_pow]

theorem pderiv_toMvPolynomial_fiber (f : Polynomial K) (i : ι) :
    MvPolynomial.pderiv (some i) (f.toMvPolynomial (none : Option ι)) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow]

theorem eval_linearFamilyEquation (f : ι → Polynomial K) (t : K) (y : ι → K) :
    MvPolynomial.eval (fun z : Option ι => z.elim t y) (linearFamilyEquation f) =
      ∑ i, (f i).eval t * y i := by
  simp [linearFamilyEquation]

theorem eval_linearFamilyEquation_pderiv_base (f : ι → Polynomial K) (t : K) (y : ι → K) :
    MvPolynomial.eval (fun z : Option ι => z.elim t y)
      (MvPolynomial.pderiv none (linearFamilyEquation f)) =
        ∑ i, (f i).derivative.eval t * y i := by
  simp [linearFamilyEquation, MvPolynomial.pderiv_mul, pderiv_toMvPolynomial_base, mul_comm]

theorem eval_linearFamilyEquation_pderiv_fiber (f : ι → Polynomial K) (t : K) (y : ι → K) (i : ι) :
    MvPolynomial.eval (fun z : Option ι => z.elim t y)
      (MvPolynomial.pderiv (some i) (linearFamilyEquation f)) = (f i).eval t := by
  simp [linearFamilyEquation, MvPolynomial.pderiv_mul, pderiv_toMvPolynomial_fiber,
    MvPolynomial.pderiv_X, Pi.single_apply, mul_ite]

theorem linearFamilyJacobianCondition_of_raw (f : ι → Polynomial K)
    (h : ∀ (t : K) (y : ι → K), y ≠ 0 →
      MvPolynomial.eval (fun z : Option ι => z.elim t y) (linearFamilyEquation f) = 0 →
        ∃ j : Option ι, MvPolynomial.eval (fun z : Option ι => z.elim t y)
          (MvPolynomial.pderiv j (linearFamilyEquation f)) ≠ 0) :
    LinearFamilyJacobianCondition f := by
  intro t y hy hzero
  obtain ⟨j, hj⟩ := h t y hy ((eval_linearFamilyEquation f t y).trans hzero)
  cases j with
  | none => exact Or.inr (by simpa only [eval_linearFamilyEquation_pderiv_base] using hj)
  | some j => exact Or.inl ⟨j, by simpa only [eval_linearFamilyEquation_pderiv_fiber] using hj⟩

end AWZ

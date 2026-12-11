import Coordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! A genuine polynomial proof that the coordinate-open set used in the
rational-normal-curve construction meets the complement of every nonzero
hypersurface over an infinite field. This closes the choice-of-point step,
but does not formalize the scheme-theoretic pullback of divisor multiplicity. -/
set_option autoImplicit false
open scoped BigOperators

namespace AWZ

theorem exists_distinct_nonzero_point_off_polynomial
    {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (G : MvPolynomial ι K) (hG : G ≠ 0) :
    ∃ a : ι → K, MvPolynomial.eval a G ≠ 0 ∧
      (∀ i, a i ≠ 0) ∧ Function.Injective a := by
  classical
  let V : MvPolynomial ι K :=
    ∏ i : ι, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)
  let Q := G * (∏ i : ι, MvPolynomial.X i) * V
  have hV : V ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    exact Finset.ne_of_mem_erase hj (MvPolynomial.X_injective h).symm
  have hQ : Q ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hG ?_) hV
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact MvPolynomial.X_ne_zero i
  obtain ⟨a, ha⟩ : ∃ a : ι → K, MvPolynomial.eval a Q ≠ 0 := by
    by_contra h
    apply hQ
    apply MvPolynomial.funext
    intro a
    have hz : MvPolynomial.eval a Q = 0 := by
      by_contra hne
      exact h ⟨a, hne⟩
    simpa using hz
  have he : MvPolynomial.eval a G * (∏ i, a i) *
      (∏ i, ∏ j ∈ Finset.univ.erase i, (a i - a j)) ≠ 0 := by
    simpa [Q, V, MvPolynomial.eval_prod] using ha
  rcases mul_ne_zero_iff.mp he with ⟨hleft, hv⟩
  rcases mul_ne_zero_iff.mp hleft with ⟨hg, hcoords⟩
  refine ⟨a, hg, ?_, ?_⟩
  · intro i
    exact Finset.prod_ne_zero_iff.mp hcoords i (Finset.mem_univ i)
  · intro i j hij
    by_contra hne
    have hrow := Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ i)
    have hdiff := Finset.prod_ne_zero_iff.mp hrow j (by simp [Ne.symm hne])
    exact hdiff (sub_eq_zero.mpr hij)

/-- The explicit algebraic certificate behind the covering-curve argument.
All quantities are polynomials, field elements, evaluations and finite sums.
No unproved geometric theorem is hidden in the certificate. -/
theorem rational_normal_coordinate_certificate
    {K ι : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    (G : MvPolynomial ι K) (hG : G ≠ 0) :
    ∃ (a t : ι → K) (scale : K),
      MvPolynomial.eval a G ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
      Function.Injective t ∧ scale ≠ 0 ∧
      LinearIndependent K (lagrangePolynomial t) ∧
      (∀ i, (lagrangePolynomial t i).natDegree = Fintype.card ι - 1) ∧
      (∀ i, (lagrangePolynomial t i).eval 0 = scale * a i) := by
  obtain ⟨a, hGa, ha, hinj⟩ := exists_distinct_nonzero_point_off_polynomial G hG
  let t := fun i => -(a i)⁻¹
  have ht : Function.Injective t := reciprocal_parameters_injective a hinj
  exact ⟨a, t, ∏ i, (a i)⁻¹, hGa, ha, ht, reciprocal_scale_ne_zero a ha,
    lagrange_linearIndependent t ht, lagrange_natDegree t,
    lagrange_reciprocal_coverage a ha⟩

end AWZ

#print axioms AWZ.exists_distinct_nonzero_point_off_polynomial
#print axioms AWZ.rational_normal_coordinate_certificate

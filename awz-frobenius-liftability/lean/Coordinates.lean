import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Explicit coordinate identities in Propositions 4.1 and 4.3 and Lemma 4.2.
The statements are over arbitrary commutative rings or fields and therefore
include characteristic two. No geometric gluing assertion is assumed. -/
set_option autoImplicit false
open scoped BigOperators

namespace AWZ

section Normalization
variable {R : Type*} [CommRing R]

def minor (a b : R × R) : R := a.1 * b.2 - a.2 * b.1

def normalization (a b c v : R × R) : R × R :=
  (minor c b * (a.2 * v.1 - a.1 * v.2),
   minor c a * (b.2 * v.1 - b.1 * v.2))

theorem normalization_determinant (a b c : R × R) :
    (minor c b * a.2) * (-minor c a * b.1) -
      (-minor c b * a.1) * (minor c a * b.2) =
      minor c b * minor c a * minor a b := by
  simp only [minor]
  ring

theorem normalization_first (a b c : R × R) :
    normalization a b c a = (0, minor c a * minor a b) := by
  ext <;> simp only [normalization, minor] <;> ring

theorem normalization_second (a b c : R × R) :
    normalization a b c b = (-minor c b * minor a b, 0) := by
  ext <;> simp only [normalization, minor] <;> ring

theorem normalization_third (a b c : R × R) :
    normalization a b c c = (minor c a * minor c b, minor c a * minor c b) := by
  ext <;> simp only [normalization, minor] <;> ring

/-- The monoidal coordinates at the all-ones center. -/
theorem all_ones_blowup_chart (t z : R) :
    ((t - 1) * (-1) - 1, (z * t - 1) * (-1) - 1) = (-t, (-t) * z) := by
  -- Written without any inversion: division by -1 is multiplication by -1.
  ext <;> ring

end Normalization

section Sections
variable {K ι : Type*} [Field K] [DecidableEq ι]

def pluckerSection (J : Finset ι) (a b : ι → K) (j : ι) : K :=
  b j * ∏ i ∈ J.erase j, a i

/-- The elementary nonvanishing argument for the full family of Plücker sections.
The two hypotheses are precisely the two cases checked in the paper. -/
theorem plucker_sections_nonzero (J : Finset ι) (a b : ι → K)
    (hzero : ∀ j ∈ J, a j = 0 → b j ≠ 0 ∧ ∀ i ∈ J, i ≠ j → a i ≠ 0)
    (hnone : (∀ i ∈ J, a i ≠ 0) → ∃ j ∈ J, b j ≠ 0) :
    ∃ j ∈ J, pluckerSection J a b j ≠ 0 := by
  classical
  by_cases h : ∃ j ∈ J, a j = 0
  · rcases h with ⟨j, hj, hz⟩
    rcases hzero j hj hz with ⟨hb, ha⟩
    refine ⟨j, hj, mul_ne_zero hb ?_⟩
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact ha i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  · have ha : ∀ i ∈ J, a i ≠ 0 := by
      intro i hi hz
      exact h ⟨i, hi, hz⟩
    rcases hnone ha with ⟨j, hj, hb⟩
    refine ⟨j, hj, mul_ne_zero hb ?_⟩
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact ha i (Finset.mem_of_mem_erase hi)

end Sections

section RationalNormalCurves
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def lagrangePolynomial (t : ι → K) (i : ι) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))

theorem lagrange_eval (t : ι → K) (i : ι) (x : K) :
    (lagrangePolynomial t i).eval x = ∏ j ∈ Finset.univ.erase i, (x - t j) := by
  simp [lagrangePolynomial, Polynomial.eval_prod]

theorem lagrange_natDegree (t : ι → K) (i : ι) :
    (lagrangePolynomial t i).natDegree = Fintype.card ι - 1 := by
  rw [lagrangePolynomial, Polynomial.natDegree_prod_of_monic]
  · simp [Finset.card_erase_of_mem]
  · intro j hj
    exact Polynomial.monic_X_sub_C _

theorem lagrange_eval_other (t : ι → K) (i j : ι) (hij : i ≠ j) :
    (lagrangePolynomial t i).eval (t j) = 0 := by
  rw [lagrange_eval]
  apply Finset.prod_eq_zero_iff.mpr
  exact ⟨j, by simp [Ne.symm hij], sub_self _⟩

theorem lagrange_eval_self_ne_zero (t : ι → K) (ht : Function.Injective t) (i : ι) :
    (lagrangePolynomial t i).eval (t i) ≠ 0 := by
  rw [lagrange_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro hij
  exact Finset.ne_of_mem_erase hj (ht hij).symm

/-- This is an actual linear independence statement for polynomials, not an
axiom asserting that the displayed forms give a rational normal curve. -/
theorem lagrange_linearIndependent (t : ι → K) (ht : Function.Injective t) :
    LinearIndependent K (lagrangePolynomial t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (Polynomial.eval (t i)) hc
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_zero] at he
  have hsum : ∑ j, c j * (lagrangePolynomial t j).eval (t i) =
      c i * (lagrangePolynomial t i).eval (t i) := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      rw [lagrange_eval_other t j i hji]
      simp
    · simp
  rw [hsum] at he
  exact (mul_eq_zero.mp he).resolve_right (lagrange_eval_self_ne_zero t ht i)

omit [Fintype ι] [DecidableEq ι] in
theorem reciprocal_parameters_injective (a : ι → K) (ha : Function.Injective a) :
    Function.Injective (fun i => -(a i)⁻¹) := by
  intro i j h
  apply ha
  exact inv_injective (neg_injective h)

/-- Explicit coverage identity at [T:U]=[0:1], with a common nonzero scale. -/
theorem lagrange_reciprocal_coverage (a : ι → K) (ha : ∀ i, a i ≠ 0) (i : ι) :
    (lagrangePolynomial (fun j => -(a j)⁻¹) i).eval 0 =
      (∏ j, (a j)⁻¹) * a i := by
  rw [lagrange_eval]
  simp only [zero_sub, neg_neg]
  have hp := Finset.prod_erase_mul Finset.univ (fun j => (a j)⁻¹)
    (Finset.mem_univ i)
  calc
    (∏ j ∈ Finset.univ.erase i, (a j)⁻¹) =
        ((∏ j ∈ Finset.univ.erase i, (a j)⁻¹) * (a i)⁻¹) * a i := by
      rw [mul_assoc, inv_mul_cancel₀ (ha i), mul_one]
    _ = _ := by rw [hp]

omit [DecidableEq ι] in
theorem reciprocal_scale_ne_zero (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    (∏ j, (a j)⁻¹) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact inv_ne_zero (ha i)

end RationalNormalCurves
end AWZ

#print axioms AWZ.normalization_determinant
#print axioms AWZ.plucker_sections_nonzero
#print axioms AWZ.lagrange_linearIndependent
#print axioms AWZ.lagrange_reciprocal_coverage

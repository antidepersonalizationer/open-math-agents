import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! The polynomial root-counting step underlying Proposition 4.3. The
geometric construction of the pullback polynomial is a separate obligation. -/
set_option autoImplicit false
open scoped BigOperators

namespace AWZ

theorem sum_distinct_counts_le_card {K ι : Type*} [DecidableEq K] [Fintype ι]
    (r : Multiset K) (t : ι → K) (ht : Function.Injective t) :
    (∑ i, r.count (t i)) ≤ r.card := by
  classical
  let J := Finset.univ.image t
  have himage : (∑ i, r.count (t i)) = ∑ x ∈ J, r.count x := by
    symm
    exact Finset.sum_image (fun i hi j hj hij => ht hij)
  rw [himage]
  calc
    (∑ x ∈ J, r.count x) ≤ ∑ x ∈ J ∪ r.toFinset, r.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = r.card := by
      apply Multiset.sum_count_eq_card
      intro x hx
      exact Finset.mem_union_right J (Multiset.mem_toFinset.mpr hx)

theorem polynomial_multiplicity_budget {K ι : Type*} [Field K] [Fintype ι]
    (q : Polynomial K) (t : ι → K) (ht : Function.Injective t) (m : ℕ)
    (hm : ∀ i, m ≤ q.rootMultiplicity (t i)) :
    Fintype.card ι * m ≤ q.natDegree := by
  classical
  have hsum : (∑ i, m) ≤ ∑ i, q.rootMultiplicity (t i) :=
    Finset.sum_le_sum (fun i hi => hm i)
  have hcounts := sum_distinct_counts_le_card q.roots t ht
  simp only [Polynomial.count_roots] at hcounts
  have hdegree := Polynomial.card_roots' q
  simpa using hsum.trans (hcounts.trans hdegree)

/-- Finite roots plus the order at infinity give the contradiction. This
checks the univariate step with genuine polynomials and genuine root
multiplicities, rather than replacing them with unrelated natural numbers. -/
theorem no_polynomial_with_blowup_budget {K : Type*} [Field K] {d p : ℕ}
    (hd : 2 ≤ d) (hp : 2 ≤ p) (q : Polynomial K)
    (t : Fin (d + 1) → K) (ht : Function.Injective t)
    (hm : ∀ i, d * (p - 1) ≤ q.rootMultiplicity (t i))
    (hInfinity : q.natDegree + d * (p - 1) ≤ d * (d + 1) * (p - 1)) : False := by
  have hb := polynomial_multiplicity_budget q t ht (d * (p - 1)) hm
  simp only [Fintype.card_fin] at hb
  have hpos : 0 < d * (p - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

end AWZ

#print axioms AWZ.polynomial_multiplicity_budget
#print axioms AWZ.no_polynomial_with_blowup_budget

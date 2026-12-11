import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Checked numerical arguments from main.tex, SHA256
a115539f962190a501f4b1e06cd9fa3821ad8c80baabae4bc65fad1259cec0a4.
These theorems concern natural numbers, finite sets and binomial coefficients.
They do not assert that the cohomology groups of an actual scheme have the
dimensions appearing in the manuscript. There are no admitted results here.
-/

set_option autoImplicit false

namespace AWZ

open scoped BigOperators

theorem two_mul_choose_two (n : ℕ) :
    2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  norm_num [Nat.descFactorial_succ, show n + 2 - 1 = n + 1 by omega] at h
  nlinarith

theorem six_mul_choose_three (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  norm_num [Nat.descFactorial_succ, Nat.factorial,
    show n + 3 - 1 = n + 2 by omega,
    show n + 3 - 2 = n + 1 by omega] at h
  nlinarith

/-- The integer form of the lower bound in Lemma 3.2(a). -/
theorem bidegree_case_a {m a b : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    a * ((m + 1)^2 + 1) + 3 ≤ 2 * a * (m + b).choose b := by
  have hc := Nat.choose_le_choose m (show m + 2 ≤ m + b by omega)
  rw [Nat.choose_symm_add, Nat.choose_symm_add] at hc
  have htwo := two_mul_choose_two m
  have hmul := Nat.mul_le_mul_left (2 * a) hc
  have ham : 3 ≤ a * m := by nlinarith
  nlinarith

/-- Positivity in Lemma 3.2(b), independent of the cohomology calculation. -/
theorem bidegree_case_b {m a b : ℕ} (ha : 2 ≤ a) (hb : m ≤ b) :
    0 < (a - 1) * b.choose m := by
  exact Nat.mul_pos (by omega) (Nat.choose_pos hb)

/-- The exact cubic identity in Lemma 3.2(c), with no truncated subtraction. -/
theorem delta_three_identity (s : ℕ) :
    4 * (2 * s + 6).choose 3 =
      6 * (s + 3).choose 3 + 8 * (s + 4).choose 3 +
        3 * s^3 + 22 * s^2 + 53 * s + 42 := by
  have h₁ := six_mul_choose_three (2 * s + 3)
  have h₂ := six_mul_choose_three s
  have h₃ := six_mul_choose_three (s + 1)
  nlinarith

theorem delta_three_positive (s : ℕ) :
    3 * (s + 3).choose 3 + 4 * (s + 4).choose 3 <
      2 * (2 * s + 6).choose 3 := by
  have h := delta_three_identity s
  nlinarith [sq_nonneg (s : ℤ)]

/-- The analogous surface calculation from Corollary 3.3. -/
theorem delta_two_identity (s : ℕ) :
    2 * (2 * s + 4).choose 2 =
      3 * (s + 2).choose 2 + 3 * (s + 3).choose 2 + s^2 + 2 * s := by
  have h₁ := two_mul_choose_two (2 * s + 2)
  have h₂ := two_mul_choose_two s
  have h₃ := two_mul_choose_two (s + 1)
  nlinarith

theorem exponential_bound {m : ℕ} (hm : 4 ≤ m) :
    (m + 4) * 2^m < 2 * 3^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have hpos : 0 < 2^m := by positivity
    nlinarith

/-- The factor-by-factor comparison in the manuscript; weak inequality suffices. -/
theorem ascending_factorial_comparison {m s : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s)
    (k : ℕ) (hk : k ≤ m) :
    3^k * (s + 2).ascFactorial k ≤
      2^k * (m + 2 * s + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hfactor : 3 * (s + 2 + k) ≤ 2 * (m + 2 * s + 1 + k) := by omega
    have hprod := Nat.mul_le_mul hfactor hprev
    simpa [pow_succ, Nat.ascFactorial_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using hprod

theorem binomial_ratio_bound {m s : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s) :
    3^m * (m + s + 1).choose m ≤ 2^m * (2 * m + 2 * s).choose m := by
  have h := ascending_factorial_comparison hm hs m le_rfl
  rw [show s + 2 = (s + 1) + 1 by omega,
    Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose] at h
  rw [show s + 1 + m = m + s + 1 by omega,
    show m + 2 * s + m = 2 * m + 2 * s by omega] at h
  have h' : m.factorial * (3^m * (m + s + 1).choose m) ≤
      m.factorial * (2^m * (2 * m + 2 * s).choose m) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (Nat.factorial_pos m)

/-- Positivity of the complete binomial expression for every m ≥ 4, s ≥ 1. -/
theorem delta_large_positive {m s : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s) :
    3 * (m + s).choose m + (m + 1) * (m + s + 1).choose m <
      2 * (2 * m + 2 * s).choose m := by
  have hr := binomial_ratio_bound hm hs
  have he := exponential_bound hm
  have hc : 0 < (m + s + 1).choose m := Nat.choose_pos (by omega)
  have hp : 0 < 2^m := by positivity
  have hm₁ := Nat.mul_lt_mul_of_pos_right he hc
  have hm₂ := Nat.mul_le_mul_left 2 hr
  have hcancel : (m + 4) * (m + s + 1).choose m <
      2 * (2 * m + 2 * s).choose m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^m)
    nlinarith
  have hmono := Nat.choose_le_choose m (show m + s ≤ m + s + 1 by omega)
  nlinarith

theorem bidegree_case_c {m s : ℕ} (hm : 3 ≤ m) (hs : 1 ≤ s) :
    3 * (m + s).choose m + (m + 1) * (m + s + 1).choose m <
      2 * (2 * m + 2 * s).choose m := by
  by_cases h : m = 3
  · subst m
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using
      delta_three_positive s
  · exact delta_large_positive (by omega) hs

theorem card_lt_choose_two {r : ℕ} (hr : 4 ≤ r) : r < r.choose 2 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change r + 1 < r + r.choose 2
    omega

/-- The complete combinatorial elimination in the exterior-square obstruction. -/
theorem ambient_obstruction_classification {r : ℕ} (hr : 1 ≤ r)
    (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) (hM : 4 ≤ ∑ i, m i)
    (hB : (Finset.univ.filter (fun i => 2 ≤ m i)).card + r.choose 2 ≤ r) :
    r = 1 ∨ (r = 2 ∧ ∃ i, m i = 1) := by
  classical
  have hr3 : r ≤ 3 := by
    by_contra h
    have hc := card_lt_choose_two (show 4 ≤ r by omega)
    omega
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  by_cases hr2 : r = 2
  · right
    refine ⟨hr2, ?_⟩
    by_contra hnone
    have hall : ∀ i, 2 ≤ m i := by
      intro i
      have hne : m i ≠ 1 := by intro h; exact hnone ⟨i, h⟩
      have := hm i
      omega
    have hcard : (Finset.univ.filter (fun i => 2 ≤ m i)).card = r := by
      simp [hall]
    rw [hcard, hr2] at hB
    norm_num at hB
  · have hr_eq : r = 3 := by omega
    have hcard : (Finset.univ.filter (fun i => 2 ≤ m i)).card = 0 := by
      have hc : r.choose 2 = 3 := by rw [hr_eq]; decide
      omega
    have hsmall : ∀ i, m i = 1 := by
      intro i
      have hnot : ¬ 2 ≤ m i := by
        intro hi
        have hmem : i ∈ Finset.univ.filter (fun i => 2 ≤ m i) := by simp [hi]
        rw [Finset.card_eq_zero.mp hcard] at hmem
        exact Finset.notMem_empty i hmem
      have := hm i
      omega
    have hsum : ∑ i, m i = r := by simp [hsmall]
    omega

theorem surviving_pair {a b : ℕ} (hM : 4 ≤ a + b) (h : a = 1 ∨ b = 1) :
    (a = 1 ∧ 3 ≤ b) ∨ (b = 1 ∧ 3 ≤ a) := by omega

/-- The degree/vanishing-order contradiction in Proposition 4.3. -/
theorem blowup_degree_contradiction {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    d * (d + 1) * (p - 1) < d * (d + 2) * (p - 1) := by
  have hpositive : 0 < d * (p - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- A homogeneous section of degree D, of multiplicity m at d+2 points,
cannot restrict nontrivially to a degree-d rational normal curve when
(d+2)m > dD. This is only the numerical step, not a scheme-theoretic assertion. -/
theorem impossible_section_budget {d p D m : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    (hD : D = (d + 1) * (p - 1)) (hm : d * (p - 1) ≤ m)
    (hrestriction : (d + 2) * m ≤ d * D) : False := by
  have h := blowup_degree_contradiction hd hp
  have hmul := Nat.mul_le_mul_left (d + 2) hm
  subst D
  nlinarith

end AWZ

#print axioms AWZ.bidegree_case_a
#print axioms AWZ.bidegree_case_b
#print axioms AWZ.bidegree_case_c
#print axioms AWZ.ambient_obstruction_classification
#print axioms AWZ.impossible_section_budget

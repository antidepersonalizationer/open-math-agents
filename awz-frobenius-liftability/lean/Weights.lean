import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Numerical GIT statements. No geometric quotient is defined in this file. -/
set_option autoImplicit false
open scoped BigOperators

namespace AWZ

theorem maximal_pair_sum {n : ℕ} (w : Fin (n + 2) → ℚ) (hw : Antitone w)
    (i j : Fin (n + 2)) (hij : i ≠ j) : w i + w j ≤ w 0 + w 1 := by
  by_cases hi : i = 0
  · subst i
    have hj : (1 : Fin (n + 2)) ≤ j := by
      have hj0 : j ≠ 0 := Ne.symm hij
      have : j.val ≠ 0 := by intro h; exact hj0 (Fin.ext h)
      change 1 ≤ j.val
      omega
    linarith [hw hj]
  · have hi1 : (1 : Fin (n + 2)) ≤ i := by
      have : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
      change 1 ≤ i.val
      omega
    have h₁ := hw hi1
    have h₂ := hw (show (0 : Fin (n + 2)) ≤ j from Fin.zero_le j)
    linarith

/-- An unstable subset has at least three labels when singletons and pairs
have weight strictly below the stability threshold. -/
theorem unstable_card_at_least_three {ι : Type*} [DecidableEq ι]
    (w : ι → ℚ) (H : ℚ) (hH : 0 < H)
    (hs : ∀ i, w i < H) (hp : ∀ i j, i ≠ j → w i + w j < H)
    (I : Finset ι) (hI : H < ∑ i ∈ I, w i) : 3 ≤ I.card := by
  by_contra h
  have hcard : I.card ≤ 2 := by omega
  by_cases hzero : I.card = 0
  · have := Finset.card_eq_zero.mp hzero
    subst I
    simp only [Finset.sum_empty] at hI
    linarith
  by_cases hone : I.card = 1
  · rcases Finset.card_eq_one.mp hone with ⟨i, rfl⟩
    simp only [Finset.sum_singleton] at hI
    have := hs i
    linarith
  · have htwo : I.card = 2 := by omega
    rcases Finset.card_eq_two.mp htwo with ⟨i, j, hij, rfl⟩
    rw [Finset.sum_pair hij] at hI
    have := hp i j hij
    linarith

/-- The four-label case cannot lie in a non-toric numerical chamber. -/
theorem four_point_heavy_pair (a b c d : ℚ) (hac : c ≤ a) (hbd : d ≤ b)
    (hwall : 2 * (a + b) ≠ a + b + c + d) :
    a + b + c + d < 2 * (a + b) := by
  by_contra h
  apply hwall
  linarith

theorem heavy_pair_tail (a b tail H : ℚ) (htotal : a + b + tail = 2 * H)
    (hpair : H < a + b) : tail < H := by linarith

theorem chamber_dichotomy (pair total : ℚ) (hwall : 2 * pair ≠ total) :
    2 * pair < total ∨ total < 2 * pair := lt_or_gt_of_ne hwall

/-- n is the excess over the first non-toric case, so there are n+5 labels. -/
def specialWeight (n : ℕ) (i : Fin (n + 5)) : ℕ :=
  if i = 0 then 4 * n + 6 else 4

theorem specialWeight_sum (n : ℕ) (I : Finset (Fin (n + 5))) :
    ∑ i ∈ I, specialWeight n i =
      4 * I.card + if (0 : Fin (n + 5)) ∈ I then 4 * n + 2 else 0 := by
  classical
  calc
    ∑ i ∈ I, specialWeight n i = ∑ i ∈ I, (4 + if i = 0 then 4 * n + 2 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [specialWeight]
      split_ifs <;> omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Nat.mul_comm]

theorem specialWeight_total (n : ℕ) : ∑ i, specialWeight n i = 8 * n + 22 := by
  rw [specialWeight_sum]
  simp
  omega

theorem specialWeight_positive (n : ℕ) (i : Fin (n + 5)) : 0 < specialWeight n i := by
  simp only [specialWeight]
  split_ifs <;> omega

theorem specialWeight_no_wall (n : ℕ) (I : Finset (Fin (n + 5))) :
    ∑ i ∈ I, specialWeight n i ≠ 4 * n + 11 := by
  rw [specialWeight_sum]
  split_ifs <;> omega

/-- Exact unstable-subset classification (equation bn-stability in the paper). -/
theorem specialWeight_unstable_iff (n : ℕ) (I : Finset (Fin (n + 5))) :
    (4 * n + 11 < ∑ i ∈ I, specialWeight n i) ↔
      ((0 : Fin (n + 5)) ∈ I ∧ 3 ≤ I.card) ∨
      ((0 : Fin (n + 5)) ∉ I ∧ n + 3 ≤ I.card) := by
  classical
  rw [specialWeight_sum]
  by_cases h : (0 : Fin (n + 5)) ∈ I
  · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false]
    omega
  · simp only [h, ite_false, false_and, not_false_eq_true, true_and, false_or]
    omega

theorem specialWeight_pair_is_light (n : ℕ) :
    specialWeight n 0 + specialWeight n 1 < 4 * n + 11 := by
  norm_num [specialWeight]

end AWZ

#print axioms AWZ.unstable_card_at_least_three
#print axioms AWZ.specialWeight_unstable_iff
#print axioms AWZ.specialWeight_no_wall

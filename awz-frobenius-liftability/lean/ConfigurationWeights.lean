import ConfigurationQuotient
import Weights

/-! The paper's admissible polarizations, with m+4 labels. The record
contains only the numerical hypotheses, no geometric conclusions. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AWZ.Geometry

structure ConfigurationPolarization (m : ℕ) where
  weight : Fin (m + 4) → ℕ
  positive : ∀ i, 0 < weight i
  ordered : Antitone weight
  even : Even (∑ i, weight i)
  firstSmall : 2 * weight 0 < ∑ i, weight i
  noWall : ∀ I : Finset (Fin (m + 4)), 2 * ∑ i ∈ I, weight i ≠ ∑ i, weight i

namespace ConfigurationPolarization
variable {m : ℕ} (W : ConfigurationPolarization m)

def total : ℕ := ∑ i, W.weight i
def HeavyPair : Prop := W.total < 2 * (W.weight 0 + W.weight 1)
def LightPair : Prop := 2 * (W.weight 0 + W.weight 1) < W.total

theorem total_pos : 0 < W.total := by
  exact Finset.sum_pos (fun i _ => W.positive i) Finset.univ_nonempty

theorem twice_half_total : 2 * (W.total / 2) = W.total := by
  obtain ⟨s, hs⟩ := W.even
  change W.total = s + s at hs
  omega

theorem weight_lt_half (i : Fin (m + 4)) : W.weight i < W.total / 2 := by
  have h := W.ordered (Fin.zero_le i)
  have hfirst := W.firstSmall
  change 2 * W.weight 0 < W.total at hfirst
  have heven := W.twice_half_total
  omega

theorem singleton_small (i : Fin (m + 4)) : 2 * W.weight i < W.total := by
  have h := W.ordered (Fin.zero_le i)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h) W.firstSmall

theorem pair_small (hlight : W.LightPair) (i j : Fin (m + 4)) (hij : i ≠ j) :
    2 * (W.weight i + W.weight j) < W.total := by
  have hsorted : Antitone (fun k : Fin (m + 4) => (W.weight k : ℚ)) := by
    intro a b hab
    change (W.weight b : ℚ) ≤ (W.weight a : ℚ)
    exact_mod_cast W.ordered hab
  have h := AWZ.maximal_pair_sum (n := m + 2) (fun k => (W.weight k : ℚ)) hsorted i j hij
  have hnat : W.weight i + W.weight j ≤ W.weight 0 + W.weight 1 := by exact_mod_cast h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnat) hlight

theorem pair_not_wall : 2 * (W.weight 0 + W.weight 1) ≠ W.total := by
  have h := W.noWall {0, 1}
  have hne : (0 : Fin (m + 4)) ≠ 1 := by
    simp
  simpa only [Finset.sum_pair hne, total] using h

theorem chamber_dichotomy : W.HeavyPair ∨ W.LightPair := by
  exact (lt_or_gt_of_ne W.pair_not_wall).symm

theorem light_at_least_five (hlight : W.LightPair) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst m
  have h02 := W.ordered (show (0 : Fin 4) ≤ 2 by decide)
  have h13 := W.ordered (show (1 : Fin 4) ≤ 3 by decide)
  unfold LightPair total at hlight
  simp [Fin.sum_univ_four] at hlight
  omega

theorem heavy_subset_card (hlight : W.LightPair) (I : Finset (Fin (m + 4)))
    (hI : W.total < 2 * ∑ i ∈ I, W.weight i) : 3 ≤ I.card := by
  have hpos : (0 : ℚ) < (W.total : ℚ) / 2 := by exact div_pos (by exact_mod_cast W.total_pos) (by norm_num)
  apply AWZ.unstable_card_at_least_three (fun i => (W.weight i : ℚ)) ((W.total : ℚ) / 2) hpos
  · intro i
    have h : (2 : ℚ) * W.weight i < W.total := by exact_mod_cast W.singleton_small i
    linarith
  · intro i j hij
    have h : (2 : ℚ) * (W.weight i + W.weight j) < W.total := by exact_mod_cast W.pair_small hlight i j hij
    linarith
  · have h : (W.total : ℚ) < 2 * ∑ i ∈ I, (W.weight i : ℚ) := by exact_mod_cast hI
    linarith

theorem heavy_subset_card_two (I : Finset (Fin (m + 4)))
    (hI : W.total < 2 * ∑ i ∈ I, W.weight i) : 2 ≤ I.card := by
  by_contra hcard
  have hc : I.card ≤ 1 := by omega
  rcases Finset.card_le_one.mp hc with h
  by_cases he : I.Nonempty
  · obtain ⟨i, hi⟩ := he
    have hsingle : I = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨hi, fun j hj => h j hj i hi⟩
    rw [hsingle, Finset.sum_singleton] at hI
    have hs := W.singleton_small i
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp he
    simp [he] at hI

end ConfigurationPolarization
end AWZ.Geometry

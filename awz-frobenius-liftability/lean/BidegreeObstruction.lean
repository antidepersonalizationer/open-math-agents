import BidegreeLowCase
import BidegreeHighCase
import BidegreeSteepCase

/-! Complete Lemma 3.2. This combines the three checked geometric
cases and records the manuscript's lower bounds without ambiguous
truncated subtraction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {m a b : ℕ}
variable (H : MultiprojectiveHypersurface K ![1, m] ![a, b])

theorem bidegree_low_linear_gain (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) (hbm : b ≤ m) :
    a * m ≤ Module.finrank K (Cohomology
      (bottSheaf H.structureMap (m - 1) (H.twist ![1, (m : ℤ) - (b : ℤ) + 1])) 1) + 2 := by
  have hc := Nat.choose_le_choose m (show m + 2 ≤ m + b by omega)
  rw [Nat.choose_symm_add (a := m) (b := 2)] at hc
  have htwo := AWZ.two_mul_choose_two m
  have hmul := Nat.mul_le_mul_left (2 * a) hc
  have hbound := H.bidegree_low_cohomology_bound hm ha hb hbm
  nlinarith

theorem bidegree_low_positive (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) (hbm : b ≤ m) :
    1 ≤ Module.finrank K (Cohomology
      (bottSheaf H.structureMap (m - 1) (H.twist ![1, (m : ℤ) - (b : ℤ) + 1])) 1) := by
  have h := H.bidegree_low_linear_gain hm ha hb hbm
  have ham : 3 ≤ a * m := by nlinarith
  omega

theorem bidegree_low_lower_bound (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) (hbm : b ≤ m) :
    2 * a * (m + b).choose m - (a * ((m + 1)^2 + 1) + 2) ≤
      Module.finrank K (Cohomology
        (bottSheaf H.structureMap (m - 1) (H.twist ![1, (m : ℤ) - (b : ℤ) + 1])) 1) := by
  have h := H.bidegree_low_cohomology_bound hm ha hb hbm
  omega

theorem bidegree_not_bott (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ¬ BottVanishing H.structureMap := by
  by_cases hbm : b ≤ m
  · exact H.bidegree_low_not_bott hm ha hb hbm
  · by_cases ha₁ : a = 1
    · subst a
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ b by omega)
      exact H.bidegree_steep_not_bott hm (by omega)
    · exact H.bidegree_high_not_bott hm (by omega) (by omega)

end AWZ.Geometry.MultiprojectiveHypersurface

import MultiTwist
import Mathlib.Tactic

/-! The manuscript's canonical-divisor calculation, independently of
the generic geometric references providing that canonical divisor. -/
set_option autoImplicit false
open scoped BigOperators
namespace AWZ

theorem compatible_exceptional_class {G ι : Type*} [CommGroup G] [Fintype ι]
    (H : G) (E : ι → G) (d p : ℕ) (hp : 1 ≤ p) :
    (H ^ (-(d : ℤ) - 1) * ∏ i, E i ^ (-((d : ℤ) - 1))) ^ (1 - (p : ℤ)) *
      (∏ i, E i ^ ((p : ℤ) - 1)) =
        H ^ (((d + 1) * (p - 1) : ℕ) : ℤ) *
          ∏ i, E i ^ ((d * (p - 1) : ℕ) : ℤ) := by
  simp only [mul_zpow, Finset.prod_zpow]
  rw [mul_assoc]
  congr 1
  · rw [← zpow_mul]
    congr 1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hp, Nat.cast_one]
    ring
  · rw [← zpow_mul, ← zpow_add]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
    ring

end AWZ

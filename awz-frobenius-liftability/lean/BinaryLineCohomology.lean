import BidegreeAmbient
import TangentCohomology

/-! Ordinary and vanishing cohomology of the line bundles used in the
remaining two cases. All finite sums are evaluated in Lean. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

theorem binary_nonnegative_line_hodge (m : ℕ) (hm : 1 ≤ m) (a b q : ℕ) :
    hodgeNumber K (multiprojectiveOver K ![1, m])
      (multiTwist K ![1, m] ![(a : ℤ), (b : ℤ)]) 0 q =
        if q = 0 then (a + 1) * (m + b).choose m else 0 := by
  rw [External.hodge_kunneth_binary]
  change (∑ i ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (q + 1),
    hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (a : ℤ)) i j *
      hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m (b : ℤ)) (0 - i) (q - j)) = _
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
  simp_rw [External.projective_line_nonnegative K 1 (by omega) a,
    External.projective_line_nonnegative K m hm b]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.choose_one_right, Nat.add_comm, mul_ite]

theorem binary_negative_first_zero (m : ℕ) (q : ℕ) (b : ℤ) :
    hodgeNumber K (multiprojectiveOver K ![1, m])
      (multiTwist K ![1, m] ![-1, b]) 0 q = 0 := by
  rw [External.hodge_kunneth_binary]
  change (∑ i ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (q + 1),
    hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (-1)) i j *
      hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m b) (0 - i) (q - j)) = _
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
  apply Finset.sum_eq_zero
  intro j hj
  rw [External.projective_line_negative K 1 (by omega) (-1) (by omega) j]
  norm_num

theorem binary_tangent_kernel_low_zero (m b q : ℕ) (hm : 3 ≤ m) (hb : 1 ≤ b) (hq : q ≤ 1) :
    Module.finrank K (Cohomology
      (ambientTangentTwistBundle K ![1, m] ![-1, -(b : ℤ)]).obj q) = 0 := by
  rw [External.tangent_kunneth_binary]
  apply Finset.sum_eq_zero
  intro j hj
  have hsmall : q - j < m := by omega
  rw [negative_twisted_hodge_zero K m (by omega) (-(b : ℤ)) (by omega) 0 (by omega)
    (q - j) hsmall]
  have hz : hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (-1)) 0 j = 0 := by
    rw [External.projective_line_negative K 1 (by omega) (-1) (by omega) j]
    norm_num
  simp only [hz, zero_mul, mul_zero, add_zero]

end AWZ.Geometry

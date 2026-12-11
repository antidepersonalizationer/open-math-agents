import BinaryLineCohomology

/-! The two actual ambient tangent dimensions and the low-degree
vanishings used in Lemma 3.2(a),(c). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

theorem binary_nonnegative_line_dimension (m : ℕ) (hm : 1 ≤ m) (a b : ℕ) :
    Module.finrank K (Cohomology (multiTwist K ![1, m] ![(a : ℤ), (b : ℤ)]).obj 0) =
      (a + 1) * (m + b).choose m := by
  have h := binary_nonnegative_line_hodge K m hm a b 0
  simp only [ite_eq_left rfl] at h
  exact (cohomologyBaseLinearEquivOfIso K
    (bottSheafZeroIso K (multiprojectiveOver K ![1, m]).hom _) 0).finrank_eq.symm.trans h

theorem binary_nonnegative_line_vanishing (m : ℕ) (hm : 1 ≤ m) (a b q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology (multiTwist K ![1, m] ![(a : ℤ), (b : ℤ)]).obj q) := by
  apply multiLine_vanishing
  rw [binary_nonnegative_line_hodge K m hm a b q, ite_eq_right (by omega)]

theorem ambient_tangent_horizontal_h0 (m a : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (Cohomology
      (ambientTangentTwistBundle K ![1, m] ![(a : ℤ), 0]).obj 0) =
        (a + 1) * (m + 1)^2 + 2 := by
  have hT := projective_tangent_untwisted_h0 K m hm
  have hzero := External.projective_line_nonnegative K m hm 0 0
  simp only [Nat.cast_zero, ite_eq_left rfl, Nat.add_zero, Nat.choose_self] at hzero
  have h := External.tangent_kunneth_binary K m (a : ℤ) 0 0
  change Module.finrank K (Cohomology
    (ambientTangentTwistBundle K ![1, m] ![(a : ℤ), 0]).obj 0) =
    ∑ j ∈ Finset.range (0 + 1),
      (hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 ((a : ℤ) + 2)) 0 j *
        hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m 0) 0 (0 - j) +
      hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (a : ℤ)) 0 j *
        Module.finrank K (Cohomology (projectiveTangentTwistBundle K m 0).obj (0 - j))) at h
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self] at h
  rw [show (a : ℤ) + 2 = ((a + 2 : ℕ) : ℤ) by omega,
    External.projective_line_nonnegative K 1 (by omega) (a + 2) 0,
    hzero,
    External.projective_line_nonnegative K 1 (by omega) a 0] at h
  simp only [ite_true, Nat.choose_one_right, Nat.add_zero, Nat.choose_self,
    mul_one, Nat.sub_self] at h
  norm_num only at h
  change Module.finrank K (Cohomology
    (ambientTangentTwistBundle K ![1, m] ![(a : ℤ), 0]).obj 0) =
      (1 + (a + 2)) + (1 + a) *
        Module.finrank K (Cohomology (projectiveTangentTwistBundle K m 0).obj 0) at h
  nlinarith

theorem ambient_tangent_vertical_h0 (m s : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (Cohomology
      (ambientTangentTwistBundle K ![1, m] ![0, (s : ℤ)]).obj 0) + (m + s).choose m =
        3 * (m + s).choose m + (m + 1) * (m + (s + 1)).choose m := by
  have hT := projective_tangent_h0 K m hm s
  have htwo := External.projective_line_nonnegative K 1 (by omega) 2 0
  norm_num at htwo
  have hzero := External.projective_line_nonnegative K 1 (by omega) 0 0
  norm_num at hzero
  have h := External.tangent_kunneth_binary K m 0 (s : ℤ) 0
  change Module.finrank K (Cohomology
    (ambientTangentTwistBundle K ![1, m] ![0, (s : ℤ)]).obj 0) =
    ∑ j ∈ Finset.range (0 + 1),
      (hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (0 + 2)) 0 j *
        hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m (s : ℤ)) 0 (0 - j) +
      hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 0) 0 j *
        Module.finrank K (Cohomology (projectiveTangentTwistBundle K m (s : ℤ)).obj (0 - j))) at h
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self] at h
  norm_num only at h
  rw [htwo,
    External.projective_line_nonnegative K m hm s 0,
    hzero] at h
  norm_num only [ite_true, Nat.choose_one_right, Nat.choose_self, one_mul] at h
  change Module.finrank K (Cohomology
    (ambientTangentTwistBundle K ![1, m] ![0, (s : ℤ)]).obj 0) =
      3 * (m + s).choose m +
        Module.finrank K (Cohomology (projectiveTangentTwistBundle K m (s : ℤ)).obj 0) at h
  omega

theorem ambient_tangent_kernel_subsingleton (m b q : ℕ)
    (hm : 3 ≤ m) (hb : 1 ≤ b) (hq : q ≤ 1) :
    Subsingleton (Cohomology
      (ambientTangentTwistBundle K ![1, m] ![-1, -(b : ℤ)]).obj q) := by
  have : IsProper (multiprojectiveSpace K ![1, m] ↘ fieldBase K) :=
    multiprojective_proper K ![1, m]
  have := finite_cohomology_of_isProper K
    (ambientTangentTwistBundle K ![1, m] ![-1, -(b : ℤ)]).obj q
  exact Module.finrank_zero_iff.mp (binary_tangent_kernel_low_zero K m b q hm hb hq)

end AWZ.Geometry

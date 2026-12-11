import ProjectiveLineDimensions
import MultiprojectiveCohomology

/-! Ambient calculations used in Lemma 3.2. These are deductions from
the cited factorwise Euler and Künneth formulas. No hypersurface
cohomology dimension or manuscript-specific inequality is admitted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

theorem projective_cotangent_minus_one_zero (n : ℕ) (hn : 2 ≤ n) (q : ℕ) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n (-1)) 1 q = 0 := by
  let E := (External.projective_euler_exists K n (-1)).some
  let S := ShortComplex.mk E.f E.g E.zero
  have hv (j : ℕ) : Subsingleton (Cohomology S.X₂ j) := by
    letI : ∀ _ : Fin (n + 1), Subsingleton
        (Cohomology (projectiveTwist K n (-1 - 1)).obj j) :=
      fun _ => line_cohomology_small_negative K n (by omega) _ (by omega) (by omega) j
    exact (cohomologyBiproductLinearEquiv K
      (fun _ : Fin (n + 1) => (projectiveTwist K n (-1 - 1)).obj) j).injective.subsingleton
  apply (hodgeNumber_zero_iff K _ _ 1 q).mpr
  rcases q with _ | q
  · have := hv 0
    have : Mono E.f := E.shortExact.mono_f
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_injective E.f).subsingleton
  · exact TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁ E.shortExact
      q (q + 1) rfl
      (line_cohomology_small_negative K n (by omega) (-1) (by omega) (by omega) q)
      (hv (q + 1))

theorem binary_hodge_zero_of_right (m : Fin 2 → ℕ) (a : Fin 2 → ℤ) (p q : ℕ)
    (h : ∀ i j : ℕ, i ≤ p → j ≤ q →
      hodgeNumber K (projectiveSpaceOver K (m 1))
        (projectiveTwist K (m 1) (a 1)) i j = 0) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q = 0 := by
  rw [External.hodge_kunneth_binary]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [h _ _ (Nat.sub_le _ _) (Nat.sub_le _ _), mul_zero]

theorem binary_minus_one_hodge_zero (m : ℕ) (hm : 2 ≤ m) (p : ℕ) (hp : p ≤ 1) (q : ℕ) :
    hodgeNumber K (multiprojectiveOver K ![1, m])
      (multiTwist K ![1, m] ![0, -1]) p q = 0 := by
  apply binary_hodge_zero_of_right
  intro i j hi hj
  change hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m (-1)) i j = 0
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · apply (hodgeNumber_zero_iff K _ _ 0 j).mpr
    have hv := line_cohomology_small_negative K m (by omega) (-1) (by omega) (by omega) j
    exact (cohomologyBaseLinearEquivOfIso K
      (bottSheafZeroIso K (projectiveSpaceOver K m).hom _) j).injective.subsingleton
  · exact projective_cotangent_minus_one_zero K m hm j

theorem binary_negative_top (m a b : ℕ) (hm : 1 ≤ m) (ha : 2 ≤ a) :
    hodgeNumber K (multiprojectiveOver K ![1, m])
      (multiTwist K ![1, m] ![-(a : ℤ), -(b : ℤ) - 1]) 0 (m + 1) =
        (a - 1) * b.choose m := by
  rw [External.hodge_kunneth_binary]
  change (∑ i ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (m + 1 + 1),
    hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (-(a : ℤ))) i j *
    hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m (-(b : ℤ) - 1))
      (0 - i) (m + 1 - j)) = _
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
  simp_rw [External.projective_line_negative K 1 (by omega) (-(a : ℤ)) (by omega),
    External.projective_line_negative K m hm (-(b : ℤ) - 1) (by omega)]
  have h₁ : (-(-(a : ℤ)) - 1).toNat = a - 1 := by omega
  have h₂ : (-(-(b : ℤ) - 1) - 1).toNat = b := by omega
  simp only [h₁, h₂, Nat.choose_one_right, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, show 1 < m + 1 + 1 by omega,
    show m + 1 - 1 = m by omega]

end AWZ.Geometry

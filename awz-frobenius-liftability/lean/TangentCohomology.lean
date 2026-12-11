import ExternalTangentGeometry
import ExternalProjectiveLineCohomology
import CohomologyRanks

/-! Internal applications of the Euler sequence and Künneth formula.
In particular, the tangent-bundle dimension formulas used in Lemma 3.2
are proved here, rather than admitted as paper-internal assumptions. -/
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

theorem projective_line_nonnegative_dimension (n : ℕ) (hn : 1 ≤ n) (a : ℕ) :
    Module.finrank K (Cohomology (projectiveTwist K n (a : ℤ)).obj 0) = (n + a).choose n := by
  have h := External.projective_line_nonnegative K n hn a 0
  simp only [ite_eq_left rfl] at h
  exact (cohomologyBaseLinearEquivOfIso K
    (bottSheafZeroIso K (projectiveSpaceOver K n).hom _) 0).finrank_eq.symm.trans h

theorem projective_line_nonnegative_vanishing (n : ℕ) (hn : 1 ≤ n) (a q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology (projectiveTwist K n (a : ℤ)).obj q) := by
  have h := External.projective_line_nonnegative K n hn a q
  rw [ite_eq_right (by omega)] at h
  have := (hodgeNumber_zero_iff K _ _ 0 q).mp h
  exact (cohomologyBaseLinearEquivOfIso K
    (bottSheafZeroIso K (projectiveSpaceOver K n).hom _) q).symm.injective.subsingleton

theorem projective_tangent_h0 (n : ℕ) (hn : 1 ≤ n) (a : ℕ) :
    Module.finrank K (Cohomology (projectiveTangentTwistBundle K n (a : ℤ)).obj 0) +
      (n + a).choose n = (n + 1) * (n + (a + 1)).choose n := by
  have : IsProper (projectiveSpace K n ↘ fieldBase K) := projective_proper K n
  let E := (External.projective_tangent_euler_exists K n (a : ℤ)).some
  let S := ShortComplex.mk E.f E.g E.zero
  have : Module.Finite K (Cohomology S.X₁ 0) := finite_cohomology_of_isProper K _ 0
  have hf : Module.Finite K (Cohomology (projectiveTwist K n ((a : ℤ) + 1)).obj 0) :=
    finite_cohomology_of_isProper K _ 0
  have : Module.Finite K (Cohomology S.X₂ 0) :=
    Module.Finite.equiv (cohomologyBiproductLinearEquiv K
      (fun _ : Fin (n + 1) => (projectiveTwist K n ((a : ℤ) + 1)).obj) 0).symm
  have : Module.Finite K (Cohomology S.X₃ 0) := finite_cohomology_of_isProper K _ 0
  have h := cohomology_h0_dimension_eq (K := K) S E.shortExact
    (projective_line_nonnegative_vanishing K n hn a 1 (by omega))
  change Module.finrank K (Cohomology (projectiveTwist K n (a : ℤ)).obj 0) +
      Module.finrank K (Cohomology (projectiveTangentTwistBundle K n (a : ℤ)).obj 0) =
      Module.finrank K (Cohomology
        (⨁ fun _ : Fin (n + 1) => (projectiveTwist K n ((a : ℤ) + 1)).obj) 0) at h
  rw [finrank_cohomology_biproduct_const K _ (Fin (n + 1)) 0,
    Fintype.card_fin, projective_line_nonnegative_dimension K n hn a] at h
  have he : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
  rw [he, projective_line_nonnegative_dimension K n hn (a + 1)] at h
  omega

theorem projective_tangent_untwisted_h0 (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank K (Cohomology (projectiveTangentTwistBundle K n 0).obj 0) + 1 = (n + 1)^2 := by
  have h := projective_tangent_h0 K n hn 0
  simpa [Nat.add_assoc, Nat.choose_succ_self_right, pow_two] using h

end AWZ.Geometry

import ExternalProjectiveLineCohomology

/-! Applications of the cited projective line-bundle cohomology formula.
All changes of twists and numerical simplifications below are checked. -/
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

theorem line_cohomology_top_negative (n : ℕ) (hn : 1 ≤ n) (b : ℕ) (hb : n ≤ b) :
    Module.finrank K (Cohomology (projectiveTwist K n (-(b : ℤ) - 1)).obj n) = b.choose n := by
  have h := External.projective_line_negative K n hn (-(b : ℤ) - 1) (by omega) n
  have he : -(-(b : ℤ) - 1) - 1 = (b : ℤ) := by ring
  rw [if_pos rfl, he, Int.toNat_natCast] at h
  exact ((cohomologyBaseLinearEquivOfIso K
    (bottSheafZeroIso K (projectiveSpaceOver K n).hom _) n).finrank_eq).symm.trans h

theorem line_hodge_top_neg_nat (n : ℕ) (hn : 1 ≤ n) (a : ℕ) (ha : n + 1 ≤ a) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n (-(a : ℤ))) 0 n =
      (a - 1).choose n := by
  have he : -(a : ℤ) = -((a - 1 : ℕ) : ℤ) - 1 := by omega
  calc
    _ = Module.finrank K (Cohomology (projectiveTwist K n (-(a : ℤ))).obj n) :=
      (cohomologyBaseLinearEquivOfIso K
        (bottSheafZeroIso K (projectiveSpaceOver K n).hom _) n).finrank_eq
    _ = _ := by rw [he]; exact line_cohomology_top_negative K n hn (a - 1) (by omega)

theorem line_hodge_negative_off_top (n : ℕ) (hn : 1 ≤ n) (a : ℤ) (ha : a < 0)
    (q : ℕ) (hq : q ≠ n) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n a) 0 q = 0 := by
  rw [External.projective_line_negative K n hn a ha q, if_neg hq]

end AWZ.Geometry

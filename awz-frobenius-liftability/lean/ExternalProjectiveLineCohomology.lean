import ProjectiveCohomology

/-! Cited background only: the usual cohomology formula for O(a) on
projective space, Stacks Tag 01XT (Lemma 30.8.1), or Hartshorne III.5.1.
These are generic factorwise formulas, not any hypersurface calculation
from the manuscript. Admitted as external references at the author's request. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

theorem projective_line_nonnegative (n : ℕ) (hn : 1 ≤ n) (a q : ℕ) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n (a : ℤ)) 0 q =
      if q = 0 then (n + a).choose n else 0 := by
  sorry

theorem projective_line_negative (n : ℕ) (hn : 1 ≤ n)
    (a : ℤ) (ha : a < 0) (q : ℕ) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n a) 0 q =
      if q = n then ((-a - 1).toNat).choose n else 0 := by
  sorry

end AWZ.Geometry.External

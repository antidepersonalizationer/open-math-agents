import ProductGeometry

/-! The generic external product formula, before any of this manuscript's
specific computations on products or hypersurfaces. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

/-- EXTERNAL: degreewise Hodge Künneth, Stacks Tags 0FMA (forms on a
product) and 0BEC, Lemma 33.29.1 (coherent Künneth), followed by dimensions.
This is the standard finite-factor form, restricted here to projective
factors but with arbitrary twists and cohomological/exterior degrees.
No computation of the manuscript's hypersurface groups is assumed. -/
theorem hodge_kunneth_multi {r : ℕ} (m : Fin r → ℕ)
    (a : Fin r → ℤ) (p q : ℕ) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q =
      ∑ e : DegreeAllocation r p, ∑ t : DegreeAllocation r q,
        ∏ i, hodgeNumber K (projectiveSpaceOver K (m i)) (projectiveTwist K (m i) (a i))
          (e.val i) (t.val i) := by
  sorry

/-- EXTERNAL: the same degreewise Hodge Künneth formula for two projective
factors, indexed by ordinary bounded sums. This is a general background
formula for arbitrary dimensions, twists and degrees, before specializing
to the hypersurfaces in Lemma 3.2. Same sources as above. -/
theorem hodge_kunneth_binary (m : Fin 2 → ℕ) (a : Fin 2 → ℤ) (p q : ℕ) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q =
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        hodgeNumber K (projectiveSpaceOver K (m 0)) (projectiveTwist K (m 0) (a 0)) i j *
        hodgeNumber K (projectiveSpaceOver K (m 1)) (projectiveTwist K (m 1) (a 1))
          (p - i) (q - j) := by
  sorry

end AWZ.Geometry.External

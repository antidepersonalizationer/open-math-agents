import MultiTwist

/-! Standard background ampleness of external tensor products. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

/-- EXTERNAL: positive twists on projective spaces are ample, and ample
external tensor products are ample (Stacks Tag 0DNK). This is the standard
finite-product specialization, independent of the hypersurface.
The projective-space ampleness input is also checked in Tau Ceti's
SymmetricAlgebra.isAmple_twistingSheaf. -/
theorem multiTwist_ample {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ)
    (ha : ∀ i, 0 < a i) : (LineBundleClass.mk (multiTwist K m a)).IsAmple := by
  sorry

end AWZ.Geometry.External

import SliceSectionRing
import ToricGeometry

/-! Generic toric geometry of a monomial section ring. This theorem
does not identify any SL2 or PGL2 configuration quotient with this Proj. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K] [IsAlgClosed K]

/-- EXTERNAL: the positively graded normal affine semigroup construction
of projective toric varieties (Fulton, Introduction to Toric Varieties,
Sections 1.2 and 3.4; Cox-Little-Schenck, Toric Varieties, Chapters 1-2).
Here the semigroup consists of nonnegative integer exponent vectors
with prescribed marked degrees and prescribed total X/Y degrees. It is
the intersection of a lattice with a rational polyhedral cone and is
saturated; positivity and balance give a nonempty open torus.
The statement concerns only the MONOMIAL section ring. No heavy-pair
condition or identification with the configuration quotient is assumed. -/
theorem monomial_slice_proj_toric {m : ℕ} (W : ConfigurationPolarization m)
    (hpositive : ∀ i, 0 < sliceDegree W i)
    (hbalance : sliceDegree W 0 + sliceDegree W 1 =
      ∑ l : Fin (m + 2), sliceDegree W l.succ.succ) :
    IsToric (sliceQuotientStructureMap K W) := by
  sorry

end AWZ.Geometry.External

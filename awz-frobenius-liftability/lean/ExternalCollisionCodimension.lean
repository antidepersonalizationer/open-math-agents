import ConfigurationLoci

/-! Generic dimension theory of partial diagonals in a product of
projective lines. Neither weighted instability nor a chamber conclusion
occurs in these external statements. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

/-- EXTERNAL: a nonempty partial diagonal in (P1)^n is a smooth
irreducible closed subvariety of codimension |I|-1. In particular every
point of it has ambient local-ring dimension at least |I|-1.
Hartshorne I.1 and II.8: products, diagonals and regular immersions. -/
theorem collision_stratum_height {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty)
    (x : configurationAmbient K n) (hx : x ∈ configurationStratum K I) :
    ((I.card - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((configurationAmbient K n).presheaf.stalk x) := by
  sorry

/-- EXTERNAL: the generic point of the same smooth integral partial
diagonal has exactly that ambient height; Hartshorne I.1 and II.8. -/
theorem collision_stratum_generic_height {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) :
    ∃ x : configurationAmbient K n, x ∈ configurationStratum K I ∧
      ringKrullDim ((configurationAmbient K n).presheaf.stalk x) = ((I.card - 1 : ℕ) : WithBot ℕ∞) := by
  sorry

end AWZ.Geometry.External

import ConfigurationWeights
import CommonOpenComparison
import PointBlowups

/-! Cited FIELD geometry, kept separate from the manuscript's additional
integral chart proof. Ricci works over arbitrary algebraically closed
fields. The alternate Spec Z proof is not certified by these references.
None of the following references asserts Frobenius liftability or
splitting, or the manuscript's final classification. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K] [IsAlgClosed K]

/-- EXTERNAL: the usual invariant-section Proj is the configuration GIT
quotient (Mumford-Fogarty-Kirwan, Chapters 1-2), and an admissible quotient
is a small Hassett space, hence smooth: Ricci, arXiv:2606.22012v1,
Proposition 3.4 and Theorem 1.2(5); arbitrary algebraically closed fields.
Even total degree identifies SL2 invariants with the PGL2 linearization. -/
theorem configuration_quotient_smooth {m : ℕ} (W : ConfigurationPolarization m) :
    Smooth (configurationQuotientStructureMap K W.weight) := by
  sorry

/-- EXTERNAL: projectivity of the ample GIT quotient, Seshadri 1977,
Theorem 2 and Mumford-Fogarty-Kirwan Appendix G.2. -/
theorem configuration_quotient_proper {m : ℕ} (W : ConfigurationPolarization m) :
    IsProper (configurationQuotientStructureMap K W.weight) := by
  sorry

/-- EXTERNAL FIELD corollary of Ricci, Proposition 3.4, Proposition
4.5(6), Example 2.7 and Section 4.2 (especially Lemma 4.11): if all
unstable collision strata have at least three labels, the quotient is a
small modification of Bl_(n-1) P^(n-3). This is established field
geometry, not the manuscript's integral Pluecker-map proof.
The finite weight/cardinality implication is a separate internal proof.
No conclusion concerning Frobenius liftings or splittings is admitted. -/
theorem ricci_light_common_open {m : ℕ} (W : ConfigurationPolarization m) (hm : 1 ≤ m)
    (hcard : ∀ I : Finset (Fin (m + 4)), W.total < 2 * ∑ i ∈ I, W.weight i → 3 ≤ I.card) :
    Nonempty (CommonOpenComparison (configurationQuotientStructureMap K W.weight)
      (standardPointBlowupStructureMap K (m + 1))) := by
  sorry

end AWZ.Geometry.External

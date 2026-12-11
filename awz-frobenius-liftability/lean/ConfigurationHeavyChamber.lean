import TwoPointGradedEquiv
import ExternalToricMonomial
import ExternalConfigurationGeometry
import ExternalGeometricToolkit
import ExternalLinearGeometry
import ExternalCanonicalLifting

/-! The heavy-pair chamber, from the actual graded-ring isomorphism to
the monomial torus quotient. No chamber classification is admitted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] [IsAlgClosed K]

theorem configuration_heavy_toric {m : ℕ} (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    IsToric (configurationQuotientStructureMap K W.weight) := by
  have hslice := External.monomial_slice_proj_toric K W (sliceDegree_positive W) (sliceDegree_balance W)
  exact (External.toric_iso K _ _ (twoPointQuotientIso K W hheavy)
    (twoPointQuotientIso_over K W hheavy)).mpr hslice

theorem configuration_heavy_chamber (p : ℕ) [Fact p.Prime] [CharP K p]
    {m : ℕ} (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    IsToric (configurationQuotientStructureMap K W.weight) ∧
      GloballyFLiftable p K (configurationQuotient K W.weight)
        (configurationQuotientStructureMap K W.weight) ∧
      Nonempty (FrobeniusSplitting p (configurationQuotient K W.weight)) := by
  have htoric := configuration_heavy_toric K W hheavy
  have hlift := External.toric_frobenius_liftable K p _ htoric
  haveI := External.configuration_quotient_smooth K W
  obtain ⟨A⟩ := hlift
  exact ⟨htoric, ⟨A⟩, External.splitting_of_frobenius_lift p K A⟩

end AWZ.Geometry

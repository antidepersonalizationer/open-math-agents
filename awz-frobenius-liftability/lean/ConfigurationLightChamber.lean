import ExternalConfigurationGeometry
import PointBlowupTheorem

/-! The non-toric chamber of Theorem B, using cited FIELD birational
geometry and the internally checked lifting/splitting arguments.
This does not claim to complete the alternate integral chart proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]

theorem configuration_light_chamber {m : ℕ} (W : ConfigurationPolarization m) (hlight : W.LightPair) :
    Nonempty (FrobeniusSplitting p (configurationQuotient K W.weight)) ∧
      ¬ GloballyFLiftable p K (configurationQuotient K W.weight)
        (configurationQuotientStructureMap K W.weight) ∧
      ¬ IsToric (configurationQuotientStructureMap K W.weight) := by
  have hd : 2 ≤ m + 1 := by have := W.light_at_least_five hlight; omega
  letI := External.configuration_quotient_smooth K W
  letI := External.configuration_quotient_proper K W
  letI := External.standard_point_blowup_smooth K (m + 1) hd
  letI := External.standard_point_blowup_proper K (m + 1) hd
  haveI : Smooth (standardPointBlowupStructureMap K (m + 1)) :=
    SmoothOfRelativeDimension.smooth (m + 1) _
  haveI : CompactSpace (configurationQuotient K W.weight) :=
    (quasiCompact_iff_compactSpace (configurationQuotientStructureMap K W.weight)).mp inferInstance
  haveI : CompactSpace (standardPointBlowup K (m + 1)) :=
    (quasiCompact_iff_compactSpace (standardPointBlowupStructureMap K (m + 1))).mp inferInstance
  obtain ⟨C⟩ := External.ricci_light_common_open K W (W.light_at_least_five hlight)
    (W.heavy_subset_card hlight)
  have hnonlift : ¬ GloballyFLiftable p K (configurationQuotient K W.weight)
      (configurationQuotientStructureMap K W.weight) := by
    intro h
    exact standard_point_blowup_not_liftable p K (m + 1) hd (C.liftability_iff.mp h)
  refine ⟨C.splitting_iff.mpr (standard_point_blowup_split p K (m + 1) hd), hnonlift, ?_⟩
  intro htoric
  exact hnonlift (External.toric_frobenius_liftable K p _ htoric)

end AWZ.Geometry

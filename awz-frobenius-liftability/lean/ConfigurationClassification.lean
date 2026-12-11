import ConfigurationHeavyChamber
import ConfigurationLightChamber
import ConfigurationCodimension

/-! The principal equivalences and splitting conclusion of Theorem B(1).
The integral chart proof and the auxiliary codimension characterization
are separate coverage obligations, not asserted by this file. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]

theorem configuration_classification {m : ℕ} (W : ConfigurationPolarization m) :
    Nonempty (FrobeniusSplitting p (configurationQuotient K W.weight)) ∧
      (GloballyFLiftable p K (configurationQuotient K W.weight)
        (configurationQuotientStructureMap K W.weight) ↔
          IsToric (configurationQuotientStructureMap K W.weight)) ∧
      (IsToric (configurationQuotientStructureMap K W.weight) ↔ W.HeavyPair) := by
  rcases W.chamber_dichotomy with hheavy | hlight
  · obtain ⟨htoric, hlift, hsplit⟩ := configuration_heavy_chamber K p W hheavy
    exact ⟨hsplit, ⟨fun _ => htoric, fun _ => hlift⟩, ⟨fun _ => hheavy, fun _ => htoric⟩⟩
  · obtain ⟨hsplit, hnonlift, hnontoric⟩ := configuration_light_chamber p K W hlight
    have hnotheavy : ¬ W.HeavyPair := by
      unfold ConfigurationPolarization.HeavyPair ConfigurationPolarization.LightPair at *
      omega
    exact ⟨hsplit, ⟨fun h => (hnonlift h).elim, fun h => (hnontoric h).elim⟩,
      ⟨fun h => (hnontoric h).elim, fun h => (hnotheavy h).elim⟩⟩

theorem four_label_heavy (W : ConfigurationPolarization 0) : W.HeavyPair := by
  rcases W.chamber_dichotomy with h | h
  · exact h
  · have hbad := W.light_at_least_five h
    omega

/-- Theorem B(1), including the unstable-locus codimension equivalence. -/
theorem configuration_full_classification {m : ℕ} (W : ConfigurationPolarization m) :
    Nonempty (FrobeniusSplitting p (configurationQuotient K W.weight)) ∧
      (GloballyFLiftable p K (configurationQuotient K W.weight)
        (configurationQuotientStructureMap K W.weight) ↔
          IsToric (configurationQuotientStructureMap K W.weight)) ∧
      (IsToric (configurationQuotientStructureMap K W.weight) ↔ W.HeavyPair) ∧
      (W.HeavyPair ↔ ComplementHasCodimensionOne (configurationStableOpen K W.weight).ι) := by
  obtain ⟨hs, hft, hth⟩ := configuration_classification p K W
  exact ⟨hs, hft, hth, (unstable_codimension_one_iff_heavy K W).symm⟩

end AWZ.Geometry

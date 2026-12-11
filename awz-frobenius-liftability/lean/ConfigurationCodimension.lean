import ExternalCollisionCodimension
import ConfigurationWeights
import ExternalCanonicalLifting

/-! The actual unstable-locus codimension characterization in Theorem B.
Only the unweighted dimension of a partial diagonal is cited. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] {m : ℕ}

def ComplementHasCodimensionOne {U X : Scheme.{u}} (j : U ⟶ X) : Prop :=
  (∀ x : X, x ∉ Set.range j → (1 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x)) ∧
    ∃ x : X, x ∉ Set.range j ∧ ringKrullDim (X.presheaf.stalk x) = 1

theorem mem_configurationUnstable (W : ConfigurationPolarization m) (x : configurationAmbient K (m + 4)) :
    x ∈ configurationUnstable K W.weight ↔
      ∃ I : Finset (Fin (m + 4)), W.total < 2 * ∑ i ∈ I, W.weight i ∧ x ∈ configurationStratum K I := by
  change x ∈ (configurationUnstable K W.weight : Set _) ↔ _
  rw [configurationUnstable, TopologicalSpace.Closeds.coe_finset_sup]
  simp [ConfigurationPolarization.total]

theorem unstable_has_positive_height (W : ConfigurationPolarization m) :
    ∀ x : configurationAmbient K (m + 4),
      x ∉ Set.range (configurationStableOpen K W.weight).ι →
        (1 : WithBot ℕ∞) ≤ ringKrullDim ((configurationAmbient K (m + 4)).presheaf.stalk x) := by
  intro x hx
  have hxu : x ∈ configurationUnstable K W.weight := by
    by_contra h
    apply hx
    exact ⟨⟨x, h⟩, rfl⟩
  obtain ⟨I, hI, hxI⟩ := (mem_configurationUnstable K W x).mp hxu
  have hcard := W.heavy_subset_card_two I hI
  have hnonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  have hb := External.collision_stratum_height K I hnonempty x hxI
  have hn : 1 ≤ I.card - 1 := by omega
  have hn' : (1 : WithBot ℕ∞) ≤ ((I.card - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hn
  exact hn'.trans hb

theorem light_unstable_codimension_two (W : ConfigurationPolarization m) (hlight : W.LightPair) :
    ComplementCodimensionAtLeastTwo (configurationStableOpen K W.weight).ι := by
  intro x hx
  have hxu : x ∈ configurationUnstable K W.weight := by
    by_contra h
    apply hx
    exact ⟨⟨x, h⟩, rfl⟩
  obtain ⟨I, hI, hxI⟩ := (mem_configurationUnstable K W x).mp hxu
  have hcard := W.heavy_subset_card hlight I hI
  have hnonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  have hb := External.collision_stratum_height K I hnonempty x hxI
  have hn : 2 ≤ I.card - 1 := by omega
  have hn' : (2 : WithBot ℕ∞) ≤ ((I.card - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hn
  exact hn'.trans hb

theorem heavy_unstable_codimension_one (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    ComplementHasCodimensionOne (configurationStableOpen K W.weight).ι := by
  change W.total < 2 * (W.weight 0 + W.weight 1) at hheavy
  refine ⟨unstable_has_positive_height K W, ?_⟩
  have hne : (0 : Fin (m + 4)) ≠ 1 := by simp
  obtain ⟨x, hx, hh⟩ := External.collision_stratum_generic_height K
    ({0, 1} : Finset (Fin (m + 4))) (by simp)
  have hxu : x ∈ configurationUnstable K W.weight :=
    (mem_configurationUnstable K W x).mpr ⟨{0, 1}, by simpa [Finset.sum_pair hne] using hheavy, hx⟩
  refine ⟨x, ?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact z.property hxu
  · simpa [hne] using hh

theorem unstable_codimension_one_iff_heavy (W : ConfigurationPolarization m) :
    ComplementHasCodimensionOne (configurationStableOpen K W.weight).ι ↔ W.HeavyPair := by
  constructor
  · rintro ⟨_, x, hx, hh⟩
    rcases W.chamber_dichotomy with h | h
    · exact h
    · have hb := light_unstable_codimension_two K W h x hx
      rw [hh] at hb
      norm_num at hb
  · exact heavy_unstable_codimension_one K W

end AWZ.Geometry

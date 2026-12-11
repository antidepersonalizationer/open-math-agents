import PointBlowupNonliftability
import PointBlowupSplitting
import ExternalGeometricToolkit

/-! Theorem B(2), including the actual splitting and non-liftability. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem point_blowup_theorem (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (d + 2) → Fin (d + 1) → K) (hQ : InGeneralLinearPosition K d Q) :
    Nonempty (FrobeniusSplitting p (pointBlowup K d Q)) ∧
      ¬ GloballyFLiftable p K (pointBlowup K d Q) (pointBlowupStructureMap K d Q) ∧
      ¬ IsToric (pointBlowupStructureMap K d Q) := by
  have hnonlift := point_blowup_not_liftable p K d hd Q hQ
  refine ⟨point_blowup_split p K d hd Q hQ, hnonlift, ?_⟩
  intro htoric
  exact hnonlift (External.toric_frobenius_liftable K p _ htoric)

end AWZ.Geometry

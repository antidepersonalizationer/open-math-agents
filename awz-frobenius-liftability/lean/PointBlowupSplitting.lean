import ExternalBlowupTrace
import ExternalPointBlowupGeometry
import SchemeIsoSplitting

/-! Proposition 4.5(1), for the actual blowup and actual structure-sheaf
splitting. The explicit polynomial certificate has no admissions. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem standard_point_blowup_split (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (FrobeniusSplitting p (standardPointBlowup K d)) := by
  obtain ⟨G, hG, hvertices, hdiagonal, htrace⟩ :=
    AWZ.point_blowup_splitting_polynomial (K := K) d (p - 1)
  exact External.point_blowup_trace_splitting p K d hd G hG hvertices hdiagonal htrace

theorem point_blowup_split (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (d + 2) → Fin (d + 1) → K) (hQ : InGeneralLinearPosition K d Q) :
    Nonempty (FrobeniusSplitting p (pointBlowup K d Q)) := by
  obtain ⟨e, _⟩ := External.projective_frame_blowup_model K d hd Q hQ
  exact (nonempty_frobeniusSplitting_iso e).mpr (standard_point_blowup_split p K d hd)

end AWZ.Geometry

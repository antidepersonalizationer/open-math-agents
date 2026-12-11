import PointBlowups
import PointBlowupSplittingPolynomial
import GeometryFoundations

/-! External trace/duality interface. This theorem is uniform in the
polynomial; the manuscript's arrangement, its multiplicities and its
trace coefficient are NOT included in this admitted background. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- EXTERNAL: canonical sections on a smooth point blowup are the
homogeneous polynomials of degree (d+1)(p-1) with multiplicity at least
(d-1)(p-1) at its centers (Hartshorne II.7, canonical divisor formula).
The Frobenius trace of such a section on projective space is its
(X₀...X_d)^(p-1) coefficient: Brion-Kumar, Proposition 1.3.7 and
Theorem 1.3.8. Trace one on the common dense open implies trace one on
the blowup, by their Lemma 1.1.7(ii). This is a generic section/trace
criterion, with no assertion about a particular section or its existence. -/
theorem point_blowup_trace_splitting (d : ℕ) (hd : 2 ≤ d)
    (G : MvPolynomial (Fin (d + 1)) K)
    (hG : G.IsHomogeneous ((d + 1) * (p - 1)))
    (hvertices : ∀ i, G ∈ AWZ.coordinatePointIdeal i ^ ((d - 1) * (p - 1)))
    (hdiagonal : G ∈ (AWZ.diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^
      ((d - 1) * (p - 1)))
    (htrace : G.coeff (AWZ.equalExponent (d + 1) (p - 1)) = 1) :
    Nonempty (FrobeniusSplitting p (standardPointBlowup K d)) := by
  sorry

end AWZ.Geometry.External

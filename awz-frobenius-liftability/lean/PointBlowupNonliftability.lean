import ExternalPointBlowupGeometry
import SchemeIsoLiftability

/-! The actual geometric-to-polynomial contradiction for point blowups.
The class calculation is checked, the section interpretation is a cited
generic blowup theorem, and the polynomial obstruction has its complete
internal proof in CurvePullback.lean. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem frobenius_lift_point_polynomial (d : ℕ) (hd : 2 ≤ d)
    (hLift : GloballyFLiftable p K (standardPointBlowup K d) (standardPointBlowupStructureMap K d)) :
    ∃ G : MvPolynomial (Fin (d + 1)) K, G ≠ 0 ∧
      G.IsHomogeneous ((d + 1) * (p - 1)) ∧
      (∀ i, G ∈ AWZ.coordinatePointIdeal i ^ (d * (p - 1))) ∧
      G ∈ (AWZ.diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^ (d * (p - 1)) := by
  letI := External.standard_point_blowup_smooth K d hd
  letI := External.standard_point_blowup_proper K d hd
  letI := External.standard_point_blowup_nonempty K d hd
  let hE := External.standard_exceptional_cartier K d hd
  let ω := standardBlowupCanonicalBundle K d
  have hω : Nonempty (ω.obj ≅ differentialForms K (standardPointBlowupStructureMap K d) d) :=
    ⟨eqToIso (by rfl)⟩
  have hSection := External.negative_divisors_compatible_section K p
    (standardPointBlowupStructureMap K d) d ω hω (standardExceptionalIdeal K d) hE
    (External.standard_exceptional_smooth K d hd)
    (External.standard_exceptional_disjoint K d hd)
    (fun i q hq _ => External.standard_exceptional_negative K d hd hE i q hq) hLift
  have hCanonical := External.standard_point_blowup_canonical K d hd hE
  have hClass : (LineBundleClass.mk ω) ^ (1 - (p : ℤ)) *
      (∏ i, LineBundleClass.mk (hE i).toInvertibleSheaf ^ ((p : ℤ) - 1)) =
      standardBlowupPolynomialClass K d ((d + 1) * (p - 1)) hE (fun _ => d * (p - 1)) := by
    change LineBundleClass.mk ω = _ at hCanonical
    rw [hCanonical]
    exact AWZ.compatible_exceptional_class (standardBlowupHyperplaneClass K d)
      (fun i => standardExceptionalClass K d i (hE i)) d p
      (Nat.Prime.one_lt (Fact.out : p.Prime)).le
  rw [hClass] at hSection
  exact External.standard_blowup_polynomial_sections K d hd hE
    ((d + 1) * (p - 1)) (fun _ => d * (p - 1)) hSection

theorem standard_point_blowup_not_liftable_of_infinite [Infinite K] (d : ℕ) (hd : 2 ≤ d) :
    ¬ GloballyFLiftable p K (standardPointBlowup K d) (standardPointBlowupStructureMap K d) := by
  intro h
  obtain ⟨G, hne, hG, hvertices, hdiagonal⟩ := frobenius_lift_point_polynomial p K d hd h
  exact hne (AWZ.blowup_homogeneous_polynomial_obstruction hd
    (Nat.Prime.two_le (Fact.out : p.Prime)) G hG hvertices hdiagonal)

/-- The perfect-field statement in the manuscript, including finite
fields: extend a hypothetical lifting to an algebraic closure. -/
theorem standard_point_blowup_not_liftable (d : ℕ) (hd : 2 ≤ d) :
    ¬ GloballyFLiftable p K (standardPointBlowup K d) (standardPointBlowupStructureMap K d) := by
  intro h
  have hL := External.standard_blowup_lift_baseChange K p (AlgebraicClosure K) d h
  exact standard_point_blowup_not_liftable_of_infinite p (AlgebraicClosure K) d hd hL

/-- The projective-frame normalization is used only through its actual
scheme isomorphism, along which liftability was transported internally. -/
theorem point_blowup_not_liftable (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (d + 2) → Fin (d + 1) → K) (hQ : InGeneralLinearPosition K d Q) :
    ¬ GloballyFLiftable p K (pointBlowup K d Q) (pointBlowupStructureMap K d Q) := by
  intro h
  obtain ⟨e, he⟩ := External.projective_frame_blowup_model K d hd Q hQ
  apply standard_point_blowup_not_liftable p K d hd
  exact (globallyFLiftable_iso p K _ _ e he).mp h

end AWZ.Geometry

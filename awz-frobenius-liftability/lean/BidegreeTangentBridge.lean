import HypersurfaceTangent
import BidegreeTangentAmbient

/-! Identifications for the two-dimensional degree vectors. No rank or
cohomology statement specific to a hypersurface is assumed here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {m a b : ℕ}
variable (H : MultiprojectiveHypersurface K ![1, m] ![a, b])

def bidegreeExteriorTangentIso (hm : 1 ≤ m) (A v : Fin 2 → ℤ)
    (hv : (fun i => A i + (![a, b] i : ℤ) - (![1, m] i : ℤ) - 1) = v) :
    bottSheaf H.structureMap (m - 1) (H.twist A) ≅ (H.tangentTwistBundle v).obj := by
  have hsum : (∑ i : Fin 2, (![1, m] i)) - 2 = m - 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hM : 2 ≤ ∑ i : Fin 2, (![1, m] i) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  exact eqToIso (congrArg (fun q => bottSheaf H.structureMap q (H.twist A)) hsum.symm) ≪≫
    (External.adjunction_exterior_tangent K H hM A).some ≪≫
      eqToIso (congrArg (fun v => (H.tangentTwistBundle v).obj) hv)

theorem bidegree_tangent_restriction_h0 (v : Fin 2 → ℤ) (c : ℕ)
    (hm : 3 ≤ m) (hc : 1 ≤ c)
    (hv : v + (fun i : Fin 2 => -(![a, b] i : ℤ)) = ![-1, -(c : ℤ)]) :
    Module.finrank K (Cohomology ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj
      (ambientTangentTwistBundle K ![1, m] v)).obj 0) =
      Module.finrank K (Cohomology (ambientTangentTwistBundle K ![1, m] v).obj 0) := by
  have hzero (q : ℕ) (hq : q ≤ 1) : Subsingleton (Cohomology
      (ambientTangentTwistBundle K ![1, m] (v + fun i : Fin 2 => -(![a, b] i : ℤ))).obj q) := by
    have := ambient_tangent_kernel_subsingleton K m c q hm hc hq
    exact (cohomologyBaseLinearEquivOfIso K
      (eqToIso (congrArg (fun w => (ambientTangentTwistBundle K ![1, m] w).obj) hv)) q).injective.subsingleton
  exact (H.ambientTangentRestrictionEquiv v 0 (hzero 0 (by omega)) (hzero 1 (by omega))).finrank_eq.symm

theorem bidegree_line_h0_dimension (v : Fin 2 → ℤ) (x y z t : ℕ)
    (hm : 1 ≤ m) (hv : v = ![(x : ℤ), (y : ℤ)])
    (hw : v + (fun i : Fin 2 => -(![a, b] i : ℤ)) = ![(z : ℤ), (t : ℤ)]) :
    Module.finrank K (Cohomology (H.twist v).obj 0) + (z + 1) * (m + t).choose m =
      (x + 1) * (m + y).choose m := by
  have hz := binary_nonnegative_line_vanishing K m hm z t 1 (by omega)
  let ek := eqToIso (congrArg (fun w => (multiTwist K ![1, m] w).obj) hw)
  have hz' := (cohomologyBaseLinearEquivOfIso K ek 1).injective.subsingleton
  have h := H.lineRestriction_h0_dimension v hz'
  let ev := eqToIso (congrArg (fun w => (multiTwist K ![1, m] w).obj) hv)
  rw [(cohomologyBaseLinearEquivOfIso K ek 0).finrank_eq,
    (cohomologyBaseLinearEquivOfIso K ev 0).finrank_eq,
    binary_nonnegative_line_dimension K m hm z t,
    binary_nonnegative_line_dimension K m hm x y] at h
  exact h

end AWZ.Geometry.MultiprojectiveHypersurface

import BidegreeTangentBridge
import Arithmetic

/-! Lemma 3.2(c): the second tangent-normal calculation, including
the complete binomial lower bound and its positivity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {m s : ℕ}
variable (H : MultiprojectiveHypersurface K ![1, m] ![1, m + s])

theorem bidegree_steep_normal_h0 (hm : 3 ≤ m) :
    Module.finrank K (Cohomology
      (H.twist ((fun i : Fin 2 => (![1, m + s] i : ℤ)) + ![0, (s : ℤ)])).obj 0) +
        (m + s).choose m = 2 * (2 * m + 2 * s).choose m := by
  have h := H.bidegree_line_h0_dimension
    ((fun i : Fin 2 => (![1, m + s] i : ℤ)) + ![0, (s : ℤ)])
    1 (m + 2 * s) 0 s (by omega)
    (by funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> omega)
    (by funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> omega)
  simpa only [Nat.zero_add, Nat.one_add, Nat.reduceAdd, one_mul,
    show m + (m + 2 * s) = 2 * m + 2 * s by omega] using h

theorem bidegree_steep_cohomology_bound (hm : 3 ≤ m) (hs : 1 ≤ s) :
    2 * (2 * m + 2 * s).choose m ≤
      3 * (m + s).choose m + (m + 1) * (m + s + 1).choose m +
      Module.finrank K (Cohomology
        (bottSheaf H.structureMap (m - 1) (H.twist ![1, 1])) 1) := by
  let v : Fin 2 → ℤ := ![0, (s : ℤ)]
  let A : Fin 2 → ℤ := ![1, 1]
  have hv : v + (fun i : Fin 2 => -(![1, m + s] i : ℤ)) = ![-1, -(m : ℤ)] := by
    funext i; fin_cases i <;> simp [v] <;> omega
  have hmid := H.bidegree_tangent_restriction_h0 v m hm (by omega) hv
  have hdim := ambient_tangent_vertical_h0 K m s (by omega)
  have hnormal := H.bidegree_steep_normal_h0 hm
  let e := H.bidegreeExteriorTangentIso (by omega) A v (by
    funext i; fin_cases i <;> simp [A, v] <;> omega)
  have he := (cohomologyBaseLinearEquivOfIso K e 1).finrank_eq
  have hbound := H.tangent_normal_h0_h1_bound v
  change Module.finrank K (Cohomology
      (H.twist ((fun i : Fin 2 => (![1, m + s] i : ℤ)) + v)).obj 0) ≤
    Module.finrank K (Cohomology ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj
      (ambientTangentTwistBundle K ![1, m] v)).obj 0) +
    Module.finrank K (Cohomology (H.tangentTwistBundle v).obj 1) at hbound
  change Module.finrank K (Cohomology
      ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientTangentTwistBundle K ![1, m] v)).obj 0) =
    Module.finrank K (Cohomology (ambientTangentTwistBundle K ![1, m] ![0, (s : ℤ)]).obj 0) at hmid
  change Module.finrank K (Cohomology
    (H.twist ((fun i : Fin 2 => (![1, m + s] i : ℤ)) + v)).obj 0) + (m + s).choose m =
    2 * (2 * m + 2 * s).choose m at hnormal
  change Module.finrank K (Cohomology (bottSheaf H.structureMap (m - 1) (H.twist A)) 1) =
    Module.finrank K (Cohomology (H.tangentTwistBundle v).obj 1) at he
  change 2 * (2 * m + 2 * s).choose m ≤
    3 * (m + s).choose m + (m + 1) * (m + s + 1).choose m +
    Module.finrank K (Cohomology (bottSheaf H.structureMap (m - 1) (H.twist A)) 1)
  rw [show m + (s + 1) = m + s + 1 by omega] at hdim
  omega

theorem bidegree_steep_not_bott (hm : 3 ≤ m) (hs : 1 ≤ s) :
    ¬ BottVanishing H.structureMap := by
  intro hB
  have hample := H.twist_ample ![1, 1] (by intro i; fin_cases i <;> norm_num)
  have hv := hB _ hample 1 (m - 1) (by omega)
  have hz : Module.finrank K (Cohomology
      (bottSheaf H.structureMap (m - 1) (H.twist ![1, 1])) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hbound := H.bidegree_steep_cohomology_bound hm hs
  have hnum := AWZ.bidegree_case_c hm hs
  omega

end AWZ.Geometry.MultiprojectiveHypersurface

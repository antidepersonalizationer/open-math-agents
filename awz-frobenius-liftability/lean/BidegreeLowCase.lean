import BidegreeTangentBridge
import Arithmetic

/-! Lemma 3.2(a): the actual tangent-normal dimension bound and the
resulting failure of Bott vanishing. All manuscript-specific steps are
proved; generic literature inputs are listed in external-references.json. -/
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

theorem bidegree_low_normal_h0 (hm : 3 ≤ m) (ha : 1 ≤ a) :
    Module.finrank K (Cohomology
      (H.twist ((fun i : Fin 2 => (![a, b] i : ℤ)) + ![((a - 1 : ℕ) : ℤ), 0])).obj 0) + a =
      2 * a * (m + b).choose m := by
  have h := H.bidegree_line_h0_dimension
    ((fun i : Fin 2 => (![a, b] i : ℤ)) + ![((a - 1 : ℕ) : ℤ), 0])
    (2 * a - 1) b (a - 1) 0 (by omega)
    (by funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> omega)
    (by funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> omega)
  simpa only [Nat.add_zero, Nat.choose_self, mul_one,
    show a - 1 + 1 = a by omega, show 2 * a - 1 + 1 = 2 * a by omega] using h

theorem bidegree_low_cohomology_bound (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hb : 2 ≤ b) (hbm : b ≤ m) :
    2 * a * (m + b).choose m ≤ a * ((m + 1)^2 + 1) + 2 +
      Module.finrank K (Cohomology
        (bottSheaf H.structureMap (m - 1) (H.twist ![1, (m : ℤ) - (b : ℤ) + 1])) 1) := by
  let v : Fin 2 → ℤ := ![((a - 1 : ℕ) : ℤ), 0]
  let A : Fin 2 → ℤ := ![1, (m : ℤ) - (b : ℤ) + 1]
  have hv : v + (fun i : Fin 2 => -(![a, b] i : ℤ)) = ![-1, -(b : ℤ)] := by
    funext i; fin_cases i <;> simp [v] <;> omega
  have hmid := H.bidegree_tangent_restriction_h0 v b hm (by omega) hv
  have hdim := ambient_tangent_horizontal_h0 K m (a - 1) (by omega)
  have hnormal := H.bidegree_low_normal_h0 hm ha
  let e := H.bidegreeExteriorTangentIso (by omega) A v (by
    funext i; fin_cases i <;> simp [A, v] <;> omega)
  have he := (cohomologyBaseLinearEquivOfIso K e 1).finrank_eq
  have hbound := H.tangent_normal_h0_h1_bound v
  change Module.finrank K (Cohomology
      ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientTangentTwistBundle K ![1, m] v)).obj 0) =
    Module.finrank K (Cohomology (ambientTangentTwistBundle K ![1, m] ![((a - 1 : ℕ) : ℤ), 0]).obj 0) at hmid
  rw [hdim] at hmid
  have ha' : a - 1 + 1 = a := by omega
  rw [ha'] at hmid
  change Module.finrank K (Cohomology
    (H.twist ((fun i : Fin 2 => (![a, b] i : ℤ)) + v)).obj 0) + a =
    2 * a * (m + b).choose m at hnormal
  change Module.finrank K (Cohomology (bottSheaf H.structureMap (m - 1) (H.twist A)) 1) =
    Module.finrank K (Cohomology (H.tangentTwistBundle v).obj 1) at he
  change 2 * a * (m + b).choose m ≤ a * ((m + 1)^2 + 1) + 2 +
    Module.finrank K (Cohomology (bottSheaf H.structureMap (m - 1) (H.twist A)) 1)
  nlinarith

theorem bidegree_low_not_bott (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 2 ≤ b) (hbm : b ≤ m) :
    ¬ BottVanishing H.structureMap := by
  intro hB
  let A : Fin 2 → ℤ := ![1, (m : ℤ) - (b : ℤ) + 1]
  have hample := H.twist_ample A (by intro i; fin_cases i <;> simp [A] <;> omega)
  have hv := hB _ hample 1 (m - 1) (by omega)
  have hz : Module.finrank K (Cohomology (bottSheaf H.structureMap (m - 1) (H.twist A)) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hbound := H.bidegree_low_cohomology_bound hm ha hb hbm
  have hnum := AWZ.bidegree_case_a hm ha hb
  rw [← (Nat.choose_symm_add (a := m) (b := b))] at hnum
  change Module.finrank K (Cohomology
    (bottSheaf H.structureMap (m - 1) (H.twist ![1, (m : ℤ) - (b : ℤ) + 1])) 1) = 0 at hz
  omega

end AWZ.Geometry.MultiprojectiveHypersurface

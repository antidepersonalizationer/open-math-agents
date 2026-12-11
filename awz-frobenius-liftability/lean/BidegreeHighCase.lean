import BidegreeAmbient
import HypersurfaceTwists
import Arithmetic

/-! Lemma 3.2(b), with the complete hypersurface cohomology calculation.
The only admitted inputs are the explicitly cited generic background
formulas imported above. -/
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

private theorem high_twist_difference :
    ![(a : ℤ), (b : ℤ) - 1] + (fun i : Fin 2 => -(![a, b] i : ℤ)) = ![0, -1] := by
  funext i
  fin_cases i <;> simp <;> ring

private theorem high_conormal_difference :
    (fun i : Fin 2 => -(![a, b] i : ℤ)) + ![(a : ℤ), (b : ℤ) - 1] = ![0, -1] := by
  funext i
  fin_cases i <;> simp <;> ring

private theorem high_line_difference :
    ![0, -1] + (fun i : Fin 2 => -(![a, b] i : ℤ)) = ![-(a : ℤ), -(b : ℤ) - 1] := by
  funext i
  fin_cases i <;> simp <;> ring

theorem bidegree_high_middle_vanishing (hm : 3 ≤ m) (ha : 2 ≤ a)
    (hb : m + 1 ≤ b) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Cohomology (H.twistedConormalSequence ![(a : ℤ), (b : ℤ) - 1]).X₂ q) := by
  have hpos : ∀ i : Fin 2, 0 < (![(a : ℤ), (b : ℤ) - 1] i) := by
    intro i
    fin_cases i <;> simp <;> omega
  have hdim : ∀ i : Fin 2, 1 ≤ (![1, m] i) := by
    intro i
    fin_cases i <;> simp <;> omega
  have hv₀ := ambientBottBundle_vanishing K ![1, m] 1 ![(a : ℤ), (b : ℤ) - 1] q
    (multi_positive_hodge_zero K _ hdim _ hpos 1 q hq)
  have hv₁ : Subsingleton (Cohomology
      (ambientBottBundle K ![1, m] 1
        (![(a : ℤ), (b : ℤ) - 1] + fun i : Fin 2 => -(![a, b] i : ℤ))).obj (q + 1)) := by
    rw [high_twist_difference]
    exact ambientBottBundle_vanishing K ![1, m] 1 ![0, -1] (q + 1)
      (binary_minus_one_hodge_zero K m (by omega) 1 (by omega) (q + 1))
  have hv := H.ambientBottRestriction_vanishing ![(a : ℤ), (b : ℤ) - 1] 1 q hv₀ hv₁
  exact (cohomologyBaseLinearEquivOfIso K
    (H.twistedConormalMiddleIso ![(a : ℤ), (b : ℤ) - 1]) q).symm.injective.subsingleton

def bidegree_high_cohomology_equiv (hm : 3 ≤ m) (ha : 2 ≤ a) (hb : m + 1 ≤ b) :
    Cohomology (bottSheaf H.structureMap 1 (H.twist ![(a : ℤ), (b : ℤ) - 1])) (m - 1) ≃ₗ[K]
      Cohomology (multiTwist K ![1, m] ![-(a : ℤ), -(b : ℤ) - 1]).obj (m + 1) := by
  let A := ![(a : ℤ), (b : ℤ) - 1]
  let S := H.twistedConormalSequence A
  have hq : m - 1 + 1 = m := by omega
  let hs := H.twistedConormalSequence_shortExact A
  let eδ : Cohomology S.X₃ (m - 1) ≃ₗ[K] Cohomology S.X₁ m :=
    LinearEquiv.ofBijective
      (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδBaseLinear K H.scheme hs (m - 1) m hq)
      (by
        rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyδBaseLinear]
        exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_bijective hs (m - 1) m hq
          (H.bidegree_high_middle_vanishing hm ha hb (m - 1) (by omega))
          (H.bidegree_high_middle_vanishing hm ha hb m (by omega)))
  have efirst : S.X₁ ≅ (H.twist ![0, -1]).obj :=
    H.twistedConormalFirstIso A ≪≫ eqToIso
      (congrArg (fun x => (H.twist x).obj) high_conormal_difference)
  have hv (j : ℕ) : Subsingleton (Cohomology (multiTwist K ![1, m] ![0, -1]).obj j) :=
    multiLine_vanishing K ![1, m] ![0, -1] j
      (binary_minus_one_hodge_zero K m (by omega) 0 (by omega) j)
  let eR := H.lineRestrictionConnectingEquiv ![0, -1] m (hv m) (hv (m + 1))
  let eR' := eR.trans (cohomologyBaseLinearEquivOfIso K
    (eqToIso (congrArg (fun x => (multiTwist K ![1, m] x).obj) high_line_difference)) (m + 1))
  exact (cohomologyBaseLinearEquivOfIso K (H.twistedConormalLastIso A) (m - 1)).symm.trans
    (eδ.trans ((cohomologyBaseLinearEquivOfIso K efirst m).trans eR'))

theorem bidegree_high_cohomology_dimension (hm : 3 ≤ m) (ha : 2 ≤ a) (hb : m + 1 ≤ b) :
    Module.finrank K (Cohomology
      (bottSheaf H.structureMap 1 (H.twist ![(a : ℤ), (b : ℤ) - 1])) (m - 1)) =
        (a - 1) * b.choose m := by
  calc
    _ = Module.finrank K (Cohomology
      (multiTwist K ![1, m] ![-(a : ℤ), -(b : ℤ) - 1]).obj (m + 1)) :=
      (H.bidegree_high_cohomology_equiv hm ha hb).finrank_eq
    _ = hodgeNumber K (multiprojectiveOver K ![1, m])
      (multiTwist K ![1, m] ![-(a : ℤ), -(b : ℤ) - 1]) 0 (m + 1) :=
      (cohomologyBaseLinearEquivOfIso K
        (bottSheafZeroIso K (multiprojectiveOver K ![1, m]).hom _) (m + 1)).finrank_eq.symm
    _ = _ := binary_negative_top K m a b (by omega) ha

theorem bidegree_high_not_bott (hm : 3 ≤ m) (ha : 2 ≤ a) (hb : m + 1 ≤ b) :
    ¬ BottVanishing H.structureMap := by
  intro hB
  have hample := H.twist_ample ![(a : ℤ), (b : ℤ) - 1] (by
    intro i; fin_cases i <;> simp <;> omega)
  have hv := hB _ hample (m - 1) 1 (by omega)
  have hdim := H.bidegree_high_cohomology_dimension hm ha hb
  have hz : Module.finrank K (Cohomology
      (bottSheaf H.structureMap 1 (H.twist ![(a : ℤ), (b : ℤ) - 1])) (m - 1)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hp := AWZ.bidegree_case_b (m := m) ha (show m ≤ b by omega)
  omega

end AWZ.Geometry.MultiprojectiveHypersurface

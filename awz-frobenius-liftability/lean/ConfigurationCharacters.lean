import ExternalInvariantCharacters
import ConfigurationScaling

/-! Applying the generic torus character decomposition to the marked
vector multigrading. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {n : ℕ}

theorem configuration_scale_labels {S : Type u} [CommRing S] [Algebra R S]
    (f : ConfigurationPolynomial R n) (deg : Fin n → ℕ)
    (hf : f.IsWeightedHomogeneous configurationVariableDegree deg)
    (t : Fin n → Sˣ) (x y : Fin n → S) :
    configurationEval R (fun i => (t i : S) * x i) (fun i => (t i : S) * y i) f =
      (∏ i, (t i : S) ^ deg i) * configurationEval R x y f := by
  have h := (External.polynomial_multigraded_iff_torus_character R configurationVariableDegree deg f).mp
    hf S t (fun ij => if ij.2 = 0 then x ij.1 else y ij.1)
  simpa [configurationEval, configurationVariableDegree, Pi.single_apply, eq_comm, mul_ite] using h

theorem configuration_total_homogeneous (f : ConfigurationPolynomial R n) (deg : Fin n → ℕ)
    (hf : f.IsWeightedHomogeneous configurationVariableDegree deg) :
    f.IsHomogeneous (∑ i, deg i) := by
  let total : (Fin n → ℕ) →+ ℕ :=
    { toFun := fun d => ∑ i, d i, map_zero' := by simp, map_add' := fun _ _ => Finset.sum_add_distrib }
  have h := hf.comp_weight total
  have hw : total ∘ configurationVariableDegree = (fun _ : Fin n × Fin 2 => (1 : ℕ)) := by
    funext ij
    simp [total, configurationVariableDegree]
  rw [hw] at h
  exact h

end AWZ.Geometry

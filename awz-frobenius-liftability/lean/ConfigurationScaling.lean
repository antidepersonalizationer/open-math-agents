import ConfigurationQuotient
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Multidegree scaling on one marked vector, proved from the generic
weighted-homogeneous scaling lemma already in Tau Ceti. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {n : ℕ}

theorem configuration_scale_label {S : Type u} [CommRing S] [Algebra R S]
    (f : ConfigurationPolynomial R n) (deg : Fin n → ℕ)
    (hf : f.IsWeightedHomogeneous configurationVariableDegree deg)
    (j : Fin n) (c : S) (x y : Fin n → S) :
    configurationEval R (fun i => (if i = j then c else 1) * x i)
      (fun i => (if i = j then c else 1) * y i) f =
      c ^ deg j * configurationEval R x y f := by
  let ev : (Fin n → ℕ) →+ ℕ :=
    { toFun := fun d => d j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hnat := hf.comp_weight ev
  have hw : ev ∘ configurationVariableDegree =
      (fun ij : Fin n × Fin 2 => if ij.1 = j then 1 else 0) := by
    funext ij
    simp [ev, configurationVariableDegree, Pi.single_apply, eq_comm]
  rw [hw] at hnat
  have h := hnat.aeval_pow_mul c (fun ij => if ij.2 = 0 then x ij.1 else y ij.1)
  simpa [configurationEval, ev, mul_ite] using h

end AWZ.Geometry

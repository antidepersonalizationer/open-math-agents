import TwoPointRestrictionInjective
import ConfigurationCharacters

/-! The two-point slice character, deduced from generic torus and GL2
character theory. This calculation does not use a heavy-pair assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

theorem configurationEval_scaled_slice {S : Type u} [CommRing S] [Algebra R S]
    (f : ConfigurationPolynomial R (m + 4)) (deg : Fin (m + 4) → ℕ)
    (hf : f.IsWeightedHomogeneous configurationVariableDegree deg)
    (a b : Sˣ) (z : Fin (m + 2) → Sˣ) (x y : Fin (m + 2) → S) :
    configurationEval R
      (Fin.cases 0 (fun j => Fin.cases (a : S) (fun l => (z l : S) * x l) j))
      (Fin.cases (b : S) (fun j => Fin.cases 0 (fun l => (z l : S) * y l) j)) f =
    ((b : S) ^ deg 0 * (a : S) ^ deg 1 * ∏ l, (z l : S) ^ deg l.succ.succ) *
      configurationEval R x y (twoPointRestriction R f) := by
  let t : Fin (m + 4) → Sˣ := Fin.cases b (fun j => Fin.cases a z j)
  let bx : Fin (m + 4) → S := Fin.cases 0 (fun j => Fin.cases 1 x j)
  let bys : Fin (m + 4) → S := Fin.cases 1 (fun j => Fin.cases 0 y j)
  have h := configuration_scale_labels R f deg hf t bx bys
  have hx : (fun i => (t i : S) * bx i) =
      Fin.cases 0 (fun j => Fin.cases (a : S) (fun l => (z l : S) * x l) j) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [t, bx]
  have hy : (fun i => (t i : S) * bys i) =
      Fin.cases (b : S) (fun j => Fin.cases 0 (fun l => (z l : S) * y l) j) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [t, bys]
  rw [hx, hy] at h
  simpa [t, bx, bys, Fin.prod_univ_succ, twoPointRestriction_evaluate, mul_assoc] using h

theorem twoPoint_character_identity {S : Type u} [CommRing S] [Algebra R S]
    (f : ConfigurationPolynomial R (m + 4)) (deg : Fin (m + 4) → ℕ) (h : ℕ)
    (hf : f.IsWeightedHomogeneous configurationVariableDegree deg)
    (htotal : ∑ i, deg i = 2 * h) (hinv : IsConfigurationInvariant R f)
    (a b : Sˣ) (z : Fin (m + 2) → Sˣ) (x y : Fin (m + 2) → S) :
    ((b : S) ^ deg 0 * (a : S) ^ deg 1) *
      configurationEval R (fun l => (a : S) * (z l : S) * x l)
        (fun l => (b : S) * (z l : S) * y l) (twoPointRestriction R f) =
      ((a : S) * (b : S)) ^ h * (∏ l, (z l : S) ^ deg l.succ.succ) *
        configurationEval R x y (twoPointRestriction R f) := by
  have hhom : f.IsHomogeneous (2 * h) :=
    htotal ▸ configuration_total_homogeneous R f deg hf
  let bx : Fin (m + 4) → S := Fin.cases 0 (fun j => Fin.cases 1 (fun l => (z l : S) * x l) j)
  let bys : Fin (m + 4) → S := Fin.cases 1 (fun j => Fin.cases 0 (fun l => (z l : S) * y l) j)
  have hgl := External.sl2_invariant_gl2_character R f h hhom hinv
    (a : S) 0 0 (b : S) (by simpa using a.isUnit.mul b.isUnit) bx bys
  have hx : (fun i => (a : S) * bx i + 0 * bys i) =
      Fin.cases 0 (fun j => Fin.cases (a : S) (fun l => (a : S) * (z l : S) * x l) j) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [bx, bys, mul_assoc]
  have hy : (fun i => 0 * bx i + (b : S) * bys i) =
      Fin.cases (b : S) (fun j => Fin.cases 0 (fun l => (b : S) * (z l : S) * y l) j) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [bx, bys, mul_assoc]
  rw [hx, hy] at hgl
  have htail := configurationEval_scaled_slice R f deg hf (1 : Sˣ) 1 z x y
  have hhead := configurationEval_scaled_slice R f deg hf a b (fun _ => (1 : Sˣ))
    (fun l => (a : S) * (z l : S) * x l) (fun l => (b : S) * (z l : S) * y l)
  simp only [Units.val_one, one_pow, one_mul, Finset.prod_const_one, mul_one] at htail hhead
  change configurationEval R bx bys f = _ at htail
  rw [htail] at hgl
  rw [hhead] at hgl
  simpa only [mul_zero, sub_zero, mul_assoc] using hgl

end AWZ.Geometry

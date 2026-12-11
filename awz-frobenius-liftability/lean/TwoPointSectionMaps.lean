import TwoPointCharacters

/-! Actual maps on homogeneous section modules. Their inverse uses the
explicit Pluecker polynomial lifting, not an asserted quotient model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

theorem slice_character_compensation {S : Type u} [CommRing S]
    (W : ConfigurationPolarization m) (k : ℕ) (t : Fin (m + 4) → Sˣ) :
    ((t 1 : S) ^ (k * W.weight 0) * (t 0 : S) ^ (k * W.weight 1)) *
      (∏ i, (t i : S) ^ (k * sliceDegree W i)) =
      ((t 0 : S) * (t 1 : S)) ^ (k * (W.total / 2)) *
        ∏ l : Fin (m + 2), (t l.succ.succ : S) ^ (k * W.weight l.succ.succ) := by
  have h0 := (W.weight_lt_half 0).le
  have h1 := (W.weight_lt_half 1).le
  have he0 : k * W.weight 1 + k * (W.total / 2 - W.weight 1) = k * (W.total / 2) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h1]
  have he1 : k * W.weight 0 + k * (W.total / 2 - W.weight 0) = k * (W.total / 2) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h0]
  have hp : (∏ i, (t i : S) ^ (k * sliceDegree W i)) =
      (t 0 : S) ^ (k * (W.total / 2 - W.weight 1)) *
        (t 1 : S) ^ (k * (W.total / 2 - W.weight 0)) *
          ∏ l : Fin (m + 2), (t l.succ.succ : S) ^ (k * W.weight l.succ.succ) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [sliceDegree, Fin.succ_zero_eq_one, mul_assoc]
  rw [hp, mul_pow]
  calc
    _ = ((t 0 : S) ^ (k * W.weight 1) * (t 0 : S) ^ (k * (W.total / 2 - W.weight 1))) *
        ((t 1 : S) ^ (k * W.weight 0) * (t 1 : S) ^ (k * (W.total / 2 - W.weight 0))) *
        (∏ l : Fin (m + 2), (t l.succ.succ : S) ^ (k * W.weight l.succ.succ)) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, he0, he1]

theorem twoPointRestriction_homogeneous (W : ConfigurationPolarization m) (k : ℕ)
    (f : configurationSection R W.weight k) :
    twoPointRestriction R (f : ConfigurationPolynomial R (m + 4)) ∈ sliceSection R W k := by
  apply (External.polynomial_multigraded_iff_torus_character R sliceVariableDegree
    (fun i => k * sliceDegree W i) _).mpr
  intro S _ _ t c
  let a := t 0
  let b := t 1
  let z := fun l : Fin (m + 2) => t l.succ.succ
  let x := fun l : Fin (m + 2) => c (l, (0 : Fin 2))
  let y := fun l : Fin (m + 2) => c (l, (1 : Fin 2))
  have htotal : (∑ i, k * W.weight i) = 2 * (k * (W.total / 2)) := by
    rw [← Finset.mul_sum]
    change k * W.total = _
    calc
      _ = k * (2 * (W.total / 2)) := congrArg (k * ·) W.twice_half_total.symm
      _ = _ := by ring
  have hkey := twoPoint_character_identity R (f : ConfigurationPolynomial R (m + 4))
    (fun i => k * W.weight i) (k * (W.total / 2)) f.property.1 htotal f.property.2 a b z x y
  have hfactor (ij : Fin (m + 2) × Fin 2) :
      (∏ j, (t j : S) ^ sliceVariableDegree ij j) =
        (if ij.2 = 0 then (a : S) else (b : S)) * (z ij.1 : S) := by
    unfold sliceVariableDegree
    split_ifs <;> simp only [Pi.add_apply, pow_add] <;>
      rw [Finset.prod_mul_distrib] <;> simp [Pi.single_apply, eq_comm, a, b, z]
  have hscaled : (fun ij : Fin (m + 2) × Fin 2 =>
      (∏ j, (t j : S) ^ sliceVariableDegree ij j) * c ij) =
      (fun ij => if ij.2 = 0 then (a : S) * (z ij.1 : S) * x ij.1
        else (b : S) * (z ij.1 : S) * y ij.1) := by
    funext ij
    rw [hfactor]
    rcases ij with ⟨i, d⟩
    fin_cases d <;> simp [x, y, mul_assoc]
  have hbase : (fun ij : Fin (m + 2) × Fin 2 => if ij.2 = 0 then x ij.1 else y ij.1) = c := by
    funext ij
    rcases ij with ⟨i, d⟩
    fin_cases d <;> simp [x, y]
  apply ((t 1).isUnit.pow (k * W.weight 0) |>.mul ((t 0).isUnit.pow (k * W.weight 1))).mul_left_cancel
  rw [hscaled, ← mul_assoc, slice_character_compensation W k t]
  simpa only [configurationEval, hbase, a, b, z] using hkey

def twoPointSectionRestriction (W : ConfigurationPolarization m) (k : ℕ) :
    configurationSection R W.weight k →ₗ[R] sliceSection R W k where
  toFun f := ⟨twoPointRestriction R f, twoPointRestriction_homogeneous R W k f⟩
  map_add' f g := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    change twoPointRestriction R (a • (f : ConfigurationPolynomial R (m + 4))) =
      a • twoPointRestriction R (f : ConfigurationPolynomial R (m + 4))
    simp only [map_smul, RingHom.id_apply]

def twoPointSectionLift (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) (k : ℕ) :
    sliceSection R W k →ₗ[R] configurationSection R W.weight k where
  toFun f := ⟨twoPointDegreeLift R W k f,
    twoPointDegreeLift_homogeneous R W hheavy k f, twoPointDegreeLift_invariant R W k f⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [twoPointDegreeLift, map_add, mul_add, Submodule.coe_add]
  map_smul' a f := by
    apply Subtype.ext
    simp only [twoPointDegreeLift, map_smul, mul_smul_comm, Submodule.coe_smul, RingHom.id_apply]

@[simp] theorem twoPointSectionRestriction_lift (W : ConfigurationPolarization m)
    (hheavy : W.HeavyPair) (k : ℕ) (f : sliceSection R W k) :
    twoPointSectionRestriction R W k (twoPointSectionLift R W hheavy k f) = f := by
  apply Subtype.ext
  exact twoPointDegreeLift_restriction R W k f

section Field
variable (K : Type u) [Field K]

theorem twoPointSectionRestriction_injective (W : ConfigurationPolarization m) (k : ℕ) :
    Function.Injective (twoPointSectionRestriction K W k) := by
  intro f g h
  have hz : twoPointRestriction K ((f - g : configurationSection K W.weight k) :
      ConfigurationPolynomial K (m + 4)) = 0 := by
    rw [Submodule.coe_sub, map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val h)
  have hfg := (twoPointRestriction_zero_iff K W.weight k (f - g)).mp hz
  apply Subtype.ext
  exact sub_eq_zero.mp hfg

def twoPointSectionEquiv (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) (k : ℕ) :
    configurationSection K W.weight k ≃ₗ[K] sliceSection K W k :=
  { twoPointSectionRestriction K W k with
    invFun := twoPointSectionLift K W hheavy k
    left_inv := fun f => twoPointSectionRestriction_injective K W k
      (twoPointSectionRestriction_lift K W hheavy k _)
    right_inv := twoPointSectionRestriction_lift K W hheavy k }

end Field
end AWZ.Geometry

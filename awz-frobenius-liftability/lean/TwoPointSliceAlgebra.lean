import ConfigurationWeights
import ConfigurationPlucker
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Algebraic two-point normalization. The inverse is explicit in
Pluecker coordinates. Its only invariant-theory inputs will be the
generic restriction uniqueness and torus-character formulas, separately
listed as literature interfaces; no chamber classification is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators DirectSum
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

@[simp] private theorem fin_cases_one {α : Sort*} (a : α) (f : Fin (m + 3) → α) :
    Fin.cases a f (1 : Fin (m + 4)) = f 0 := by
  rw [show (1 : Fin (m + 4)) = (0 : Fin (m + 3)).succ from Fin.succ_zero_eq_one.symm]
  rfl

abbrev SlicePolynomial (m : ℕ) := ConfigurationPolynomial R (m + 2)

def twoPointRestriction : ConfigurationPolynomial R (m + 4) →ₐ[R] SlicePolynomial R m :=
  aeval (fun ij => Fin.cases (if ij.2 = 0 then 0 else 1)
    (fun j => Fin.cases (if ij.2 = 0 then 1 else 0)
      (fun i => X (i, ij.2)) j) ij.1)

def twoPointLiftVariable (ij : Fin (m + 2) × Fin 2) : ConfigurationPolynomial R (m + 4) :=
  if ij.2 = 0 then -pluckerCoordinate R 0 ij.1.succ.succ
    else pluckerCoordinate R 1 ij.1.succ.succ

def twoPointTailLift : SlicePolynomial R m →ₐ[R] ConfigurationPolynomial R (m + 4) :=
  aeval (twoPointLiftVariable R)

def sliceVariableDegree (ij : Fin (m + 2) × Fin 2) : Fin (m + 4) → ℕ :=
  (if ij.2 = 0 then Pi.single 0 1 else Pi.single 1 1) + Pi.single ij.1.succ.succ 1

def sliceDegree (W : ConfigurationPolarization m) : Fin (m + 4) → ℕ :=
  Fin.cases (W.total / 2 - W.weight 1)
    (fun j => Fin.cases (W.total / 2 - W.weight 0) (fun i => W.weight i.succ.succ) j)

def pairExcess (W : ConfigurationPolarization m) : ℕ :=
  W.weight 0 + W.weight 1 - W.total / 2

theorem sliceDegree_positive (W : ConfigurationPolarization m) (i : Fin (m + 4)) :
    0 < sliceDegree W i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simpa [sliceDegree] using Nat.sub_pos_of_lt (W.weight_lt_half 1)
  · simpa [sliceDegree] using Nat.sub_pos_of_lt (W.weight_lt_half 0)
  · simpa [sliceDegree] using W.positive l.succ.succ

theorem sliceDegree_balance (W : ConfigurationPolarization m) :
    sliceDegree W 0 + sliceDegree W 1 =
      ∑ l : Fin (m + 2), sliceDegree W l.succ.succ := by
  have htotal : W.total = W.weight 0 + W.weight 1 +
      ∑ l : Fin (m + 2), W.weight l.succ.succ := by
    unfold ConfigurationPolarization.total
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, Nat.add_assoc]
  have heven := W.twice_half_total
  have h0 := (W.weight_lt_half 0).le
  have h1 := (W.weight_lt_half 1).le
  simp [sliceDegree]
  omega

theorem twoPointRestriction_tailLift :
    (twoPointRestriction R (m := m)).comp (twoPointTailLift R) = AlgHom.id R _ := by
  ext ij
  rcases ij with ⟨i, c⟩
  fin_cases c <;> simp [twoPointRestriction, twoPointTailLift, twoPointLiftVariable, pluckerCoordinate]

@[simp] theorem twoPointRestriction_pair :
    twoPointRestriction R (m := m) (-pluckerCoordinate R 0 1) = 1 := by
  simp [twoPointRestriction, pluckerCoordinate]

theorem twoPointLiftVariable_invariant (ij : Fin (m + 2) × Fin 2) :
    twoPointLiftVariable R ij ∈ configurationInvariants R (m + 4) := by
  unfold twoPointLiftVariable
  split_ifs
  · exact (configurationInvariants R (m + 4)).neg_mem (plucker_invariant R _ _)
  · exact plucker_invariant R _ _

theorem twoPointTailLift_invariant (f : SlicePolynomial R m) :
    twoPointTailLift R f ∈ configurationInvariants R (m + 4) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [twoPointTailLift] using (configurationInvariants R (m + 4)).algebraMap_mem a
  | add f g hf hg => simpa only [map_add] using (configurationInvariants R _).add_mem hf hg
  | mul_X f i hf =>
    simpa only [twoPointTailLift, map_mul, aeval_X] using
      (configurationInvariants R _).mul_mem hf (twoPointLiftVariable_invariant R i)

theorem twoPointLiftVariable_homogeneous (ij : Fin (m + 2) × Fin 2) :
    (twoPointLiftVariable R ij).IsWeightedHomogeneous configurationVariableDegree (sliceVariableDegree ij) := by
  unfold twoPointLiftVariable sliceVariableDegree
  split_ifs
  · exact (plucker_multidegree R _ _).neg
  · exact plucker_multidegree R _ _

theorem slice_compensation (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    pairExcess W • (Pi.single (0 : Fin (m + 4)) 1 + Pi.single 1 1) + sliceDegree W = W.weight := by
  have h0 := W.singleton_small 0
  have h1 := W.singleton_small 1
  unfold ConfigurationPolarization.HeavyPair at hheavy
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [pairExcess, sliceDegree, Pi.add_apply]
    omega
  · simp [pairExcess, sliceDegree, Pi.add_apply]
    omega
  · simp [pairExcess, sliceDegree, Pi.add_apply]
    exact Or.inr (Fin.succ_succ_ne_one k)

def sliceSection (W : ConfigurationPolarization m) (k : ℕ) : Submodule R (SlicePolynomial R m) :=
  weightedHomogeneousSubmodule R sliceVariableDegree (fun i => k * sliceDegree W i)

def twoPointDegreeLift (W : ConfigurationPolarization m) (k : ℕ) (f : SlicePolynomial R m) :
    ConfigurationPolynomial R (m + 4) :=
  (-pluckerCoordinate R 0 1) ^ (k * pairExcess W) * twoPointTailLift R f

@[simp] theorem twoPointDegreeLift_restriction (W : ConfigurationPolarization m) (k : ℕ)
    (f : SlicePolynomial R m) : twoPointRestriction R (twoPointDegreeLift R W k f) = f := by
  simp only [twoPointDegreeLift, map_mul, map_pow, twoPointRestriction_pair, one_pow, one_mul]
  exact DFunLike.congr_fun (twoPointRestriction_tailLift R) f

theorem twoPointDegreeLift_invariant (W : ConfigurationPolarization m) (k : ℕ) (f : SlicePolynomial R m) :
    twoPointDegreeLift R W k f ∈ configurationInvariants R (m + 4) := by
  exact (configurationInvariants R _).mul_mem
    ((configurationInvariants R _).pow_mem ((configurationInvariants R _).neg_mem (plucker_invariant R _ _)) _)
    (twoPointTailLift_invariant R f)

theorem twoPointDegreeLift_homogeneous (W : ConfigurationPolarization m) (hheavy : W.HeavyPair)
    (k : ℕ) (f : sliceSection R W k) :
    (twoPointDegreeLift R W k f).IsWeightedHomogeneous configurationVariableDegree
      (fun i => k * W.weight i) := by
  have htail := f.property.aeval (twoPointLiftVariable_homogeneous R)
  have hhead := (plucker_multidegree R (0 : Fin (m + 4)) 1).neg.pow (k * pairExcess W)
  have h := hhead.mul htail
  have hdeg : (k * pairExcess W) •
      (Pi.single (0 : Fin (m + 4)) 1 + Pi.single 1 1) +
        (fun i => k * sliceDegree W i) = (fun i => k * W.weight i) := by
    have hc := slice_compensation W hheavy
    funext i
    have hi := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi]
    ring
  simpa only [twoPointDegreeLift, twoPointTailLift, hdeg] using h

end AWZ.Geometry

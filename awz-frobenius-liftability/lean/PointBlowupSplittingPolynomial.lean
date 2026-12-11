import CurvePullback
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! The explicit hyperplane arrangement in Proposition 4.5.
All polynomial arguments here are internal, including its distinguished
coefficient. The recursion is the displayed arrangement read from left
to right: `(X₀-X₁) ... (X_{d-1}-X_d) X_d`. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ
variable {K : Type*} [Field K]

def chainArrangement (K : Type*) [Field K] : (d : ℕ) → MvPolynomial (Fin (d + 1)) K
  | 0 => X 0
  | d + 1 => (X 0 - X (Fin.succ 0)) * rename Fin.succ (chainArrangement K d)

def equalExponent (n k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => k)

@[simp] theorem equalExponent_apply (n k : ℕ) (i : Fin n) :
    equalExponent n k i = k := rfl

theorem equalExponent_cons (n k : ℕ) :
    (equalExponent n k).cons k = equalExponent (n + 1) k := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem finSuccEquiv_rename_succ (n : ℕ) (f : MvPolynomial (Fin n) K) :
    finSuccEquiv K n (rename Fin.succ f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, finSuccEquiv_X_succ]

theorem chainArrangement_homogeneous (d : ℕ) :
    (chainArrangement K d).IsHomogeneous (d + 1) := by
  induction d with
  | zero => exact isHomogeneous_X _ _
  | succ d ih =>
    simpa only [chainArrangement, Nat.add_comm 1] using
      ((isHomogeneous_X K (0 : Fin (d + 2))).sub
        (isHomogeneous_X K (Fin.succ (0 : Fin (d + 1))))).mul ih.rename_isHomogeneous

theorem chainArrangement_product (d : ℕ) :
    chainArrangement K d = X (Fin.last d) *
      ∏ i : Fin d, (X i.castSucc - X i.succ) := by
  induction d with
  | zero => simp [chainArrangement]
  | succ d ih =>
    have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
    have hcast (i : Fin d) : i.castSucc.succ = i.succ.castSucc := rfl
    have hzero : (0 : Fin (d + 1)).castSucc = 0 := rfl
    simp only [chainArrangement, ih, map_mul, map_prod, map_sub, rename_X,
      Fin.prod_univ_succ, hlast, hcast, hzero]
    ring

/-- The coefficient used by the Frobenius trace is exactly one in every
characteristic. In fact this identity holds for every exponent `k`. -/
theorem chainArrangement_power_coefficient (d k : ℕ) :
    ((chainArrangement K d) ^ k).coeff (equalExponent (d + 1) k) = 1 := by
  induction d with
  | zero =>
    have he : equalExponent 1 k = Finsupp.single (0 : Fin 1) k := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    simp [chainArrangement, he, X_pow_eq_monomial]
  | succ d ih =>
    rw [← equalExponent_cons (d + 1) k, ← finSuccEquiv_coeff_coeff]
    simp only [chainArrangement, map_pow, map_mul, map_sub,
      finSuccEquiv_X_zero, finSuccEquiv_X_succ, finSuccEquiv_rename_succ,
      mul_pow]
    rw [← Polynomial.C_pow, Polynomial.coeff_mul_C]
    have hc : ((Polynomial.X - Polynomial.C (X (0 : Fin (d + 1)) :
        MvPolynomial (Fin (d + 1)) K)) ^ k).coeff k = 1 := by
      have hm := (Polynomial.monic_X_sub_C (X (0 : Fin (d + 1)) :
        MvPolynomial (Fin (d + 1)) K)).pow k
      simpa using hm.coeff_natDegree
    rw [hc, one_mul]
    exact ih

theorem coordinate_variable_mem {ι : Type*} (i j : ι) (h : j ≠ i) :
    (X j : MvPolynomial ι K) ∈ coordinatePointIdeal i :=
  Ideal.subset_span ⟨j, h, rfl⟩

theorem rename_ideal_power_mem {ι τ : Type*} (f : ι → τ)
    (I : Ideal (MvPolynomial ι K)) (J : Ideal (MvPolynomial τ K))
    (hIJ : Ideal.map (rename f) I ≤ J) {g : MvPolynomial ι K} {n : ℕ}
    (hg : g ∈ I ^ n) : rename f g ∈ J ^ n := by
  have h := Ideal.mem_map_of_mem (rename f) hg
  rw [Ideal.map_pow] at h
  exact (pow_le_pow_left' hIJ n) h

theorem rename_coordinate_power_mem {ι τ : Type*} {f : ι → τ}
    (hf : Function.Injective f) (i : ι) {g : MvPolynomial ι K} {n : ℕ}
    (hg : g ∈ coordinatePointIdeal i ^ n) :
    rename f g ∈ coordinatePointIdeal (f i) ^ n := by
  apply rename_ideal_power_mem f (coordinatePointIdeal i) _ ?_ hg
  rw [Ideal.map_le_iff_le_comap, coordinatePointIdeal, Ideal.span_le]
  rintro _ ⟨j, hj, rfl⟩
  simpa using (coordinate_variable_mem (K := K) (f i) (f j) (fun h => hj (hf h)))

theorem rename_diagonal_power_mem {ι τ : Type*} (f : ι → τ)
    {g : MvPolynomial ι K} {n : ℕ}
    (hg : g ∈ (diagonalPointIdeal : Ideal (MvPolynomial ι K)) ^ n) :
    rename f g ∈ (diagonalPointIdeal : Ideal (MvPolynomial τ K)) ^ n := by
  apply rename_ideal_power_mem f diagonalPointIdeal _ ?_ hg
  rw [Ideal.map_le_iff_le_comap, diagonalPointIdeal, Ideal.span_le]
  rintro _ ⟨i, j, rfl⟩
  change rename f (X i - X j : MvPolynomial ι K) ∈
    (diagonalPointIdeal : Ideal (MvPolynomial τ K))
  simp only [map_sub, rename_X]
  exact Ideal.subset_span ⟨f i, f j, rfl⟩

/-- If every variable belongs to an ideal, all `d+1` factors do. -/
theorem chainArrangement_rename_mem {ι : Type*} (I : Ideal (MvPolynomial ι K))
    (d : ℕ) (f : Fin (d + 1) → ι) (hf : ∀ i, (X (f i) : MvPolynomial ι K) ∈ I) :
    rename f (chainArrangement K d) ∈ I ^ (d + 1) := by
  induction d with
  | zero => simpa [chainArrangement] using hf 0
  | succ d ih =>
    simp only [chainArrangement, map_mul, map_sub, rename_X, rename_rename]
    have htail := ih (f ∘ Fin.succ) (fun i => hf i.succ)
    have hhead := I.sub_mem (hf 0) (hf (Fin.succ 0))
    have h := Ideal.mul_mem_mul hhead htail
    simpa only [pow_succ', Nat.add_assoc, Nat.add_comm 1] using h

/-- The all-ones center lies on every difference hyperplane. -/
theorem chainArrangement_diagonal_mem (d : ℕ) :
    chainArrangement K d ∈ (diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hhead : (X 0 - X (Fin.succ 0) : MvPolynomial (Fin (d + 2)) K) ∈
        diagonalPointIdeal := Ideal.subset_span ⟨0, Fin.succ 0, rfl⟩
    have htail := rename_diagonal_power_mem Fin.succ ih
    simpa only [chainArrangement, pow_succ'] using Ideal.mul_mem_mul hhead htail

theorem chainArrangement_vertices_mem (d : ℕ) (i : Fin (d + 1)) :
    chainArrangement K d ∈ coordinatePointIdeal i ^ (if i = 0 then d else d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [ite_true]
      have htail : rename Fin.succ (chainArrangement K d) ∈
          (coordinatePointIdeal (0 : Fin (d + 2))) ^ (d + 1) := by
        exact chainArrangement_rename_mem _ d Fin.succ
          (fun j => coordinate_variable_mem 0 j.succ (Fin.succ_ne_zero j))
      exact Ideal.mul_mem_left _ _ htail
    · simp only [Fin.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      by_cases hj : j = 0
      · subst j
        have htail := rename_coordinate_power_mem (Fin.succ_injective (d + 1)) 0 (ih 0)
        simp only [ite_true] at htail
        exact Ideal.mul_mem_left _ _ htail
      · have hd : 1 ≤ d := by
          by_contra h
          have : d = 0 := by omega
          subst d
          apply hj
          apply Fin.ext
          omega
        have htail := rename_coordinate_power_mem (Fin.succ_injective (d + 1)) j (ih j)
        simp only [hj, ite_false] at htail
        have hhead : (X 0 - X (Fin.succ 0) : MvPolynomial (Fin (d + 2)) K) ∈
            coordinatePointIdeal j.succ :=
          Ideal.sub_mem _ (coordinate_variable_mem j.succ 0 (Fin.succ_ne_zero j).symm)
            (coordinate_variable_mem j.succ (Fin.succ 0)
              (fun h => hj ((Fin.succ_injective (d + 1)) h).symm))
        have h := Ideal.mul_mem_mul hhead htail
        simpa only [← pow_succ', Nat.sub_add_cancel hd, chainArrangement] using h

theorem chainArrangement_vertex_minimum (d : ℕ) (i : Fin (d + 1)) :
    chainArrangement K d ∈ coordinatePointIdeal i ^ (d - 1) := by
  exact (Ideal.pow_le_pow_right (by split_ifs <;> omega))
    (chainArrangement_vertices_mem d i)

/-- The exact polynomial certificate required by the trace criterion.
No characteristic restriction is needed for its construction. -/
theorem point_blowup_splitting_polynomial (d k : ℕ) :
    ∃ G : MvPolynomial (Fin (d + 1)) K,
      G.IsHomogeneous ((d + 1) * k) ∧
      (∀ i, G ∈ coordinatePointIdeal i ^ ((d - 1) * k)) ∧
      G ∈ (diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^ ((d - 1) * k) ∧
      G.coeff (equalExponent (d + 1) k) = 1 := by
  refine ⟨chainArrangement K d ^ k, (chainArrangement_homogeneous d).pow k, ?_, ?_,
    chainArrangement_power_coefficient d k⟩
  · intro i
    simpa only [pow_mul] using Ideal.pow_mem_pow (chainArrangement_vertex_minimum d i) k
  · have hbase := (Ideal.pow_le_pow_right (Nat.sub_le d 1)) (chainArrangement_diagonal_mem (K := K) d)
    simpa only [pow_mul] using Ideal.pow_mem_pow hbase k

end AWZ

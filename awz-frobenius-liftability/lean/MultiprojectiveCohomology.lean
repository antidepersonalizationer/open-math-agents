import ProjectiveCohomology
import ExternalProductCohomology

/-! Applying the external background formulas to the ambient products.
All reductions to finite sums, all vanishing deductions, and all counting
arguments in this file are internal checked proofs. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

theorem allocation_below_some_dimension {r q : ℕ} (t : DegreeAllocation r q)
    (m : Fin r → ℕ) (hq : q < ∑ i, m i) : ∃ i, (t.val i : ℕ) < m i := by
  by_contra! h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [t.property] at hsum
  omega

theorem multi_negative_hodge_zero {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i)
    (a : Fin r → ℤ) (ha : ∀ i, a i < 0) (p : ℕ) (hp : p ≤ 1)
    (q : ℕ) (hq : q < ∑ i, m i) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q = 0 := by
  classical
  rw [External.hodge_kunneth_multi]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro t _
  obtain ⟨i, hi⟩ := allocation_below_some_dimension t m hq
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact negative_twisted_hodge_zero K (m i) (hm i) (a i) (ha i)
    (e.val i) (by have := (e.val i).isLt; omega) (t.val i) hi

theorem multi_positive_hodge_zero {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i)
    (a : Fin r → ℤ) (ha : ∀ i, 0 < a i) (p q : ℕ) (hq : 0 < q) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m a) p q = 0 := by
  classical
  rw [External.hodge_kunneth_multi]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro t _
  have ht : ∃ i, 0 < (t.val i : ℕ) := by
    by_contra! h
    have hz : ∑ i, (t.val i : ℕ) = 0 := Finset.sum_eq_zero (fun i _ => by have := h i; omega)
    rw [t.property] at hz
    omega
  obtain ⟨i, hi⟩ := ht
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact External.projective_positive_twist K (m i) (hm i) (a i) (ha i) _ _ hi

theorem prod_indicators {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∏ i, if P i then (1 : ℕ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem allocation_ext_iff {r p : ℕ} (e t : DegreeAllocation r p) :
    (∀ i, (e.val i : ℕ) = (t.val i : ℕ)) ↔ e = t := by
  constructor
  · intro h
    exact Subtype.ext (funext fun i => Fin.ext (h i))
  · rintro rfl
    exact fun _ => rfl

noncomputable def allocationCount {r : ℕ} (m : Fin r → ℕ) (p : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : DegreeAllocation r p => ∀ i, (e.val i : ℕ) ≤ m i)).card

theorem multi_hodge_diagonal {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) (p : ℕ) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m (fun _ => 0)) p p =
      allocationCount m p := by
  classical
  rw [External.hodge_kunneth_multi]
  have hf (i : Fin r) (x y : ℕ) := projective_hodge_zero_twist K (m i) (hm i) x y
  simp_rw [hf, prod_indicators, forall_and, allocation_ext_iff]
  unfold allocationCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : ∀ i, (e.val i : ℕ) ≤ m i
  · simp [he]
  · simp [he]

theorem multi_hodge_off_diagonal {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i)
    (p q : ℕ) (hpq : p ≠ q) :
    hodgeNumber K (multiprojectiveOver K m) (multiTwist K m (fun _ => 0)) p q = 0 := by
  classical
  rw [External.hodge_kunneth_multi]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro t _
  have ht : ∃ i, (e.val i : ℕ) ≠ (t.val i : ℕ) := by
    by_contra! h
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
    rw [e.property, t.property] at hs
    exact hpq hs
  obtain ⟨i, hi⟩ := ht
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [projective_hodge_zero_twist K _ (hm i)]
  simp [hi]

end AWZ.Geometry

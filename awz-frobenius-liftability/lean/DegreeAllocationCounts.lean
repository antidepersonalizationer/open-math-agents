import MultiprojectiveCohomology
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! The degree-one and degree-two counts in the ambient Hodge numbers.
These are finite combinatorial proofs for every number of factors. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AWZ.Geometry

def allocationNatEquiv (r p : ℕ) : DegreeAllocation r p ≃
    {v : Fin r → ℕ // ∑ i, v i = p} where
  toFun e := ⟨fun i => (e.val i : ℕ), e.property⟩
  invFun v := ⟨fun i => ⟨v.val i, by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (v.val j))
      (Finset.mem_univ i)
    rw [v.property] at hle
    omega⟩, v.property⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := rfl

theorem card_degreeAllocation (r p : ℕ) :
    Fintype.card (DegreeAllocation r p) = r.multichoose p := by
  classical
  rw [Fintype.card_congr ((allocationNatEquiv r p).trans
    (Sym.equivNatSumOfFintype (Fin r) p).symm)]
  simpa using Sym.card_sym_eq_multichoose (Fin r) p

theorem allocationCount_one {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) :
    allocationCount m 1 = r := by
  classical
  have hbound (e : DegreeAllocation r 1) : ∀ i, (e.val i : ℕ) ≤ m i := by
    intro i
    have := (e.val i).isLt
    have := hm i
    omega
  simp [allocationCount, hbound, card_degreeAllocation]

def doubleAllocation {r : ℕ} (i : Fin r) : DegreeAllocation r 2 := by
  classical
  refine ⟨fun j => if j = i then (2 : Fin 3) else 0, ?_⟩
  have hc (j : Fin r) : Fin.val (if j = i then (2 : Fin 3) else 0) =
      if j = i then 2 else 0 := by split_ifs <;> rfl
  change (∑ j : Fin r, Fin.val (if j = i then (2 : Fin 3) else 0)) = 2
  simp_rw [hc]
  simp

theorem allocation_eq_double_of_component_two {r : ℕ} (e : DegreeAllocation r 2)
    (i : Fin r) (hi : (e.val i : ℕ) = 2) : e = doubleAllocation i := by
  classical
  have hz : ∑ j ∈ Finset.univ.erase i, (e.val j : ℕ) = 0 := by
    have hs := Finset.sum_erase_add Finset.univ (fun j => (e.val j : ℕ)) (Finset.mem_univ i)
    rw [e.property, hi] at hs
    omega
  apply Subtype.ext
  funext j
  apply Fin.ext
  by_cases hji : j = i
  · subst j
    simpa [doubleAllocation] using hi
  · have hj := Finset.single_le_sum (s := Finset.univ.erase i)
      (fun k _ => Nat.zero_le (e.val k : ℕ)) (show j ∈ Finset.univ.erase i by simp [hji])
    rw [hz] at hj
    simp [doubleAllocation, hji, Nat.eq_zero_of_le_zero hj]

theorem bad_allocation_double_bijective {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) :
    Function.Bijective (fun i : {i : Fin r // m i = 1} =>
      (⟨doubleAllocation i.val, by
        intro h
        have hi := h i.val
        simpa [doubleAllocation, i.property] using hi⟩ :
          {e : DegreeAllocation r 2 // ¬ ∀ i, (e.val i : ℕ) ≤ m i})) := by
  classical
  constructor
  · intro i j hij
    apply Subtype.ext
    by_contra hne
    have he := congrArg (fun e => (e.val.val i.val : ℕ)) hij
    simp [doubleAllocation, hne] at he
  · intro e
    have hb := e.property
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    have ht := (e.val.val i).isLt
    have hm' := hm i
    have hei : (e.val.val i : ℕ) = 2 := by omega
    have hmi : m i = 1 := by omega
    refine ⟨⟨i, hmi⟩, ?_⟩
    exact Subtype.ext (allocation_eq_double_of_component_two e.val i hei).symm

theorem allocationCount_two {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) :
    allocationCount m 2 = (Finset.univ.filter (fun i => 2 ≤ m i)).card + r.choose 2 := by
  classical
  let P := fun e : DegreeAllocation r 2 => ∀ i, (e.val i : ℕ) ≤ m i
  have hbad : Fintype.card {e : DegreeAllocation r 2 // ¬ P e} =
      Fintype.card {i : Fin r // m i = 1} :=
    (Fintype.card_congr (Equiv.ofBijective _ (bad_allocation_double_bijective m hm))).symm
  have hlabels : Fintype.card {i : Fin r // m i = 1} =
      r - (Finset.univ.filter (fun i => 2 ≤ m i)).card := by
    have hf : Finset.univ.filter (fun i => m i = 1) =
        Finset.univ.filter (fun i => ¬ 2 ≤ m i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hm i
      omega
    rw [Fintype.card_subtype, hf]
    simpa only [Fintype.card_subtype, Fintype.card_fin] using
      Fintype.card_subtype_compl (fun i : Fin r => 2 ≤ m i)
  have hgood : Fintype.card {e : DegreeAllocation r 2 // P e} =
      Fintype.card (DegreeAllocation r 2) - Fintype.card {e : DegreeAllocation r 2 // ¬ P e} := by
    simpa only [not_not] using Fintype.card_subtype_compl (fun e : DegreeAllocation r 2 => ¬ P e)
  have hbound : (Finset.univ.filter (fun i => 2 ≤ m i)).card ≤ r := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin r))) (p := fun i => 2 ≤ m i)
  have hc : (r + 1).choose 2 = r + r.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [Fintype.card_subtype, card_degreeAllocation, hbad, hlabels, Nat.multichoose_eq] at hgood
  change allocationCount m 2 = (r + 1).choose 2 -
    (r - (Finset.univ.filter (fun i => 2 ≤ m i)).card) at hgood
  rw [hc] at hgood
  omega

end AWZ.Geometry

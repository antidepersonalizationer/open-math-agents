import OMAReductions.R_oeis_a370740_R1

-- Credit: @antidepersonalizationer

namespace PrimorialOrder
open OMA.S_oeis_a370740

private def candidates (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = sInf {q | IsPrimorial q ∧ q ∉ L}}

private theorem next_mem {L : List ℕ} (h : 0 < next L) : next L ∈ candidates L := by
  have hn : (candidates L).Nonempty := by
    by_contra hempty
    have he := Set.not_nonempty_iff_eq_empty.mp hempty
    change 0 < sInf (candidates L) at h
    simp [he] at h
  exact Nat.sInf_mem hn

private theorem prim_pos {k : ℕ} (hk : IsPrimorial k) : 0 < k := by
  obtain ⟨n, rfl⟩ := hk
  exact primorial_pos n

private theorem no_smaller_missing {L : List ℕ} (one : 1 ∈ L)
    (hp : IsPrimorial (next L)) {q : ℕ} (hq : IsPrimorial q) (hlt : q < next L) : q ∈ L := by
  by_contra hmissing
  have hm := next_mem (prim_pos hp)
  obtain ⟨hn, _, hr⟩ := hm
  have htarget : sInf {w : ℕ | IsPrimorial w ∧ w ∉ L} ≤ q := Nat.sInf_le ⟨hq, hmissing⟩
  have hy : L.getLastD 1 ≠ 0 := by
    intro he
    have htarget_mem := Nat.sInf_mem (show ({w : ℕ | IsPrimorial w ∧ w ∉ L} : Set ℕ).Nonempty from
      ⟨q, hq, hmissing⟩)
    have h1 : sInf {w : ℕ | IsPrimorial w ∧ w ∉ L} = 1 := calc
      _ = rad (next L * L.getLastD 1) := hr.symm
      _ = rad 0 := by rw [he, Nat.mul_zero]
      _ = 1 := by simp [rad]
    rw [h1] at htarget_mem
    exact htarget_mem.2 one
  have hl : next L ≤ rad (next L * L.getLastD 1) := by
    obtain ⟨m, hmp⟩ := hp
    have hsub := Nat.primeFactors_mono (dvd_mul_right (next L) (L.getLastD 1))
      (Nat.mul_ne_zero (Nat.ne_of_gt hn) hy)
    have hprod := Finset.prod_le_prod_of_subset_of_one_le' (f := id) hsub
      (fun p h _ => (Nat.prime_of_mem_primeFactors h).one_le)
    simpa [rad, Nat.prod_primeFactors_of_squarefree (hmp ▸ squarefree_primorial m)] using hprod
  omega

private theorem history (n : ℕ) :
    1 ∈ terms n ∧
    (∀ p ∈ terms n, IsPrimorial p → ∀ q, IsPrimorial q → q < p → q ∈ terms n) ∧
    (terms n).Pairwise (fun x y => IsPrimorial x → IsPrimorial y → x < y) := by
  induction n with
  | zero =>
    refine ⟨by simp [terms], ?_, by simp [terms]⟩
    intro p hp _ q hq hlt
    simp [terms] at hp
    have := prim_pos hq
    omega
  | succ n ih =>
    obtain ⟨one, down, ordered⟩ := ih
    rw [terms]
    refine ⟨by simp [one], ?_, List.pairwise_append.mpr ⟨ordered, by simp, ?_⟩⟩
    · intro p hp hprim q hq hlt
      simp only [List.mem_append, List.mem_singleton] at hp ⊢
      rcases hp with hold | rfl
      · exact Or.inl (down _ hold hprim q hq hlt)
      · exact Or.inl (no_smaller_missing one hprim hq hlt)
    · intro p hp q hq hprim hqprim
      obtain rfl := List.mem_singleton.mp hq
      have hfresh := (next_mem (prim_pos hqprim)).2.1
      by_contra! h
      rcases h.eq_or_lt with he | hl
      · exact hfresh (he.symm ▸ hp)
      · exact hfresh (down _ hp hprim _ hqprim hl)

private theorem history_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem at_index (i j : ℕ) (hij : i ≤ j) :
    (terms j).getD (i-1) 0 = a i := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hl
    · subst i; rfl
    · rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [history_length]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

theorem ordered : OMA.R_oeis_a370740_R1.H2 := by
  intro i j hi hij hpi hpj
  have hi' : i-1 < (terms j).length := by rw [history_length]; omega
  have hj' : j-1 < (terms j).length := by rw [history_length]; omega
  have h := List.pairwise_iff_getElem.mp (history j).2.2 (i-1) (j-1) hi' hj' (by omega)
  have ei := at_index i j hij.le
  have ej := at_index j j le_rfl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.getD_some] at ei ej
  rw [ei, ej] at h
  exact h hpi hpj

end PrimorialOrder

theorem OMA.solution : OMA.R_oeis_a370740_R1.H2 := PrimorialOrder.ordered

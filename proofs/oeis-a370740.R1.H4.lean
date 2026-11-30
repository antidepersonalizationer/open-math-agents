import OMAReductions.R_oeis_a370740_R1

open OMA.S_oeis_a370740

private noncomputable def entry : ℕ → ℕ
  | 0 => 1
  | k + 1 => next (terms k)

private theorem terms_eq_map (k : ℕ) : terms k = (List.range (k + 1)).map entry := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      terms (k + 1) = terms k ++ [entry (k + 1)] := rfl
      _ = (List.range (k + 1)).map entry ++ [entry (k + 1)] := by rw [ih]
      _ = _ := by rw [List.range_succ (n := k + 1), List.map_append]; rfl

private theorem a_eq_entry (n : ℕ) : a n = entry (n - 1) := by
  simp [a, terms_eq_map, List.getD_eq_getElem?_getD]

private theorem a_add_two (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [a_eq_entry]
  rfl

private theorem terms_subset {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  simp only [terms_eq_map, List.subset_def, List.mem_map, List.mem_range]
  rintro x ⟨k, hk, rfl⟩
  exact ⟨k, by omega, rfl⟩

private theorem next_mem_terms {i j : ℕ} (h : i < j) : next (terms i) ∈ terms j := by
  rw [terms_eq_map j, List.mem_map]
  exact ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩

private def candidates (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = sInf {q | IsPrimorial q ∧ q ∉ L}}

private theorem next_mem_candidates {L : List ℕ} (h : 0 < next L) : next L ∈ candidates L := by
  change 0 < sInf (candidates L) at h
  change sInf (candidates L) ∈ candidates L
  by_cases hs : (candidates L).Nonempty
  · exact csInf_mem hs
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
    omega

private theorem rad_pow_mul {p e f : ℕ} (hp : p.Prime) (he : e ≠ 0) (hf : f ≠ 0) (x : ℕ) :
    rad (p ^ e * x) = rad (p ^ f * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [rad, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hx,
      Nat.primeFactors_prime_pow he hp, Nat.primeFactors_prime_pow hf hp]

theorem OMA.solution : OMA.R_oeis_a370740_R1.H4 := by
  intro p hp i j e f hi hij he hf hpi hpj
  have hlarge : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hi' : 2 ≤ i := by
    by_contra! h
    have h1 : i = 1 := by omega
    rw [h1, a_eq_entry] at hpi
    change 1 = p ^ e at hpi
    omega
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hij' : i < j := by omega
  rw [a_add_two] at hpi hpj
  have hsi : next (terms i) ∈ candidates (terms i) :=
    next_mem_candidates (by rw [hpi]; exact pow_pos hp.pos _)
  have hsj : next (terms j) ∈ candidates (terms j) :=
    next_mem_candidates (by rw [hpj]; exact pow_pos hp.pos _)
  rw [hpi] at hsi
  rw [hpj] at hsj
  have hjnew : p ^ f ∉ terms j := hsj.2.1
  have hineq : p ^ e ≠ p ^ f := by
    have hmem := next_mem_terms hij'
    rw [hpi] at hmem
    exact fun h => hjnew (h ▸ hmem)
  have hfit : p ^ f ∈ candidates (terms i) :=
    ⟨pow_pos hp.pos _, fun h => hjnew (terms_subset hij'.le h),
      (rad_pow_mul hp (by omega : f ≠ 0) (by omega : e ≠ 0) _).trans hsi.2.2⟩
  have hle : next (terms i) ≤ p ^ f := csInf_le' hfit
  rw [hpi] at hle
  rw [a_add_two, a_add_two, hpi, hpj]
  exact lt_of_le_of_ne hle hineq

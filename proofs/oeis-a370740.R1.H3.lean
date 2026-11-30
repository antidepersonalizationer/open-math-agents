import OMAReductions.R_oeis_a370740_R1

-- Credit: @antidepersonalizationer

/-!
# Primes appear in increasing order in A370740

For every prime p, once the primorial formed from the primes below p occurs,
the very next term is p, as observed in the formula section of OEIS A370740.
We derive this from the greedy recurrence and show that every occurrence of
a larger prime requires p to have occurred already.

Source: https://oeis.org/A370740
-/

namespace PrimorialArithmetic

theorem prev_mul {p : ℕ} (hp : p.Prime) : primorial (p-1) * p = primorial p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp only [Nat.succ_sub_one]
  simp [primorial, Finset.prod_filter, Finset.prod_range_succ, hp]

theorem not_dvd_prev {p : ℕ} (hp : p.Prime) : ¬ p ∣ primorial (p-1) := by
  rw [hp.dvd_primorial_iff]
  have := hp.pos
  omega

theorem next_le {p m : ℕ} (_hp : p.Prime) (h : primorial (p-1) < primorial m) :
    primorial p ≤ primorial m := by
  apply primorial_mono
  by_contra! hmp
  exact (not_le_of_gt h) (primorial_mono (by omega))

theorem prev_lt_of_prime_dvd {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hd : q ∣ primorial m) : primorial (p-1) < primorial m := by
  have hqm := hq.dvd_primorial_iff.mp hd
  have hgt : primorial (p-1) < primorial p := by
    rw [← prev_mul hp]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (primorial_pos (p-1))
  exact lt_of_lt_of_le hgt (primorial_mono (by omega))

theorem dvd_of_le {a b : ℕ} (h : primorial a ≤ primorial b) : primorial a ∣ primorial b := by
  rcases le_total a b with hab | hba
  · exact primorial_dvd_primorial hab
  · rw [le_antisymm h (primorial_mono hba)]

theorem squarefree (n : ℕ) : Squarefree (primorial n) := squarefree_primorial n

end PrimorialArithmetic

namespace PrimorialGreedy

open OMA.S_oeis_a370740

noncomputable def target (L : List ℕ) : ℕ := sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}

def Eligible (L : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = target L

private theorem le_sum_of_entry {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem target_spec (L : List ℕ) : IsPrimorial (target L) ∧ target L ∉ L := by
  apply Nat.sInf_mem (s := {q : ℕ | IsPrimorial q ∧ q ∉ L})
  refine ⟨primorial (L.sum + 1), ⟨L.sum + 1, rfl⟩, ?_⟩
  intro h
  have := le_sum_of_entry h
  have hbound : L.sum + 1 ≤ primorial (L.sum + 1) := le_primorial_self
  omega

theorem target_le {L : List ℕ} {q : ℕ} (h : IsPrimorial q) (hn : q ∉ L) : target L ≤ q :=
  Nat.sInf_le (show q ∈ {k : ℕ | IsPrimorial k ∧ k ∉ L} from ⟨h, hn⟩)

theorem target_pos (L : List ℕ) : 0 < target L := by
  obtain ⟨m, hm⟩ := (target_spec L).1
  rw [hm]
  exact primorial_pos m

theorem primorial_dvd_of_le {p q : ℕ} (hp : IsPrimorial p) (hq : IsPrimorial q) (h : p ≤ q) :
    p ∣ q := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rcases le_total i j with hij | hji
  · exact primorial_dvd_primorial hij
  · rw [le_antisymm h (primorial_mono hji)]

theorem target_mono {L K : List ℕ} (h : L ⊆ K) : target L ≤ target K :=
  target_le (target_spec K).1 (fun hL => (target_spec K).2 (h hL))

theorem target_dvd_of_subset {L K : List ℕ} (h : L ⊆ K) : target L ∣ target K :=
  primorial_dvd_of_le (target_spec L).1 (target_spec K).1 (target_mono h)

theorem rad_prime_dvd {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hpx : p ∣ x) : p ∣ rad x :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx⟩)

theorem rad_dvd_rad_mul {k x : ℕ} (hk : 0 < k) (hx : 0 < x) : rad k ∣ rad (k * x) := by
  unfold rad
  apply Finset.prod_dvd_prod_of_subset
  exact Nat.primeFactors_mono (dvd_mul_right k x) (Nat.mul_ne_zero hk.ne' hx.ne')

theorem rad_primorial_mul {t x : ℕ} (ht : IsPrimorial t) (hx : 0 < x) (hdiv : rad x ∣ t) :
    rad (t * x) = t := by
  obtain ⟨m, rfl⟩ := ht
  have hm := primorial_ne_zero m
  have hsub : x.primeFactors ⊆ (primorial m).primeFactors := (Nat.prod_primeFactors_dvd_iff hm).mp hdiv
  unfold rad
  rw [Nat.primeFactors_mul hm hx.ne', Finset.union_eq_left.mpr hsub]
  exact Nat.prod_primeFactors_of_squarefree (squarefree_primorial m)

private structure Good (L : List ℕ) : Prop where
  one : 1 ∈ L
  nodup : L.Nodup
  mem : ∀ x ∈ L, 0 < x ∧ rad x ∣ target L

private theorem last_mem {L : List ℕ} (h : Good L) : L.getLastD 1 ∈ L := by
  have hne := List.ne_nil_of_mem h.one
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

private theorem target_eligible {L : List ℕ} (h : Good L) : Eligible L (target L) := by
  obtain ⟨hpos, hdiv⟩ := h.mem _ (last_mem h)
  exact ⟨target_pos L, (target_spec L).2, rad_primorial_mul (target_spec L).1 hpos hdiv⟩

private theorem next_eligible {L : List ℕ} (h : Good L) : Eligible L (next L) :=
  Nat.sInf_mem (s := {k | Eligible L k}) ⟨target L, target_eligible h⟩

private theorem good_append {L : List ℕ} (h : Good L) : Good (L ++ [next L]) := by
  have hs := next_eligible h
  obtain ⟨hn, hfresh, hr⟩ := hs
  have hsubset : L ⊆ L ++ [next L] := fun _ hx => List.mem_append_left _ hx
  have hdiv := target_dvd_of_subset hsubset
  refine ⟨hsubset h.one, List.nodup_append.mpr ⟨h.nodup, by simp, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun hab => hfresh (hab ▸ ha)
  · intro x hx
    rcases List.mem_append.mp hx with hold | hnew
    · obtain ⟨hp, hd⟩ := h.mem _ hold
      exact ⟨hp, hd.trans hdiv⟩
    · obtain rfl := List.mem_singleton.mp hnew
      have hd := rad_dvd_rad_mul hn (h.mem _ (last_mem h)).1
      rw [hr] at hd
      exact ⟨hn, hd.trans hdiv⟩

private theorem history_good (n : ℕ) : Good (terms n) := by
  induction n with
  | zero =>
    refine ⟨by simp [terms], by simp [terms], ?_⟩
    intro x hx
    have hx1 : x = 1 := List.mem_singleton.mp hx
    simp [hx1, rad]
  | succ n ih => exact good_append ih

theorem step_spec (n : ℕ) : Eligible (terms n) (next (terms n)) := next_eligible (history_good n)

theorem step_le (n : ℕ) {k : ℕ} (h : Eligible (terms n) k) : next (terms n) ≤ k :=
  Nat.sInf_le (s := {k | Eligible (terms n) k}) h

theorem next_le_target (n : ℕ) : next (terms n) ≤ target (terms n) :=
  step_le n (target_eligible (history_good n))

theorem one_mem_terms (n : ℕ) : 1 ∈ terms n := (history_good n).one

theorem terms_nodup (n : ℕ) : (terms n).Nodup := (history_good n).nodup

theorem term_pos {n x : ℕ} (hx : x ∈ terms n) : 0 < x := ((history_good n).mem _ hx).1

theorem term_rad_dvd {n x : ℕ} (hx : x ∈ terms n) : rad x ∣ target (terms n) :=
  ((history_good n).mem _ hx).2

theorem term_prime_dvd {n x p : ℕ} (hx : x ∈ terms n) (hp : p.Prime) (hpx : p ∣ x) :
    p ∣ target (terms n) := (rad_prime_dvd (term_pos hx).ne' hp hpx).trans (term_rad_dvd hx)

theorem last_mem_terms (n : ℕ) : (terms n).getLastD 1 ∈ terms n := last_mem (history_good n)

theorem history_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem at_index (i j : ℕ) (hij : i ≤ j) : (terms j).getD (i - 1) 0 = a i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hl
    · subst i
      rfl
    · rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [history_length]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

theorem history_pairwise_to_a {r : ℕ → ℕ → Prop} (h : ∀ n, (terms n).Pairwise r)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : r (a i) (a j) := by
  have hi' : i - 1 < (terms j).length := by rw [history_length]; omega
  have hj' : j - 1 < (terms j).length := by rw [history_length]; omega
  have hh := List.pairwise_iff_getElem.mp (h j) (i - 1) (j - 1) hi' hj' (by omega)
  have ei := at_index i j hij.le
  have ej := at_index j j le_rfl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.getD_some] at ei ej
  rwa [ei, ej] at hh

end PrimorialGreedy

namespace PrimorialPrimeOrder

open OMA.S_oeis_a370740 PrimorialGreedy PrimorialArithmetic

private theorem rad_primorial (k : ℕ) : rad (primorial k) = primorial k :=
  Nat.prod_primeFactors_of_squarefree (squarefree_primorial k)

private theorem prefix_subset (n : ℕ) : terms n ⊆ terms (n+1) :=
  fun _ hx => List.mem_append_left _ hx

private theorem appended_mem (n : ℕ) : next (terms n) ∈ terms (n+1) := by
  simp [terms]

/-- Immediately after the product of primes below p comes p, when no old term contains p. -/
theorem prime_after_last (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hlast : (terms n).getLastD 1 = primorial (p-1))
    (hnone : ∀ x ∈ terms n, ¬ p ∣ x) : next (terms n) = p := by
  have hc : primorial (p-1) ∈ terms n := hlast ▸ last_mem_terms n
  have hdiv := term_rad_dvd hc
  rw [rad_primorial] at hdiv
  have hclt : primorial (p-1) < target (terms n) := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (target_pos _) hdiv) ?_
    exact fun he => (target_spec _).2 (he ▸ hc)
  have hpd : p ∣ primorial p := hp.dvd_primorial_iff.mpr le_rfl
  have htar : target (terms n) = primorial p := by
    apply le_antisymm
    · exact target_le ⟨p, rfl⟩ (fun hm => hnone _ hm hpd)
    · obtain ⟨m, hm⟩ := (target_spec (terms n)).1
      rw [hm] at hclt ⊢
      exact next_le hp hclt
  have hcandidate : Eligible (terms n) p := by
    refine ⟨hp.pos, fun hm => hnone p hm dvd_rfl, ?_⟩
    rw [hlast, Nat.mul_comm, prev_mul hp, rad_primorial, htar]
  have hs := step_spec n
  have hr : p ∣ rad (next (terms n) * (terms n).getLastD 1) := by
    rw [hs.2.2, htar]
    exact hpd
  have hfactor := hp.dvd_mul.mp (hr.trans (Nat.prod_primeFactors_dvd _))
  have hnext := hfactor.resolve_right (hlast ▸ not_dvd_prev hp)
  exact le_antisymm (step_le n hcandidate) (Nat.le_of_dvd hs.1 hnext)

/-- The prefix ending in the first appearance of the preceding primorial contains
no multiple of p. Its old target was bounded by that missing primorial. -/
theorem no_multiple_before (n : ℕ) {p : ℕ} (hp : p.Prime)
    (he : next (terms n) = primorial (p-1)) : ∀ x ∈ terms (n+1), ¬ p ∣ x := by
  have hmissing : primorial (p-1) ∉ terms n := he ▸ (step_spec n).2.1
  have hle := target_le (L := terms n) (q := primorial (p-1)) ⟨p-1, rfl⟩ hmissing
  have hd := primorial_dvd_of_le (target_spec (terms n)).1 ⟨p-1, rfl⟩ hle
  intro x hx hpx
  rcases List.mem_append.mp hx with hold | hnew
  · exact not_dvd_prev hp ((term_prime_dvd hold hp hpx).trans hd)
  · rw [List.mem_singleton.mp hnew, he] at hpx
    exact not_dvd_prev hp hpx

private theorem follows_mem (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hc : primorial (p-1) ∈ terms n) : p ∈ terms (n+1) := by
  induction n with
  | zero =>
    have he : primorial (p-1) = 1 := List.mem_singleton.mp hc
    have hl : (terms 0).getLastD 1 = primorial (p-1) := he.symm
    have hnone : ∀ x ∈ terms 0, ¬ p ∣ x := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hp.not_dvd_one
    exact prime_after_last 0 hp hl hnone ▸ appended_mem 0
  | succ n ih =>
    rcases List.mem_append.mp hc with hold | hnew
    · exact prefix_subset _ (ih hold)
    · have he : next (terms n) = primorial (p-1) := (List.mem_singleton.mp hnew).symm
      have hl : (terms (n+1)).getLastD 1 = primorial (p-1) := by
        simpa [terms] using he
      exact prime_after_last (n+1) hp hl (no_multiple_before n hp he) ▸ appended_mem (n+1)

/-- A newly emitted prime has every smaller prime already in the old prefix. -/
private theorem smaller_mem (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hq : (next (terms n)).Prime) (hpq : p < next (terms n)) : p ∈ terms n := by
  have hs := step_spec n
  have hd : next (terms n) ∣ target (terms n) := by
    rw [← hs.2.2]
    apply rad_prime_dvd _ hq (dvd_mul_right _ _)
    exact Nat.mul_ne_zero hq.ne_zero (term_pos (last_mem_terms n)).ne'
  obtain ⟨m, hm⟩ := (target_spec (terms n)).1
  have hlt : primorial (p-1) < target (terms n) := by
    rw [hm] at hd ⊢
    exact prev_lt_of_prime_dvd hp hq hpq hd
  have hc : primorial (p-1) ∈ terms n := by
    by_contra hn
    exact (not_le_of_gt hlt) (target_le ⟨p-1, rfl⟩ hn)
  rcases List.mem_append.mp (follows_mem n hp hc) with hold | hnew
  · exact hold
  · exact (hpq.ne (List.mem_singleton.mp hnew)).elim

private theorem history (n : ℕ) :
    (∀ q ∈ terms n, q.Prime → ∀ p, p.Prime → p < q → p ∈ terms n) ∧
    (terms n).Pairwise (fun x y => x.Prime → y.Prime → x < y) := by
  induction n with
  | zero =>
    refine ⟨?_, by simp [terms]⟩
    intro q hq hprime
    exact (Nat.not_prime_one (List.mem_singleton.mp hq ▸ hprime)).elim
  | succ n ih =>
    obtain ⟨down, ordered⟩ := ih
    rw [terms]
    refine ⟨?_, List.pairwise_append.mpr ⟨ordered, by simp, ?_⟩⟩
    · intro q hq hprime p hp hpq
      rcases List.mem_append.mp hq with hold | hnew
      · exact List.mem_append_left _ (down _ hold hprime _ hp hpq)
      · obtain rfl := List.mem_singleton.mp hnew
        exact List.mem_append_left _ (smaller_mem n hp hprime hpq)
    · intro p hmem q hnew hp hq
      obtain rfl := List.mem_singleton.mp hnew
      by_contra! h
      rcases h.eq_or_lt with he | hl
      · exact (step_spec n).2.1 (he.symm ▸ hmem)
      · exact (step_spec n).2.1 (down _ hmem hp _ hq hl)

theorem ordered : OMA.R_oeis_a370740_R1.H3 := by
  intro i j hi hij hpi hpj
  exact history_pairwise_to_a (fun n => (history n).2) hi hij hpi hpj

end PrimorialPrimeOrder

theorem OMA.solution : OMA.R_oeis_a370740_R1.H3 := PrimorialPrimeOrder.ordered

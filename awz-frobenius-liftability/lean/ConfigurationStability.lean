import ConfigurationQuotient
import Weights

/-! Finite collision arguments used by the geometric quotient charts.
These statements are independent of the characteristic and of a choice
of coordinates on the projective line. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AWZ.Geometry
variable {n : ℕ} {α : Type*} [DecidableEq α]

def collisionLabels (q : Fin n → α) (a : α) : Finset (Fin n) :=
  Finset.univ.filter (fun i => q i = a)

def StableConfiguration (w : Fin n → ℕ) (q : Fin n → α) : Prop :=
  ∀ a, 2 * ∑ i ∈ collisionLabels q a, w i < ∑ i, w i

def SemistableConfiguration (w : Fin n → ℕ) (q : Fin n → α) : Prop :=
  ∀ a, 2 * ∑ i ∈ collisionLabels q a, w i ≤ ∑ i, w i

theorem stable_iff_no_heavy_collisions (w : Fin n → ℕ)
    (hwall : ∀ I : Finset (Fin n), 2 * ∑ i ∈ I, w i ≠ ∑ i, w i)
    (q : Fin n → α) : StableConfiguration w q ↔
      ∀ I : Finset (Fin n), (∑ i, w i) < 2 * ∑ i ∈ I, w i →
        ¬ ∀ (i : I) (j : I), q i = q j := by
  constructor
  · intro hs I hheavy hcollision
    have hne : I.Nonempty := by
      by_contra h
      have hempty := Finset.not_nonempty_iff_eq_empty.mp h
      simp [hempty] at hheavy
    obtain ⟨i, hi⟩ := hne
    have hsubset : I ⊆ collisionLabels q (q i) := by
      intro j hj
      simp only [collisionLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcollision ⟨j, hj⟩ ⟨i, hi⟩
    have hbound := Finset.sum_le_sum_of_subset hsubset (f := w)
    have hsmall := hs (q i)
    omega
  · intro h a
    have hneq := hwall (collisionLabels q a)
    by_contra hn
    have hheavy : (∑ i, w i) < 2 * ∑ i ∈ collisionLabels q a, w i := by omega
    apply h (collisionLabels q a) hheavy
    intro i j
    have hi : q i = a := (Finset.mem_filter.mp i.property).2
    have hj : q j = a := (Finset.mem_filter.mp j.property).2
    exact hi.trans hj.symm

theorem no_wall_semistable_iff_stable (w : Fin n → ℕ)
    (hwall : ∀ I : Finset (Fin n), 2 * ∑ i ∈ I, w i ≠ ∑ i, w i)
    (q : Fin n → α) : SemistableConfiguration w q ↔ StableConfiguration w q := by
  constructor
  · intro h a
    exact lt_of_le_of_ne (h a) (hwall (collisionLabels q a))
  · intro h a
    exact (h a).le

/-- A stable configuration has three distinct marked points. This is
the exact finite assertion needed to cover it by normalization charts. -/
theorem stable_exists_distinct_triple (w : Fin n → ℕ) (q : Fin n → α)
    (hstable : StableConfiguration w q) (i : Fin n) :
    ∃ j k, q i ≠ q j ∧ q i ≠ q k ∧ q j ≠ q k := by
  have hj : ∃ j, q i ≠ q j := by
    by_contra h
    have hall : ∀ j, q j = q i := by simpa [eq_comm] using h
    have hfull : collisionLabels q (q i) = Finset.univ := by
      ext j
      simp [collisionLabels, hall]
    have hbad := hstable (q i)
    rw [hfull] at hbad
    omega
  obtain ⟨j, hij⟩ := hj
  by_contra h
  have htwo : ∀ k, q k = q i ∨ q k = q j := by
    intro k
    by_contra hk
    apply h
    exact ⟨j, k, hij, Ne.symm (not_or.mp hk).1, Ne.symm (not_or.mp hk).2⟩
  have hpartition : (∑ k ∈ collisionLabels q (q i), w k) +
      (∑ k ∈ collisionLabels q (q j), w k) = ∑ k, w k := by
    simp only [collisionLabels, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases htwo k with hki | hkj
    · simp [hki, hij]
    · simp [hkj, hij.symm]
  have ha := hstable (q i)
  have hb := hstable (q j)
  omega

theorem stable_heavy_pair_distinct (w : Fin n → ℕ) (q : Fin n → α)
    (hstable : StableConfiguration w q) (i j : Fin n) (hij : i ≠ j)
    (hheavy : (∑ k, w k) < 2 * (w i + w j)) : q i ≠ q j := by
  intro heq
  have hsubset : {i, j} ⊆ collisionLabels q (q i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [collisionLabels, heq]
  have hbound := Finset.sum_le_sum_of_subset hsubset (f := w)
  rw [Finset.sum_pair hij] at hbound
  have h := hstable (q i)
  omega

theorem stable_exists_third (w : Fin n → ℕ) (q : Fin n → α)
    (hstable : StableConfiguration w q) (i j : Fin n) :
    ∃ k, q i ≠ q k ∧ q j ≠ q k := by
  obtain ⟨a, b, hia, hib, hab⟩ := stable_exists_distinct_triple w q hstable i
  by_cases ha : q a = q j
  · exact ⟨b, hib, fun h => hab (ha.trans h)⟩
  · exact ⟨a, hia, Ne.symm ha⟩

theorem distinct_configuration_stable (w : Fin n → ℕ) (q : Fin n → α)
    (hinj : Function.Injective q) (hsingle : ∀ i, 2 * w i < ∑ j, w j)
    (hpositive : 0 < ∑ j, w j) : StableConfiguration w q := by
  intro a
  by_cases h : ∃ i, q i = a
  · obtain ⟨i, rfl⟩ := h
    have hsingleLabels : collisionLabels q (q i) = {i} := by
      ext j
      simp [collisionLabels, hinj.eq_iff]
    simpa [hsingleLabels] using hsingle i
  · have hempty : collisionLabels q a = ∅ := by
      ext i
      simp only [collisionLabels, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hi
      exact h ⟨i, hi⟩
    simpa [hempty] using hpositive

end AWZ.Geometry

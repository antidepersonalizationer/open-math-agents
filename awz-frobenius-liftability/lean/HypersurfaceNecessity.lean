import BidegreeObstruction
import ExternalGeometricToolkit

/-! The necessary half of Main Theorem A. The numerical list is a
conclusion derived from actual Bott vanishing, not its definition. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

def ToricMultidegree {r : ℕ} (m d : Fin r → ℕ) : Prop :=
  (r = 1 ∧ ∀ i, d i = 1) ∨
    (r = 2 ∧ ∃ i j, i ≠ j ∧ m i = 1 ∧ d j = 1)

namespace MultiprojectiveHypersurface

private theorem binary_degree_one {m d : Fin 2 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hd : ∀ i, 1 ≤ d i)
    (hM : 4 ≤ ∑ i, m i) (hB : BottVanishing H.structureMap)
    (i j : Fin 2) (hij : i ≠ j) (hi : m i = 1) : d j = 1 := by
  have hsum : (∑ t : Fin 2, m t) = m i + m j := by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, Nat.add_comm]
  have hm : 3 ≤ m j := by omega
  by_contra h
  have hdj : 2 ≤ d j := by have := hd j; omega
  obtain ⟨H', e, he⟩ := External.binary_hypersurface_presentation K H i j hij hi
  have hB' := (External.bott_vanishing_iso K H.structureMap H'.structureMap e he).mp hB
  exact H'.bidegree_not_bott hm (hd i) hdj hB'

theorem bott_implies_toric_multidegree {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i)
    (hB : BottVanishing H.structureMap) : ToricMultidegree m d := by
  obtain hr₁ | ⟨hr₂, i, hi⟩ := H.exterior_square_ambient_classification hr hm hd hM hB
  · subst r
    left
    refine ⟨rfl, ?_⟩
    intro i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    by_contra h
    have hd₀ : 2 ≤ d 0 := by have := hd 0; omega
    have hm₀ : 4 ≤ m 0 := by simpa using hM
    exact External.ordinary_hypersurface_not_bott K H hm₀ hd₀ hB
  · subst r
    right
    refine ⟨rfl, ?_⟩
    fin_cases i
    · exact ⟨0, 1, by decide, hi, H.binary_degree_one hd hM hB 0 1 (by decide) hi⟩
    · exact ⟨1, 0, by decide, hi, H.binary_degree_one hd hM hB 1 0 (by decide) hi⟩

end MultiprojectiveHypersurface
end AWZ.Geometry

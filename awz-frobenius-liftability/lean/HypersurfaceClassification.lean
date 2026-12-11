import HypersurfaceNecessity
import LinearFamilyScroll

/-! Main Theorem A. The actual geometric properties BottVanishing,
IsToric and GloballyFLiftable are related to the multidegree list by
checked implications. They are not defined using that list. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem toric_multidegree_implies_toric {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hm : ∀ i, 1 ≤ m i)
    (h : ToricMultidegree m d) : IsToric H.structureMap := by
  rcases h with ⟨hr, hd⟩ | ⟨hr, i, j, hij, hi, hdj⟩
  · subst r
    exact External.ordinary_hyperplane_toric K H (hm 0) (hd 0)
  · subst r
    obtain ⟨H', e, he⟩ := External.binary_hypersurface_presentation K H i j hij hi
    have hT : IsToric H'.structureMap := H'.bidegree_one_toric
      (by rfl) (by simpa using hdj) (by simpa using hm j)
    exact (External.toric_iso K _ _ e he).mpr hT

/-- Main Theorem A in arbitrary characteristic, with its two
characteristic-independent equivalences. -/
theorem hypersurface_classification {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i) :
    (BottVanishing H.structureMap ↔ IsToric H.structureMap) ∧
      (IsToric H.structureMap ↔ ToricMultidegree m d) := by
  have hN := H.bott_implies_toric_multidegree hr hm hd hM
  have hT := H.toric_multidegree_implies_toric hm
  have hB : IsToric H.structureMap → BottVanishing H.structureMap :=
    External.toric_bott K H.structureMap
  exact ⟨⟨fun h => hT (hN h), hB⟩, ⟨fun h => hN (hB h), hT⟩⟩

/-- The positive-characteristic part of Main Theorem A. Perfectness
is obtained from algebraic closedness, not added as a new hypothesis. -/
theorem hypersurface_frobenius_classification (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i) :
    (GloballyFLiftable p K H.scheme H.structureMap ↔ IsToric H.structureMap) ∧
      (GloballyFLiftable p K H.scheme H.structureMap ↔ ToricMultidegree m d) := by
  have : PerfectRing K p := inferInstance
  obtain ⟨hBT, hTD⟩ := H.hypersurface_classification hr hm hd hM
  have hFB : GloballyFLiftable p K H.scheme H.structureMap → BottVanishing H.structureMap :=
    External.frobenius_liftable_bott K p H.structureMap
  have hTF : IsToric H.structureMap → GloballyFLiftable p K H.scheme H.structureMap :=
    External.toric_frobenius_liftable K p H.structureMap
  have hFT : GloballyFLiftable p K H.scheme H.structureMap ↔ IsToric H.structureMap :=
    ⟨fun h => hBT.mp (hFB h), hTF⟩
  exact ⟨hFT, hFT.trans hTD⟩

end AWZ.Geometry.MultiprojectiveHypersurface

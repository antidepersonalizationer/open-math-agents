import ExternalLinearGeometry
import ExternalGeometricToolkit

/-! The internal argument for the projective-scroll cases of Main
Theorem A. The actual chart coefficients are shown to have no common
zero, rather than this fact being assumed in the presentation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] [IsAlgClosed K]

theorem smooth_linear_family_row_epi {n : ℕ} {a : ℤ}
    (φ : P1LinearMap K n a) (hφ : φ ≠ 0) (hn : 1 ≤ n)
    [Smooth (linearFamilyStructureMap K φ)] : Epi φ.hom := by
  let A := (External.p1_line_atlas K a).some
  let i : Fin (n + 1) := ⟨0, by omega⟩
  let j : Fin (n + 1) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have he := congrArg Fin.val h; simp [i, j] at he
  apply (External.bundle_row_epi_iff K A φ).mpr
  constructor
  · intro t
    have hJ := AWZ.linearFamilyJacobianCondition_of_raw (coefficientOnChart K A.first φ)
      (External.smooth_linear_family_raw_jacobian K φ hφ A.first)
    exact AWZ.coefficients_no_common_zero i j hij _ hJ t
  · intro t
    have hJ := AWZ.linearFamilyJacobianCondition_of_raw (coefficientOnChart K A.second φ)
      (External.smooth_linear_family_raw_jacobian K φ hφ A.second)
    exact AWZ.coefficients_no_common_zero i j hij _ hJ t

def LinearFamilySplitModel {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a)
    (c : Fin n → ℤ) :=
  {e : linearFamilyScheme K φ ≅ (projectiveSpace K 1).projectiveBundle
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K n c)) //
    e.hom ≫ ((projectiveSpace K 1).projectiveBundleToBase
      ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K n c)) ≫
        (projectiveSpaceOver K 1).hom) = linearFamilyStructureMap K φ}

theorem linear_family_split_model {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) [Epi φ.hom] :
    ∃ c : Fin n → ℤ, Nonempty (LinearFamilySplitModel K φ c) := by
  let hE := External.linear_quotient_locally_free K φ
  let E : FiniteLocallyFreeSheaf (projectiveSpace K 1) := ⟨(linearFamilyQuotient K φ).obj, hE⟩
  have hRank : ∀ x, E.rank x = n := External.linear_quotient_rank K φ hE
  obtain ⟨c, ⟨eE⟩⟩ := External.p1_vector_bundle_splits K E n hRank
  let eQ : linearFamilyQuotient K φ ≅ (FiniteLocallyFreeSheaf.toQuasicoherent _).obj E :=
    ObjectProperty.isoMk _ (Iso.refl _)
  let eSplit := eQ ≪≫ (FiniteLocallyFreeSheaf.toQuasicoherent _).mapIso eE
  let eP := Scheme.projectiveBundleCongr eSplit.symm
  refine ⟨c, ⟨⟨eP, ?_⟩⟩⟩
  change eP.hom ≫ (_ ≫ (projectiveSpaceOver K 1).hom) = _ ≫ (projectiveSpaceOver K 1).hom
  rw [← Category.assoc]
  exact congrArg (fun f => f ≫ (projectiveSpaceOver K 1).hom)
    (Scheme.projectiveBundleCongr_hom_toBase eSplit.symm)

theorem linear_family_toric_of_epi {n : ℕ} {a : ℤ}
    (φ : P1LinearMap K n a) [Epi φ.hom] (hn : 1 ≤ n) : IsToric (linearFamilyStructureMap K φ) := by
  obtain ⟨c, ⟨eP, heP⟩⟩ := linear_family_split_model K φ
  exact (External.toric_iso K _ _ eP heP).mpr (External.split_p1_projective_bundle_toric K n hn c)

namespace MultiprojectiveHypersurface
variable {K} {m d : Fin 2 → ℕ} (H : MultiprojectiveHypersurface K m d)

theorem bidegree_one_split_scroll (hm : m 0 = 1) (hd : d 1 = 1) (hn : 1 ≤ m 1) :
    ∃ c : Fin (m 1) → ℤ,
      ∃ e : H.scheme ≅ (projectiveSpace K 1).projectiveBundle
        ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K (m 1) c)),
        e.hom ≫ ((projectiveSpace K 1).projectiveBundleToBase
          ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K (m 1) c)) ≫
            (projectiveSpaceOver K 1).hom) = H.structureMap := by
  obtain ⟨φ, hφ, e, he⟩ := External.bidegree_one_linear_presentation K H hm hd
  have : Smooth H.structureMap := H.smooth
  have heInv : e.inv ≫ H.structureMap = linearFamilyStructureMap K φ := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have : Smooth (linearFamilyStructureMap K φ) := by rw [← heInv]; infer_instance
  have : Epi φ.hom := smooth_linear_family_row_epi K φ hφ hn
  obtain ⟨c, ⟨eP, heP⟩⟩ := linear_family_split_model K φ
  refine ⟨c, e ≪≫ eP, ?_⟩
  simpa only [Iso.trans_hom, Category.assoc, heP] using he

theorem bidegree_one_toric (hm : m 0 = 1) (hd : d 1 = 1) (hn : 1 ≤ m 1) : IsToric H.structureMap := by
  obtain ⟨φ, hφ, e, he⟩ := External.bidegree_one_linear_presentation K H hm hd
  have : Smooth H.structureMap := H.smooth
  have heInv : e.inv ≫ H.structureMap = linearFamilyStructureMap K φ := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have : Smooth (linearFamilyStructureMap K φ) := by rw [← heInv]; infer_instance
  have : Epi φ.hom := smooth_linear_family_row_epi K φ hφ hn
  exact (External.toric_iso K _ _ e he).mpr (linear_family_toric_of_epi K φ hn)

end MultiprojectiveHypersurface
end AWZ.Geometry

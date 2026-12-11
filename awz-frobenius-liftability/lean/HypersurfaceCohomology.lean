import CohomologyExactBounds
import DivisorRestriction

/-! The restriction and conormal comparisons used to compute H¹(Ω_X).
The hypotheses here are only vanishings of explicitly specified ambient
sheaves. The dimension of H¹(Ω_X) itself is not assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)

def ambientCotangentBundle : FiniteLocallyFreeSheaf (multiprojectiveSpace K m) := by
  have : Smooth (multiprojectiveSpace K m ↘ fieldBase K) := multiprojective_smooth K m
  exact FiniteLocallyFreeSheaf.relativeDifferentials K (multiprojectiveSpace K m)

namespace MultiprojectiveHypersurface
variable {K m} {d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)

/-- Ambient ideal vanishings imply the vanishing of the actual restricted
ideal line, through the tensor restriction sequence. -/
theorem idealLine_vanishing_of_ambient (q : ℕ)
    (h₀ : Subsingleton (Cohomology H.ideal.sheaf q))
    (h₁ : Subsingleton (Cohomology (H.ideal.sheaf ⊗ H.ideal.sheaf) (q + 1))) :
    Subsingleton (Cohomology H.idealLine.obj q) := by
  let F := (InvertibleSheaf.toFiniteLocallyFree _).obj H.cartier.toInvertibleSheaf
  let S := DivisorRestriction.sequence H.ideal F
  have hv : Subsingleton (Cohomology S.X₃ q) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃
      (DivisorRestriction.sequence_shortExact H.ideal F) q (q + 1) rfl h₀ h₁
  let e : Cohomology S.X₃ q ≃ₗ[K] Cohomology H.idealLine.obj q :=
    DivisorRestriction.lastCohomologyEquiv H.ideal F K q
  exact e.symm.injective.subsingleton

/-- The conormal quotient map induces an isomorphism once the two ideal-line
groups vanish. This is proved from the actual long exact sequence. -/
def conormalCohomologyEquiv (i : ℕ)
    (h₀ : Subsingleton (Cohomology H.idealLine.obj i))
    (h₁ : Subsingleton (Cohomology H.idealLine.obj (i + 1))) :
    Cohomology H.conormalSequence.X₂ i ≃ₗ[K]
      Cohomology (H.scheme.relativeDifferentials K) i := by
  let S := H.conormalSequence
  have hs := H.conormalSequence_shortExact
  let g := cohomologyMapBaseLinear K H.scheme S.g i
  have hg : Function.Bijective g := by
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_surjective hs i (i + 1) rfl h₁⟩
    intro x hx
    obtain ⟨a, rfl⟩ :=
      (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap hs i x).mp hx
    exact (congrArg _ (h₀.elim a 0)).trans (map_zero _)
  exact LinearEquiv.ofBijective g hg

/-- The first cotangent cohomology of the hypersurface is identified with
that of the ambient product after the six ambient vanishings in Lemma 3.1. -/
def cotangentCohomologyEquivOfAmbientVanishing
    (hI₁ : Subsingleton (Cohomology H.ideal.sheaf 1))
    (hI₂ : Subsingleton (Cohomology H.ideal.sheaf 2))
    (hII₂ : Subsingleton (Cohomology (H.ideal.sheaf ⊗ H.ideal.sheaf) 2))
    (hII₃ : Subsingleton (Cohomology (H.ideal.sheaf ⊗ H.ideal.sheaf) 3))
    (hΩI₁ : Subsingleton (Cohomology
      ((ambientCotangentBundle K m).obj ⊗ H.ideal.sheaf) 1))
    (hΩI₂ : Subsingleton (Cohomology
      ((ambientCotangentBundle K m).obj ⊗ H.ideal.sheaf) 2)) :
    Cohomology ((ambientCotangentBundle K m).obj) 1 ≃ₗ[K]
      Cohomology (H.scheme.relativeDifferentials K) 1 :=
  (DivisorRestriction.cohomologyRestrictionEquiv H.ideal (ambientCotangentBundle K m) K
    1 hΩI₁ hΩI₂).trans
      (H.conormalCohomologyEquiv 1
        (H.idealLine_vanishing_of_ambient 1 hI₁ hII₂)
        (H.idealLine_vanishing_of_ambient 2 hI₂ hII₃))

end MultiprojectiveHypersurface
end AWZ.Geometry

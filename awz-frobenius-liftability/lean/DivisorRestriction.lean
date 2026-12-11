import MultiprojectiveGeometry
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! Restriction exact sequences with their actual closed-immersion cohomology
comparisons. The vanishing inputs are kept explicit and will be supplied by
the projective-space and product computations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry.DivisorRestriction
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (F : FiniteLocallyFreeSheaf X)

private def rawSequence : ShortComplex X.Modules :=
  (ShortComplex.mk I.sheafι I.toPushforwardSubscheme I.sheafι_toPushforwardSubscheme).map
    (tensorLeft F.obj)

def sequence : ShortComplex X.Modules :=
  let S := rawSequence I F
  ShortComplex.mk (S.f ≫ (ρ_ F.obj).hom)
    ((ρ_ F.obj).inv ≫ S.g ≫ (I.tensorPushforwardSubschemeIso F).hom) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, S.zero, Limits.zero_comp])

theorem sequence_shortExact : (sequence I F).ShortExact := by
  have hs : (rawSequence I F).ShortExact := I.shortExact_tensor_toPushforwardSubscheme F.obj
  let e : rawSequence I F ≅ sequence I F :=
    ShortComplex.isoMk (Iso.refl _) (ρ_ F.obj) (I.tensorPushforwardSubschemeIso F)
      (by simp [sequence]) (by simp [sequence])
  exact ShortComplex.shortExact_of_iso e hs

theorem sequence_first : (sequence I F).X₁ = F.obj ⊗ I.sheaf := rfl
theorem sequence_middle : (sequence I F).X₂ = F.obj := rfl
theorem sequence_last : (sequence I F).X₃ =
    (pushforward I.subschemeι).obj ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj F).obj := rfl

variable (K : Type u) [Field K] [X.Over (fieldBase K)]

def lastCohomologyEquiv (i : ℕ) : Cohomology (sequence I F).X₃ i ≃ₗ[K]
    Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj F).obj i :=
  I.subschemeι.cohomologyPushforwardBaseLinearEquiv K _ i

/-- Restriction preserves cohomology when the adjacent kernel groups vanish. -/
def cohomologyRestrictionEquiv (i : ℕ)
    (h₀ : Subsingleton (Cohomology (F.obj ⊗ I.sheaf) i))
    (h₁ : Subsingleton (Cohomology (F.obj ⊗ I.sheaf) (i + 1))) :
    Cohomology F.obj i ≃ₗ[K]
      Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj F).obj i := by
  let S := sequence I F
  have hs := sequence_shortExact I F
  let g := cohomologyMapBaseLinear K X S.g i
  have hg : Function.Bijective g := by
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear]
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_surjective hs i (i + 1) rfl h₁⟩
    intro x hx
    obtain ⟨a, rfl⟩ :=
      (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap hs i x).mp hx
    exact (congrArg _ (h₀.elim a 0)).trans (map_zero _)
  exact (LinearEquiv.ofBijective g hg).trans (lastCohomologyEquiv I F K i)

/-- If the middle sheaf has zero adjacent cohomology, the connecting map
identifies the restricted group with the next kernel group. -/
def cohomologyConnectingEquiv (i : ℕ)
    (h₀ : Subsingleton (Cohomology F.obj i))
    (h₁ : Subsingleton (Cohomology F.obj (i + 1))) :
    Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj F).obj i ≃ₗ[K]
      Cohomology (F.obj ⊗ I.sheaf) (i + 1) := by
  let S := sequence I F
  have hs := sequence_shortExact I F
  let δ := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδBaseLinear K X hs i (i + 1) rfl
  have hδ : Function.Bijective δ := by
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyδBaseLinear]
    exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_bijective hs i (i + 1) rfl h₀ h₁
  exact (lastCohomologyEquiv I F K i).symm.trans (LinearEquiv.ofBijective δ hδ)

end AWZ.Geometry.DivisorRestriction

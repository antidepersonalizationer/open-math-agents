import AmbientVanishing
import ExternalAmpleness
import Arithmetic

/-! The complete exterior-square obstruction, Lemma 3.1 of the manuscript.
The ambient vanishings and the two actual cohomology dimensions are proved
before the lower bound and the classification of possible ambient products. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace AWZ.Geometry.MultiprojectiveHypersurface
universe u
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}
variable (H : MultiprojectiveHypersurface K m d)

def idealLineDualIsoPositiveRestriction : H.idealLine.dual.obj ≅
    ((InvertibleSheaf.pullback H.inclusion).obj
      (multiTwist K m (fun i => (d i : ℤ)))).obj :=
  ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible H.scheme).ι.mapIso
    (InvertibleSheaf.pullbackDualIso H.inclusion H.cartier.toInvertibleSheaf)).symm ≪≫
    (Scheme.Modules.pullback H.inclusion).mapIso H.idealDualIsoPositive

theorem idealLine_dual_ample (hd : ∀ i, 1 ≤ d i) :
    (LineBundleClass.mk H.idealLine.dual).IsAmple := by
  have heq := LineBundleClass.mk_eq_mk_iff.mpr ⟨H.idealLineDualIsoPositiveRestriction⟩
  rw [heq, ← LineBundleClass.pullback_mk]
  exact (External.multiTwist_ample K m (fun i => (d i : ℤ))
    (fun i => by have := hd i; omega)).pullback H.inclusion

theorem cotangent_h1 (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (hM : 4 ≤ ∑ i, m i) :
    Module.finrank K (Cohomology (H.scheme.relativeDifferentials K) 1) = r := by
  let e := H.cotangentCohomologyEquivOfAmbientVanishing
    (H.ambient_ideal_vanishing hm hd 1 (by omega))
    (H.ambient_ideal_vanishing hm hd 2 (by omega))
    (H.ambient_idealSquare_vanishing hm hd 2 (by omega))
    (H.ambient_idealSquare_vanishing hm hd 3 (by omega))
    (H.ambient_cotangentIdeal_vanishing hm hd 1 (by omega))
    (H.ambient_cotangentIdeal_vanishing hm hd 2 (by omega))
  exact e.finrank_eq.symm.trans (ambient_cotangent_h1 K m hm)

theorem exterior_conormal_middle_h1 (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) :
    Module.finrank K (Cohomology H.twistedExteriorConormalSequence.X₂ 1) =
      (Finset.univ.filter (fun i => 2 ≤ m i)).card + r.choose 2 := by
  let e := H.twistedMiddleCohomologyEquiv
    (H.ambient_twistedTwoForms_vanishing hm hd 1 (by omega))
    (H.ambient_twistedTwoForms_vanishing hm hd 2 (by omega))
  exact e.finrank_eq.trans (ambient_twoForms_h2 K m hm)

/-- Lemma 3.1, in the equivalent form avoiding truncated subtraction. -/
theorem exterior_square_lower_bound (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i)
    (hM : 4 ≤ ∑ i, m i) :
    (Finset.univ.filter (fun i => 2 ≤ m i)).card + r.choose 2 ≤
      r + Module.finrank K (Cohomology (bottSheaf H.structureMap 2 H.idealLine.dual) 1) := by
  have h := H.exterior_conormal_dimension_bound 1
  rw [H.exterior_conormal_middle_h1 hm hd, H.cotangent_h1 hm hd hM] at h
  exact h

/-- The ambient classification consequence of Lemma 3.1. -/
theorem exterior_square_ambient_classification (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i)
    (hB : BottVanishing H.structureMap) : r = 1 ∨ (r = 2 ∧ ∃ i, m i = 1) := by
  have h := H.exterior_conormal_rank_le_of_bott (H.idealLine_dual_ample hd) hB
  rw [H.exterior_conormal_middle_h1 hm hd, H.cotangent_h1 hm hd hM] at h
  exact AWZ.ambient_obstruction_classification hr m hm hM h

end AWZ.Geometry.MultiprojectiveHypersurface

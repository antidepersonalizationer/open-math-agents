import GeometryBott
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import Mathlib.AlgebraicGeometry.Limits

/-! Actual multiprojective ambient schemes and hypersurfaces. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def projectiveSpaceOver (n : ℕ) : Over (fieldBase K) :=
  Over.mk (TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K))

abbrev projectiveSpace (n : ℕ) : Scheme.{u} := (projectiveSpaceOver K n).left

def projectiveTwist (n : ℕ) (a : ℤ) : InvertibleSheaf (projectiveSpace K n) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) a,
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf K (Fin (n + 1) → K) a⟩

/-- The fiber product is built recursively over Spec K, so products are over
the ground field rather than over Spec Z. The empty product is Spec K. -/
def multiprojectiveOver : {r : ℕ} → (Fin r → ℕ) → Over (fieldBase K)
  | 0, _ => Over.mk (𝟙 (fieldBase K))
  | r + 1, m =>
    let tail := multiprojectiveOver (fun i : Fin r => m i.succ)
    Over.mk (pullback.snd (projectiveSpaceOver K (m 0)).hom tail.hom ≫ tail.hom)

abbrev multiprojectiveSpace {r : ℕ} (m : Fin r → ℕ) : Scheme.{u} :=
  (multiprojectiveOver K m).left

def multiprojectiveProjection : {r : ℕ} → (m : Fin r → ℕ) → (i : Fin r) →
    (multiprojectiveSpace K m ⟶ projectiveSpace K (m i))
  | 0, _, i => Fin.elim0 i
  | r + 1, m, i => Fin.cases
    (pullback.fst (projectiveSpaceOver K (m 0)).hom
      (multiprojectiveOver K (fun j : Fin r => m j.succ)).hom)
    (fun j => pullback.snd (projectiveSpaceOver K (m 0)).hom
      (multiprojectiveOver K (fun j : Fin r => m j.succ)).hom ≫
        multiprojectiveProjection (fun j : Fin r => m j.succ) j) i

instance multiprojective_smooth {r : ℕ} (m : Fin r → ℕ) :
    Smooth (multiprojectiveOver K m).hom := by
  induction r with
  | zero => exact inferInstanceAs (Smooth (𝟙 (fieldBase K)))
  | succ r ih =>
    have := ih (fun i : Fin r => m i.succ)
    change Smooth (pullback.snd (projectiveSpaceOver K (m 0)).hom
      (multiprojectiveOver K (fun i : Fin r => m i.succ)).hom ≫ _)
    have : Smooth (projectiveSpaceOver K (m 0)).hom := by
      change Smooth (TauCeti.SymmetricAlgebra.projToSpec K (Fin (m 0 + 1) → K))
      exact SmoothOfRelativeDimension.smooth (m 0) _
    infer_instance

instance multiprojective_proper {r : ℕ} (m : Fin r → ℕ) :
    IsProper (multiprojectiveOver K m).hom := by
  induction r with
  | zero => exact inferInstanceAs (IsProper (𝟙 (fieldBase K)))
  | succ r ih =>
    have := ih (fun i : Fin r => m i.succ)
    change IsProper (pullback.snd (projectiveSpaceOver K (m 0)).hom
      (multiprojectiveOver K (fun i : Fin r => m i.succ)).hom ≫ _)
    have : IsProper (projectiveSpaceOver K (m 0)).hom :=
      inferInstanceAs (IsProper (TauCeti.SymmetricAlgebra.projToSpec K (Fin (m 0 + 1) → K)))
    infer_instance

/-- The external tensor product O(a_1,...,a_r), in fixed factor order. -/
def multiTwist {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    InvertibleSheaf (multiprojectiveSpace K m) :=
  (List.ofFn fun i : Fin r =>
    (InvertibleSheaf.pullback (multiprojectiveProjection K m i)).obj
      (projectiveTwist K (m i) (a i))).foldr InvertibleSheaf.tensorProduct
        (InvertibleSheaf.trivial (multiprojectiveSpace K m))

/-- A smooth hypersurface of a prescribed multidegree, described by an
actual closed immersion and its invertible ideal sheaf O(-D). -/
structure MultiprojectiveHypersurface {r : ℕ} (m d : Fin r → ℕ) where
  ideal : (multiprojectiveSpace K m).IdealSheafData
  cartier : ideal.IsEffectiveCartier
  multidegree : Nonempty (cartier.toInvertibleSheaf ≅ multiTwist K m (fun i => -(d i : ℤ)))
  smooth : Smooth (ideal.subschemeι ≫ (multiprojectiveOver K m).hom)

abbrev MultiprojectiveHypersurface.scheme {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : Scheme.{u} := H.ideal.subscheme

abbrev MultiprojectiveHypersurface.inclusion {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : H.scheme ⟶ multiprojectiveSpace K m :=
  H.ideal.subschemeι

def MultiprojectiveHypersurface.structureMap {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : H.scheme ⟶ fieldBase K :=
  H.inclusion ≫ (multiprojectiveOver K m).hom

instance MultiprojectiveHypersurface.isProper {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : IsProper H.structureMap := by
  unfold MultiprojectiveHypersurface.structureMap
  infer_instance

instance MultiprojectiveHypersurface.isSmooth {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : Smooth H.structureMap := H.smooth

instance multiprojective_over_field {r : ℕ} (m : Fin r → ℕ) :
    (multiprojectiveSpace K m).Over (fieldBase K) := ⟨(multiprojectiveOver K m).hom⟩

def MultiprojectiveHypersurface.conormalSequence {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) : ShortComplex H.scheme.Modules :=
  H.ideal.conormalSequence K

/-- The actual conormal sequence of the hypersurface is short exact. -/
theorem MultiprojectiveHypersurface.conormalSequence_shortExact {r : ℕ}
    {m d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d) :
    H.conormalSequence.ShortExact := by
  have : Smooth (H.ideal.subscheme ↘ fieldBase K) := H.smooth
  exact H.ideal.shortExact_conormalSequence K

end AWZ.Geometry

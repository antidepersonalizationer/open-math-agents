module

public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Hyperplane
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-! Conditional versions of Main Theorems A/B of Hexagon 2612.01278v1.
The 54 fields of LiteratureHypotheses are explicit unproved inputs, not axioms.
Their sources and limitations are recorded in external-references.json and README.md. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
noncomputable section
namespace AWZ
namespace WittBase
variable {p : ℕ} [Fact p.Prime]
abbrev W2 (p : ℕ) (R : Type*) := TruncatedWittVector p 2 R
noncomputable def reduction {R : Type*} [CommRing R] : W2 p R →+* R :=
  RingHom.liftOfRightInverse (WittVector.truncate 2)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    ⟨WittVector.constantCoeff, by
      intro x hx
      change x.coeff 0 = 0
      rw [WittVector.mem_ker_truncate] at hx
      exact hx 0 (by decide)⟩
noncomputable def map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : W2 p R →+* W2 p S :=
  RingHom.liftOfRightInverse (WittVector.truncate 2)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate 2).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      change WittVector.truncate 2 (WittVector.map f x) = 0
      ext i
      simp only [WittVector.coeff_truncate, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero, hx i i.isLt, map_zero]⟩
noncomputable def frobenius {K : Type*} [CommRing K] [CharP K p] : W2 p K →+* W2 p K :=
  map (_root_.frobenius K p)
end WittBase
end AWZ
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
structure IsAbsoluteFrobenius (p : ℕ) {X : Scheme.{u}} (f : X ⟶ X) : Prop where
  onPoints : ∀ x : X, f x = x
  onSections : ∀ (U : X.Opens) (s : Γ(X, U)),
    f.appLE U U (fun x hx => by
      change f x ∈ U
      rw [onPoints x]
      exact hx) s = s ^ p
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p]
abbrev fieldBase : Scheme.{u} := Spec (CommRingCat.of K)
abbrev wittBase : Scheme.{u} := Spec (CommRingCat.of (WittBase.W2 p K))
def baseReduction : fieldBase K ⟶ wittBase p K :=
  Spec.map (CommRingCat.ofHom (WittBase.reduction (p := p) (R := K)))
def baseFrobenius : wittBase p K ⟶ wittBase p K :=
  Spec.map (CommRingCat.ofHom (WittBase.frobenius (p := p) (K := K)))
structure FlatWittLift (X : Scheme.{u}) (s : X ⟶ fieldBase K) where
  model : Scheme.{u}
  structureMap : model ⟶ wittBase p K
  flat : AlgebraicGeometry.Flat structureMap
  specialFiber : X ⟶ model
  fiberSquare : IsPullback specialFiber s structureMap (baseReduction p K)
structure GlobalFrobeniusLift (X : Scheme.{u}) (s : X ⟶ fieldBase K)
    extends FlatWittLift p K X s where
  frobeniusLift : model ⟶ model
  overWittFrobenius : frobeniusLift ≫ structureMap = structureMap ≫ baseFrobenius p K
  specialFrobenius : X ⟶ X
  absoluteFrobenius : IsAbsoluteFrobenius p specialFrobenius
  reductionCommutes : specialFiber ≫ frobeniusLift = specialFrobenius ≫ specialFiber
def GloballyFLiftable (X : Scheme.{u}) (s : X ⟶ fieldBase K) : Prop :=
  Nonempty (GlobalFrobeniusLift p K X s)
variable {p K}
structure FlatWittLift.Hom {X Y : Scheme.{u}}
    {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K} (f : X ⟶ Y)
    (A : FlatWittLift p K X sX) (B : FlatWittLift p K Y sY) where
  toHom : A.model ⟶ B.model
  overBase : toHom ≫ B.structureMap = A.structureMap
  overSpecialFiber : A.specialFiber ≫ toHom = f ≫ B.specialFiber
structure FlatWittLift.Isom {X : Scheme.{u}} {s : X ⟶ fieldBase K}
    (A B : FlatWittLift p K X s) where
  iso : A.model ≅ B.model
  overBase : iso.hom ≫ B.structureMap = A.structureMap
  overSpecialFiber : A.specialFiber ≫ iso.hom = B.specialFiber
structure FrobeniusSplitting (p : ℕ) (X : Scheme.{u}) where
  sections : ∀ U : X.Opens, Γ(X, U) →+ Γ(X, U)
  retract : ∀ (U : X.Opens) (r : Γ(X, U)), sections U (r ^ p) = r
  semilinear : ∀ (U : X.Opens) (r t : Γ(X, U)),
    sections U (r ^ p * t) = r * sections U t
  naturality : ∀ (U V : X.Opens) (h : V ≤ U) (r : Γ(X, U)),
    sections V (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE h).op (sections U r)
def SplittingCompatible {X Y : Scheme.{u}} (f : X ⟶ Y)
    (σX : FrobeniusSplitting p X) (σY : FrobeniusSplitting p Y) : Prop :=
  ∀ (U : Y.Opens) (r : Γ(Y, U)),
    f.app U (σY.sections U r) = σX.sections (f ⁻¹ᵁ U) (f.app U r)
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory
variable {K : Type u} [Field K] {X : Scheme.{u}}
def bottSheaf (s : X ⟶ fieldBase K) (j : ℕ) (L : InvertibleSheaf X) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf (differentialForms K s j) L.obj
def BottVanishing (s : X ⟶ fieldBase K) : Prop :=
  ∀ (L : InvertibleSheaf X), (LineBundleClass.mk L).IsAmple →
    ∀ (i j : ℕ), 0 < i →
      Subsingleton (Scheme.Modules.Cohomology (bottSheaf s j L) i)
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
def projectiveSpaceOver (n : ℕ) : Over (fieldBase K) :=
  Over.mk (TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K))
abbrev projectiveSpace (n : ℕ) : Scheme.{u} := (projectiveSpaceOver K n).left
def projectiveTwist (n : ℕ) (a : ℤ) : InvertibleSheaf (projectiveSpace K n) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) a,
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf K (Fin (n + 1) → K) a⟩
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
    Smooth (multiprojectiveOver K m).hom := by sorry
def multiTwist {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    InvertibleSheaf (multiprojectiveSpace K m) :=
  (List.ofFn fun i : Fin r =>
    (InvertibleSheaf.pullback (multiprojectiveProjection K m i)).obj
      (projectiveTwist K (m i) (a i))).foldr InvertibleSheaf.tensorProduct
        (InvertibleSheaf.trivial (multiprojectiveSpace K m))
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
instance multiprojective_over_field {r : ℕ} (m : Fin r → ℕ) :
    (multiprojectiveSpace K m).Over (fieldBase K) := ⟨(multiprojectiveOver K m).hom⟩
end AWZ.Geometry
namespace AWZ.Geometry.MultiprojectiveHypersurface
open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}
variable (H : MultiprojectiveHypersurface K m d)
def cotangentBundle : FiniteLocallyFreeSheaf H.scheme := by
  have : Smooth (H.scheme ↘ fieldBase K) := H.smooth
  exact FiniteLocallyFreeSheaf.relativeDifferentials K H.scheme
end AWZ.Geometry.MultiprojectiveHypersurface
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Scheme.Modules
variable (K : Type u) [Field K]
def hodgeNumber (A : Over (fieldBase K)) (L : InvertibleSheaf A.left) (p q : ℕ) : ℕ :=
  letI : A.left.Over (fieldBase K) := ⟨A.hom⟩
  Module.finrank K (Cohomology (bottSheaf A.hom p L) q)
abbrev DegreeAllocation (r d : ℕ) :=
  {e : Fin r → Fin (d + 1) // ∑ i, (e i : ℕ) = d}
noncomputable instance degreeAllocation_fintype (r d : ℕ) : Fintype (DegreeAllocation r d) :=
  Fintype.ofFinite _
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
structure ProjectiveEulerData (n : ℕ) (a : ℤ) where
  f : bottSheaf (projectiveSpaceOver K n).hom 1 (projectiveTwist K n a) ⟶
    ⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a - 1)).obj)
  g : (⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a - 1)).obj)) ⟶
    (projectiveTwist K n a).obj
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact
namespace External
end External
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Scheme.Modules
variable (K : Type u) [Field K]
instance projective_over_field (n : ℕ) : (projectiveSpace K n).Over (fieldBase K) :=
  ⟨(projectiveSpaceOver K n).hom⟩
instance projective_smooth (n : ℕ) : Smooth (projectiveSpaceOver K n).hom := by sorry
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Scheme.Modules
variable (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ)
def ambientCotangentBundle : FiniteLocallyFreeSheaf (multiprojectiveSpace K m) := by
  have : Smooth (multiprojectiveSpace K m ↘ fieldBase K) := multiprojective_smooth K m
  exact FiniteLocallyFreeSheaf.relativeDifferentials K (multiprojectiveSpace K m)
namespace MultiprojectiveHypersurface
variable {K m} {d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)
end MultiprojectiveHypersurface
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Scheme.Modules
variable {K : Type u} [Field K] {r : ℕ} {m d : Fin r → ℕ}
namespace MultiprojectiveHypersurface
variable (H : MultiprojectiveHypersurface K m d)
def twist (a : Fin r → ℤ) : InvertibleSheaf H.scheme :=
  (InvertibleSheaf.pullback H.inclusion).obj (multiTwist K m a)
end MultiprojectiveHypersurface
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Scheme.Modules
variable (K : Type u) [Field K]
def projectiveTangentBundle (n : ℕ) : FiniteLocallyFreeSheaf (projectiveSpace K n) := by
  letI : (projectiveSpace K n).Over (fieldBase K) := ⟨(projectiveSpaceOver K n).hom⟩
  have : Smooth (projectiveSpace K n ↘ fieldBase K) := projective_smooth K n
  exact (FiniteLocallyFreeSheaf.relativeDifferentials K (projectiveSpace K n)).dual
def projectiveTangentTwistBundle (n : ℕ) (a : ℤ) :
    FiniteLocallyFreeSheaf (projectiveSpace K n) :=
  projectiveTangentBundle K n ⊗
    (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveTwist K n a)
def ambientTangentTwistBundle {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) :
    FiniteLocallyFreeSheaf (multiprojectiveSpace K m) :=
  (ambientCotangentBundle K m).dual ⊗
    (InvertibleSheaf.toFiniteLocallyFree _).obj (multiTwist K m a)
namespace MultiprojectiveHypersurface
variable {K} {r : ℕ} {m d : Fin r → ℕ} (H : MultiprojectiveHypersurface K m d)
def tangentTwistBundle (a : Fin r → ℤ) : FiniteLocallyFreeSheaf H.scheme :=
  H.cotangentBundle.dual ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj (H.twist a)
structure TangentNormalData (a : Fin r → ℤ) where
  f : (H.tangentTwistBundle a).obj ⟶
    ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientTangentTwistBundle K m a)).obj
  g : ((FiniteLocallyFreeSheaf.pullback H.inclusion).obj (ambientTangentTwistBundle K m a)).obj ⟶
    (H.twist ((fun i => (d i : ℤ)) + a)).obj
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact
end MultiprojectiveHypersurface
structure ProjectiveTangentEulerData (n : ℕ) (a : ℤ) where
  f : (projectiveTwist K n a).obj ⟶ ⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a + 1)).obj)
  g : (⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a + 1)).obj)) ⟶
    (projectiveTangentTwistBundle K n a).obj
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact
namespace External
end External
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] {X : Scheme.{u}}
structure ToricStructure (s : X ⟶ fieldBase K) where
  normal : IsNormalScheme X
  integral : IsIntegral X
  separated : IsSeparated s
  locallyFiniteType : LocallyOfFiniteType s
  compact : CompactSpace X
  torus : Grp (Over (fieldBase K))
  split : TauCeti.GroupScheme.IsSplitTorus torus
  action : ModObj torus.X (Over.mk s)
  embedding : torus.X ⟶ Over.mk s
  openImmersion : IsOpenImmersion embedding.left
  dense : DenseRange embedding.left
  equivariant : letI := action
    letI : ModObj torus.X torus.X := ModObj.regular torus.X
    IsModHom torus.X embedding
def IsToric (s : X ⟶ fieldBase K) : Prop := Nonempty (ToricStructure s)
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [IsAlgClosed K]
def ToricMultidegree {r : ℕ} (m d : Fin r → ℕ) : Prop :=
  (r = 1 ∧ ∀ i, d i = 1) ∨
    (r = 2 ∧ ∃ i j, i ≠ j ∧ m i = 1 ∧ d j = 1)
namespace MultiprojectiveHypersurface
end MultiprojectiveHypersurface
end AWZ.Geometry
namespace AlgebraicGeometry
open CategoryTheory Limits Opposite
namespace Scheme
section ProjectiveBundle
section FixedModule
variable (S : Scheme.{u}) (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)
@[expose]
noncomputable def projectiveBundle : Scheme.{u} :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProj
@[expose]
noncomputable def projectiveBundleToBase : S.projectiveBundle E ⟶ S :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProjToBase
end FixedModule
section Functoriality
variable {S : Scheme.{u}} {E' E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S}
end Functoriality
section AffineBase
section CommRingCatTilde
variable (R₀ : CommRingCat.{u}) (M₀ : ModuleCat.{u} R₀)
end CommRingCatTilde
variable (R : Type u) [CommRing R]
end AffineBase
end ProjectiveBundle
end Scheme
namespace Scheme
end Scheme
end AlgebraicGeometry
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
def p1FreeBundle (n : ℕ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  ⨁ (fun _ : Fin (n + 1) => (InvertibleSheaf.toFiniteLocallyFree _).obj
    (InvertibleSheaf.trivial (projectiveSpace K 1)))
def p1LineBundle (a : ℤ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveTwist K 1 a)
abbrev P1LinearMap (n : ℕ) (a : ℤ) := p1FreeBundle K n ⟶ p1LineBundle K a
def coefficientDualMap {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :=
  FiniteLocallyFreeSheaf.dualFunctor.map φ.op
def linearFamilyQuotient {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :
    QuasicoherentSheaf (projectiveSpace K 1) :=
  cokernel ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace K 1)).map
    (coefficientDualMap K φ))
def linearFamilyScheme {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) : Scheme.{u} :=
  (projectiveSpace K 1).projectiveBundle (linearFamilyQuotient K φ)
def linearFamilyStructureMap {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) :
    linearFamilyScheme K φ ⟶ fieldBase K :=
  (projectiveSpace K 1).projectiveBundleToBase (linearFamilyQuotient K φ) ≫
    (projectiveSpaceOver K 1).hom
structure P1LineChart (a : ℤ) where
  openSet : (projectiveSpace K 1).Opens
  affine : IsAffineOpen openSet
  coordinate : Γ(projectiveSpace K 1, openSet) ≃+* Polynomial K
  overBase : ∀ c : K, coordinate
    (((projectiveSpace K 1).baseRingToStructurePresheaf K).app (Opposite.op openSet) c) = Polynomial.C c
  frame : Module.Basis (Fin 1) Γ(projectiveSpace K 1, openSet)
    Γ((projectiveTwist K 1 a).obj, openSet)
structure P1LineAtlas (a : ℤ) where
  first : P1LineChart K a
  second : P1LineChart K a
  cover : first.openSet ⊔ second.openSet = ⊤
def coefficientSection {n : ℕ} {a : ℤ} (φ : P1LinearMap K n a) (i : Fin (n + 1)) :
    _root_.SheafOfModules.unit (projectiveSpace K 1).ringCatSheaf ⟶ (projectiveTwist K 1 a).obj :=
  (InvertibleSheaf.trivialObjIsoUnit (projectiveSpace K 1)).inv ≫
    (biproduct.ι (fun _ : Fin (n + 1) => (InvertibleSheaf.toFiniteLocallyFree _).obj
      (InvertibleSheaf.trivial (projectiveSpace K 1))) i).hom ≫ φ.hom
def coefficientOnChart {n : ℕ} {a : ℤ} (C : P1LineChart K a)
    (φ : P1LinearMap K n a) (i : Fin (n + 1)) : Polynomial K :=
  C.coordinate (C.frame.repr (((Scheme.Modules.sectionsFunctor C.openSet).map
    (coefficientSection K φ i)) (1 : Γ(projectiveSpace K 1, C.openSet))) 0)
end AWZ.Geometry
namespace AWZ
open scoped BigOperators
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
def linearFamilyEquation (f : ι → Polynomial K) : MvPolynomial (Option ι) K :=
  ∑ i, (f i).toMvPolynomial none * MvPolynomial.X (some i)
end AWZ
namespace AWZ.Geometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
def p1SplitBundle (n : ℕ) (a : Fin n → ℤ) : FiniteLocallyFreeSheaf (projectiveSpace K 1) :=
  ⨁ fun i : Fin n => p1LineBundle K (a i)
namespace External
end External
end AWZ.Geometry
namespace AWZ.Geometry
open scoped DirectSum
open MvPolynomial AlgebraicGeometry CategoryTheory
variable (R : Type u) [CommRing R] {n : ℕ}
abbrev ConfigurationPolynomial (n : ℕ) := MvPolynomial (Fin n × Fin 2) R
def configurationEval {S : Type u} [CommRing S] [Algebra R S]
    (x y : Fin n → S) : ConfigurationPolynomial R n →ₐ[R] S :=
  MvPolynomial.aeval (fun ij => if ij.2 = 0 then x ij.1 else y ij.1)
def IsConfigurationInvariant (f : ConfigurationPolynomial R n) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (a b c d : S),
    a * d - b * c = 1 → ∀ x y : Fin n → S,
    configurationEval R (fun i => a * x i + b * y i) (fun i => c * x i + d * y i) f =
      configurationEval R x y f
def configurationInvariants (n : ℕ) : Subalgebra R (ConfigurationPolynomial R n) where
  carrier := {f | IsConfigurationInvariant R f}
  zero_mem' := by intro S _ _ a b c d h x y; simp only [map_zero]
  one_mem' := by intro S _ _ a b c d h x y; simp only [map_one]
  add_mem' := by
    intro f g hf hg S _ _ a b c d h x y
    simp only [map_add, hf S a b c d h x y, hg S a b c d h x y]
  mul_mem' := by
    intro f g hf hg S _ _ a b c d h x y
    simp only [map_mul, hf S a b c d h x y, hg S a b c d h x y]
  algebraMap_mem' := by
    intro r S _ _ a b c d h x y
    simp only [AlgHom.commutes]
def configurationVariableDegree (ij : Fin n × Fin 2) : Fin n → ℕ :=
  Pi.single ij.1 1
def configurationSection (w : Fin n → ℕ) (k : ℕ) :
    Submodule R (ConfigurationPolynomial R n) :=
  MvPolynomial.weightedHomogeneousSubmodule R configurationVariableDegree (fun i => k * w i) ⊓
    (configurationInvariants R n).toSubmodule
instance configurationSectionGraded (w : Fin n → ℕ) :
    SetLike.GradedMonoid (configurationSection R w) := by sorry
abbrev ConfigurationSectionRing (w : Fin n → ℕ) :=
  ⨁ k : ℕ, configurationSection R w k
def configurationSectionGrading (w : Fin n → ℕ) :=
  DirectSum.summand R (fun k : ℕ => ↥(configurationSection R w k))
instance configurationSubmoduleAddSubgroup (w : Fin n → ℕ) :
    AddSubgroupClass (Submodule R (ConfigurationSectionRing R w)) (ConfigurationSectionRing R w) := by sorry
instance configurationSectionGradedAlgebra (w : Fin n → ℕ) :
    GradedAlgebra (configurationSectionGrading R w) := by
  unfold configurationSectionGrading
  exact DirectSum.instGradedAlgebraSummand
def configurationQuotient (w : Fin n → ℕ) : Scheme.{u} :=
  Proj (configurationSectionGrading R w)
def configurationCoefficientHom (w : Fin n → ℕ) :
    R →+* ↥(configurationSectionGrading R w 0) where
  toFun r := ⟨algebraMap R (ConfigurationSectionRing R w) r, by
    rw [DirectSum.algebraMap_apply]
    exact DirectSum.of_mem_summand 0 _⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_one' := by apply Subtype.ext; exact map_one _
  map_add' a b := by apply Subtype.ext; exact map_add _ a b
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a b
def configurationQuotientStructureMap (w : Fin n → ℕ) :
    configurationQuotient R w ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (configurationSectionGrading R w) ≫
    Spec.map (CommRingCat.ofHom (configurationCoefficientHom R w))
end AWZ.Geometry
namespace AWZ.Geometry
open scoped BigOperators
structure ConfigurationPolarization (m : ℕ) where
  weight : Fin (m + 4) → ℕ
  positive : ∀ i, 0 < weight i
  ordered : Antitone weight
  even : Even (∑ i, weight i)
  firstSmall : 2 * weight 0 < ∑ i, weight i
  noWall : ∀ I : Finset (Fin (m + 4)), 2 * ∑ i ∈ I, weight i ≠ ∑ i, weight i
namespace ConfigurationPolarization
variable {m : ℕ} (W : ConfigurationPolarization m)
def total : ℕ := ∑ i, W.weight i
def HeavyPair : Prop := W.total < 2 * (W.weight 0 + W.weight 1)
end ConfigurationPolarization
end AWZ.Geometry
namespace AWZ.Geometry
open scoped BigOperators DirectSum
open MvPolynomial
variable (R : Type u) [CommRing R] {m : ℕ}
abbrev SlicePolynomial (m : ℕ) := ConfigurationPolynomial R (m + 2)
def sliceVariableDegree (ij : Fin (m + 2) × Fin 2) : Fin (m + 4) → ℕ :=
  (if ij.2 = 0 then Pi.single 0 1 else Pi.single 1 1) + Pi.single ij.1.succ.succ 1
def sliceDegree (W : ConfigurationPolarization m) : Fin (m + 4) → ℕ :=
  Fin.cases (W.total / 2 - W.weight 1)
    (fun j => Fin.cases (W.total / 2 - W.weight 0) (fun i => W.weight i.succ.succ) j)
def sliceSection (W : ConfigurationPolarization m) (k : ℕ) : Submodule R (SlicePolynomial R m) :=
  weightedHomogeneousSubmodule R sliceVariableDegree (fun i => k * sliceDegree W i)
end AWZ.Geometry
namespace AWZ.Geometry
open scoped DirectSum
open MvPolynomial CategoryTheory AlgebraicGeometry
variable (R : Type u) [CommRing R] {m : ℕ}
instance sliceSectionGraded (W : ConfigurationPolarization m) :
    SetLike.GradedMonoid (sliceSection R W) := by sorry
abbrev SliceSectionRing (W : ConfigurationPolarization m) := ⨁ k : ℕ, sliceSection R W k
def sliceSectionGrading (W : ConfigurationPolarization m) :=
  DirectSum.summand R (fun k : ℕ => ↥(sliceSection R W k))
instance sliceSubmoduleAddSubgroup (W : ConfigurationPolarization m) :
    AddSubgroupClass (Submodule R (SliceSectionRing R W)) (SliceSectionRing R W) := by sorry
instance sliceSectionGradedAlgebra (W : ConfigurationPolarization m) :
    GradedAlgebra (sliceSectionGrading R W) := by
  unfold sliceSectionGrading
  exact DirectSum.instGradedAlgebraSummand
def sliceQuotient (W : ConfigurationPolarization m) : Scheme.{u} := Proj (sliceSectionGrading R W)
def sliceCoefficientHom (W : ConfigurationPolarization m) :
    R →+* ↥(sliceSectionGrading R W 0) where
  toFun r := ⟨algebraMap R (SliceSectionRing R W) r, by
    rw [DirectSum.algebraMap_apply]
    exact DirectSum.of_mem_summand 0 _⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_one' := by apply Subtype.ext; exact map_one _
  map_add' a b := by apply Subtype.ext; exact map_add _ a b
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a b
def sliceQuotientStructureMap (W : ConfigurationPolarization m) :
    sliceQuotient R W ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (sliceSectionGrading R W) ≫ Spec.map (CommRingCat.ofHom (sliceCoefficientHom R W))
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p]
  [hPerfect : PerfectRing K p]
def ComplementCodimensionAtLeastTwo {U Y : Scheme.{u}} (j : U ⟶ Y) : Prop :=
  ∀ y : Y, y ∉ Set.range j → (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)
structure CanonicalLiftingData where
  lift : ∀ (X : Scheme.{u}) (s : X ⟶ fieldBase K), FrobeniusSplitting p X →
    FlatWittLift p K X s
  map : ∀ {X Y : Scheme.{u}} {sX : X ⟶ fieldBase K} {sY : Y ⟶ fieldBase K}
    (f : X ⟶ Y), f ≫ sY = sX → ∀ (σX : FrobeniusSplitting p X)
    (σY : FrobeniusSplitting p Y), SplittingCompatible f σX σY →
    FlatWittLift.Hom f (lift X sX σX) (lift Y sY σY)
  comparison : ∀ {X : Scheme.{u}} {s : X ⟶ fieldBase K}
    (σ : FrobeniusSplitting p X) (A : GlobalFrobeniusLift p K X s),
    FlatWittLift.Isom (lift X s σ) A.toFlatWittLift
namespace External
end External
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
structure CommonOpenComparison (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K) where
  common : Scheme.{u}
  left : common ⟶ X
  right : common ⟶ Y
  left_open : IsOpenImmersion left
  right_open : IsOpenImmersion right
  overBase : left ≫ sX = right ≫ sY
  left_codim : ComplementCodimensionAtLeastTwo left
  right_codim : ComplementCodimensionAtLeastTwo right
attribute [instance] CommonOpenComparison.left_open CommonOpenComparison.right_open
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
def projectivePointIdeal (d : ℕ) (v : Fin (d + 1) → K) :
    (projectiveSpace K d).IdealSheafData :=
  ⨆ ℓ : Fin (d + 1) → K, ⨆ (_ : ∑ i, ℓ i * v i = 0),
    TauCeti.SymmetricAlgebra.hyperplaneIdeal K ℓ
def pointUnionIdeal {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) :
    (projectiveSpace K d).IdealSheafData :=
  ⨅ i, projectivePointIdeal K d (Q i)
def pointBlowup {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) : Scheme.{u} :=
  (pointUnionIdeal K d Q).blowup
def pointBlowupStructureMap {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) :
    pointBlowup K d Q ⟶ fieldBase K :=
  (pointUnionIdeal K d Q).blowupToBase ≫ (projectiveSpaceOver K d).hom
def standardProjectiveFrame (d : ℕ) : Option (Fin (d + 1)) → Fin (d + 1) → K
  | none => fun _ => 1
  | some i => Pi.single i 1
def standardPointBlowup (d : ℕ) : Scheme.{u} := pointBlowup K d (standardProjectiveFrame K d)
def standardPointBlowupStructureMap (d : ℕ) : standardPointBlowup K d ⟶ fieldBase K :=
  pointBlowupStructureMap K d (standardProjectiveFrame K d)
def InGeneralLinearPosition (d : ℕ) (Q : Fin (d + 2) → Fin (d + 1) → K) : Prop :=
  (∀ i, Q i ≠ 0) ∧ ∀ I : Finset (Fin (d + 2)), I.card = d + 1 →
    LinearIndependent K (fun i : I => Q i.val)
end AWZ.Geometry
namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable (K : Type u) [Field K]
def HasNonzeroSectionClass {X : Scheme.{u}} (c : LineBundleClass X) : Prop :=
  ∃ L : InvertibleSheaf X, LineBundleClass.mk L = c ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0
def divisorNormalClass {X : Scheme.{u}} (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier) :
    LineBundleClass J.subscheme :=
  LineBundleClass.mk ((InvertibleSheaf.pullback J.subschemeι).obj hJ.toInvertibleSheaf.dual)
def standardBlowupHyperplaneClass (d : ℕ) : LineBundleClass (standardPointBlowup K d) :=
  LineBundleClass.mk ((InvertibleSheaf.pullback
    (pointUnionIdeal K d (standardProjectiveFrame K d)).blowupToBase).obj (projectiveTwist K d 1))
def standardExceptionalIdeal (d : ℕ) (i : Option (Fin (d + 1))) :
    (standardPointBlowup K d).IdealSheafData :=
  (projectivePointIdeal K d (standardProjectiveFrame K d i)).comap
    (pointUnionIdeal K d (standardProjectiveFrame K d)).blowupToBase
def standardExceptionalClass (d : ℕ) (i : Option (Fin (d + 1)))
    (h : (standardExceptionalIdeal K d i).IsEffectiveCartier) :
    LineBundleClass (standardPointBlowup K d) := LineBundleClass.mk h.toInvertibleSheaf
def standardBlowupPolynomialClass (d D : ℕ)
    (h : ∀ i, (standardExceptionalIdeal K d i).IsEffectiveCartier)
    (m : Option (Fin (d + 1)) → ℕ) : LineBundleClass (standardPointBlowup K d) :=
  standardBlowupHyperplaneClass K d ^ (D : ℤ) *
    ∏ i, standardExceptionalClass K d i (h i) ^ (m i : ℤ)
def standardBlowupCanonicalBundle (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d (standardPointBlowupStructureMap K d)] :
    InvertibleSheaf (standardPointBlowup K d) := by
  letI : (standardPointBlowup K d).Over (fieldBase K) := ⟨standardPointBlowupStructureMap K d⟩
  have : SmoothOfRelativeDimension d (standardPointBlowup K d ↘ fieldBase K) := hSmooth
  exact (standardPointBlowup K d).canonicalBundle K d
end AWZ.Geometry
namespace AWZ
open scoped BigOperators
noncomputable def coordinatePointIdeal {K ι : Type*} [Field K] (i : ι) : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ j, j ≠ i ∧ f = MvPolynomial.X j}
noncomputable def diagonalPointIdeal {K ι : Type*} [Field K] : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ i j, f = MvPolynomial.X i - MvPolynomial.X j}
section FiniteCurves
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
end FiniteCurves
end AWZ
namespace AWZ
open scoped BigOperators
open MvPolynomial
variable {K : Type*} [Field K]
def equalExponent (n k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => k)
end AWZ
namespace AWZ.Geometry
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
variable (R : Type u) [CommRing R]
def configurationLineOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))
abbrev configurationLine := (configurationLineOver R).left
def configurationAmbientOver (n : ℕ) : Over (Spec (CommRingCat.of R)) :=
  ∏ᶜ (fun _ : Fin n => configurationLineOver R)
abbrev configurationAmbient (n : ℕ) := (configurationAmbientOver R n).left
def configurationProjection {n : ℕ} (i : Fin n) :
    configurationAmbient R n ⟶ configurationLine R :=
  (Limits.Pi.π (fun _ : Fin n => configurationLineOver R) i).left
theorem configurationProjection_over {n : ℕ} (i : Fin n) :
    configurationProjection R i ≫ (configurationLineOver R).hom =
      (configurationAmbientOver R n).hom := by sorry
def configurationPair {n : ℕ} (i j : Fin n) : configurationAmbient R n ⟶
    pullback (configurationLineOver R).hom (configurationLineOver R).hom :=
  pullback.lift (configurationProjection R i) (configurationProjection R j)
    ((configurationProjection_over R i).trans (configurationProjection_over R j).symm)
def configurationCollisionMap {n : ℕ} (i j : Fin n) :=
  pullback.fst (configurationPair R i j) (pullback.diagonal (configurationLineOver R).hom)
instance configurationCollisionMap_closed {n : ℕ} (i j : Fin n) :
    IsClosedImmersion (configurationCollisionMap R i j) := by sorry
def configurationCollision {n : ℕ} (i j : Fin n) : Closeds (configurationAmbient R n) :=
  ⟨Set.range (configurationCollisionMap R i j),
    (configurationCollisionMap R i j).isClosedEmbedding.isClosed_range⟩
def configurationStratum {n : ℕ} (I : Finset (Fin n)) : Closeds (configurationAmbient R n) :=
  ⨅ i : I, ⨅ j : I, configurationCollision R i j
def configurationUnstable {n : ℕ} (w : Fin n → ℕ) : Closeds (configurationAmbient R n) :=
  (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i, w i) < 2 * ∑ i ∈ I, w i)).sup
    (configurationStratum R)
def configurationStableOpen {n : ℕ} (w : Fin n → ℕ) : (configurationAmbient R n).Opens :=
  (configurationUnstable R w).compl
end AWZ.Geometry
namespace AWZ.Geometry
open scoped BigOperators
open CategoryTheory AlgebraicGeometry
variable (K : Type u) [Field K] {m : ℕ}
def ComplementHasCodimensionOne {U X : Scheme.{u}} (j : U ⟶ X) : Prop :=
  (∀ x : X, x ∉ Set.range j → (1 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x)) ∧
    ∃ x : X, x ∉ Set.range j ∧ ringKrullDim (X.presheaf.stalk x) = 1
end AWZ.Geometry

namespace AWZ.Geometry
/-- The 54 cited literature statements used in Main Theorems A/B.
No field states either classification theorem. This structure supplies
hypotheses; this project does not prove that it is inhabited. -/
class LiteratureHypotheses : Prop where
  canonicalLiftingData_exists : ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p], Nonempty (AWZ.Geometry.CanonicalLiftingData p K)
  splitting_of_frobenius_lift : ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} {s : X ⟶ AWZ.Geometry.fieldBase K} [AlgebraicGeometry.Smooth s]
      (A : AWZ.Geometry.GlobalFrobeniusLift p K X s), Nonempty (AWZ.Geometry.FrobeniusSplitting p X)
  hartogs_sections : ∀ (K : Type u) [inst : Field K] {U Y : AlgebraicGeometry.Scheme} (sY : Y ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth sY] [CompactSpace ↥Y] (j : U ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j],
      AWZ.Geometry.ComplementCodimensionAtLeastTwo j → ∀ (V : Y.Opens), CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.app j V)
  frobenius_extension_given_target : ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {U Y : AlgebraicGeometry.Scheme} (sY : Y ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth sY]
      [CompactSpace ↥Y] (j : U ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j],
      AWZ.Geometry.ComplementCodimensionAtLeastTwo j →
        ∀ (A : AWZ.Geometry.GlobalFrobeniusLift p K U (CategoryTheory.CategoryStruct.comp j sY)) (B : AWZ.Geometry.FlatWittLift p K Y sY) (f : AWZ.Geometry.FlatWittLift.Hom j A.toFlatWittLift B),
          Nonempty (AWZ.Geometry.GlobalFrobeniusLift p K Y sY)
  projective_euler_exists : ∀ (K : Type u) [inst : Field K] (n : ℕ) (a : ℤ), Nonempty (AWZ.Geometry.ProjectiveEulerData K n a)
  projective_hodge : ∀ (K : Type u) [inst : Field K] (n : ℕ),
      1 ≤ n →
        ∀ (p q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (AWZ.Geometry.projectiveSpaceOver K n).left) p q = if p = q ∧ p ≤ n then 1 else 0
  projective_positive_twist : ∀ (K : Type u) [inst : Field K] (n : ℕ), 1 ≤ n → ∀ (a : ℤ), 0 < a → ∀ (p q : ℕ), 0 < q → AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n a) p q = 0
  hodge_kunneth_multi : ∀ (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) (p q : ℕ),
        AWZ.Geometry.hodgeNumber K (AWZ.Geometry.multiprojectiveOver K m) (AWZ.Geometry.multiTwist K m a) p q =
          ∑ e : AWZ.Geometry.DegreeAllocation r p, ∑ t : AWZ.Geometry.DegreeAllocation r q,
            ∏ i, AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m i))
              (AWZ.Geometry.projectiveTwist K (m i) (a i)) (e.val i) (t.val i)
  multiTwist_ample : ∀ (K : Type u) [inst : Field K] {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ), (∀ (i : Fin r), 0 < a i) → (TauCeti.AlgebraicGeometry.LineBundleClass.mk (AWZ.Geometry.multiTwist K m a)).IsAmple
  projective_line_nonnegative : ∀ (K : Type u) [inst : Field K] (n : ℕ), 1 ≤ n → ∀ (a q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n (↑a : ℤ)) 0 q = if q = 0 then (n + a).choose n else 0
  projective_line_negative : ∀ (K : Type u) [inst : Field K] (n : ℕ),
      1 ≤ n → ∀ a < 0, ∀ (q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n a) 0 q = if q = n then (-a - 1).toNat.choose n else 0
  hodge_kunneth_binary : ∀ (K : Type u) [inst : Field K] (m : Fin 2 → ℕ) (a : Fin 2 → ℤ) (p q : ℕ),
      AWZ.Geometry.hodgeNumber K (AWZ.Geometry.multiprojectiveOver K m) (AWZ.Geometry.multiTwist K m a) p q =
        ∑ i ∈ Finset.range (p + 1),
          ∑ j ∈ Finset.range (q + 1),
            AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m 0)) (AWZ.Geometry.projectiveTwist K (m 0) (a 0)) i j *
              AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m 1)) (AWZ.Geometry.projectiveTwist K (m 1) (a 1)) (p - i) (q - j)
  projective_tangent_euler_exists : ∀ (K : Type u) [inst : Field K] (n : ℕ) (a : ℤ), Nonempty (AWZ.Geometry.ProjectiveTangentEulerData K n a)
  tangent_kunneth_binary : ∀ (K : Type u) [inst : Field K] (m : ℕ) (a b : ℤ) (q : ℕ),
      Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (AWZ.Geometry.ambientTangentTwistBundle K ![1, m] ![a, b]).obj q) =
        ∑ j ∈ Finset.range (q + 1),
          (AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K 1) (AWZ.Geometry.projectiveTwist K 1 (a + 2)) 0 j *
              AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K m) (AWZ.Geometry.projectiveTwist K m b) 0 (q - j) +
            AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K 1) (AWZ.Geometry.projectiveTwist K 1 a) 0 j *
              Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (AWZ.Geometry.projectiveTangentTwistBundle K m b).obj (q - j)))
  tangent_normal_exists : ∀ (K : Type u) [inst : Field K] {r : ℕ} {m d : Fin r → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d) (a : Fin r → ℤ), Nonempty (H.TangentNormalData a)
  adjunction_exterior_tangent : ∀ (K : Type u) [inst : Field K] {r : ℕ} {m d : Fin r → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
      2 ≤ ∑ i : Fin r, m i →
        ∀ (a : Fin r → ℤ),
          Nonempty (AWZ.Geometry.bottSheaf (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H) (∑ i : Fin r, m i - 2) (H.twist a) ≅ (H.tangentTwistBundle fun (i : Fin r) => a i + (↑(d i) : ℤ) - (↑(m i) : ℤ) - 1).obj)
  bott_vanishing_iso : ∀ (K : Type u) [inst : Field K] {X Y : AlgebraicGeometry.Scheme} (sX : X ⟶ AWZ.Geometry.fieldBase K) (sY : Y ⟶ AWZ.Geometry.fieldBase K) (e : X ≅ Y),
      CategoryTheory.CategoryStruct.comp e.hom sY = sX → (AWZ.Geometry.BottVanishing sX ↔ AWZ.Geometry.BottVanishing sY)
  binary_hypersurface_presentation : ∀ (K : Type u) [inst : Field K] {m d : Fin 2 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d) (i j : Fin 2),
      i ≠ j →
        m i = 1 →
          ∃ (H' : AWZ.Geometry.MultiprojectiveHypersurface K ![1, m j] ![d i, d j]) (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.MultiprojectiveHypersurface.scheme K H'),
            CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H') = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H
  ordinary_hypersurface_not_bott : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
      4 ≤ m 0 → 2 ≤ d 0 → ¬AWZ.Geometry.BottVanishing (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H)
  toric_bott : ∀ (K : Type u) [inst : Field K] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth s] [AlgebraicGeometry.IsProper s], AWZ.Geometry.IsToric s → AWZ.Geometry.BottVanishing s
  toric_frobenius_liftable : ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K),
      AWZ.Geometry.IsToric s → AWZ.Geometry.GloballyFLiftable p K X s
  frobenius_liftable_bott : ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth s]
      [AlgebraicGeometry.IsProper s], AWZ.Geometry.GloballyFLiftable p K X s → AWZ.Geometry.BottVanishing s
  p1_line_atlas : ∀ (K : Type u) [inst : Field K] (a : ℤ), Nonempty (AWZ.Geometry.P1LineAtlas K a)
  bidegree_one_linear_presentation : ∀ (K : Type u) [inst : Field K] {m d : Fin 2 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
      m 0 = 1 →
        d 1 = 1 →
          ∃ (φ : AWZ.Geometry.P1LinearMap K (m 1) (↑(d 0) : ℤ)),
            φ ≠ 0 ∧
              ∃ (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.linearFamilyScheme K φ),
                CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.linearFamilyStructureMap K φ) = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H
  bundle_row_epi_iff : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {n : ℕ} {a : ℤ} (A : AWZ.Geometry.P1LineAtlas K a) (φ : AWZ.Geometry.P1LinearMap K n a),
      CategoryTheory.Epi φ.hom ↔
        (∀ (t : K), ∃ (i : Fin (n + 1)), Polynomial.eval t (AWZ.Geometry.coefficientOnChart K A.first φ i) ≠ 0) ∧ ∀ (t : K), ∃ (i : Fin (n + 1)), Polynomial.eval t (AWZ.Geometry.coefficientOnChart K A.second φ i) ≠ 0
  smooth_linear_family_raw_jacobian : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a),
      φ ≠ 0 →
        ∀ (C : AWZ.Geometry.P1LineChart K a) [AlgebraicGeometry.Smooth (AWZ.Geometry.linearFamilyStructureMap K φ)] (t : K) (y : Fin (n + 1) → K),
          y ≠ 0 →
            (MvPolynomial.eval fun (z : Option (Fin (n + 1))) => z.elim t y : MvPolynomial (Option (Fin (n + 1))) K → K) (AWZ.linearFamilyEquation (AWZ.Geometry.coefficientOnChart K C φ)) = 0 →
              ∃ (j : Option (Fin (n + 1))),
                (MvPolynomial.eval fun (z : Option (Fin (n + 1))) => z.elim t y : MvPolynomial (Option (Fin (n + 1))) K → K)
                    ((MvPolynomial.pderiv j : MvPolynomial (Option (Fin (n + 1))) K → MvPolynomial (Option (Fin (n + 1))) K) (AWZ.linearFamilyEquation (AWZ.Geometry.coefficientOnChart K C φ))) ≠
                  0
  linear_quotient_locally_free : ∀ (K : Type u) [inst : Field K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a) [CategoryTheory.Epi φ.hom],
      AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree (AWZ.Geometry.projectiveSpace K 1) (AWZ.Geometry.linearFamilyQuotient K φ).obj
  linear_quotient_rank : ∀ (K : Type u) [inst : Field K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a) [CategoryTheory.Epi φ.hom]
      (hE : AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree (AWZ.Geometry.projectiveSpace K 1) (AWZ.Geometry.linearFamilyQuotient K φ).obj) (x : ↥(AWZ.Geometry.projectiveSpace K 1)),
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank { obj := (AWZ.Geometry.linearFamilyQuotient K φ).obj, property := hE } : ↥(AWZ.Geometry.projectiveSpace K 1) → ℕ) x = n
  p1_vector_bundle_splits : ∀ (K : Type u) [inst : Field K] (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (AWZ.Geometry.projectiveSpace K 1)) (n : ℕ),
      (∀ (x : ↥(AWZ.Geometry.projectiveSpace K 1)), (E.rank : ↥(AWZ.Geometry.projectiveSpace K 1) → ℕ) x = n) → ∃ (a : Fin n → ℤ), Nonempty (E ≅ AWZ.Geometry.p1SplitBundle K n a)
  split_p1_projective_bundle_toric : ∀ (K : Type u) [inst : Field K] (n : ℕ),
      1 ≤ n →
        ∀ (a : Fin n → ℤ),
          AWZ.Geometry.IsToric
            (CategoryTheory.CategoryStruct.comp
              ((AWZ.Geometry.projectiveSpace K 1).projectiveBundleToBase ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent (AWZ.Geometry.projectiveSpace K 1)).obj (AWZ.Geometry.p1SplitBundle K n a)))
              (AWZ.Geometry.projectiveSpaceOver K 1).hom)
  toric_iso : ∀ (K : Type u) [inst : Field K] {X Y : AlgebraicGeometry.Scheme} (sX : X ⟶ AWZ.Geometry.fieldBase K) (sY : Y ⟶ AWZ.Geometry.fieldBase K) (e : X ≅ Y),
      CategoryTheory.CategoryStruct.comp e.hom sY = sX → (AWZ.Geometry.IsToric sX ↔ AWZ.Geometry.IsToric sY)
  ordinary_hyperplane_toric : ∀ (K : Type u) [inst : Field K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d), 1 ≤ m 0 → d 0 = 1 → AWZ.Geometry.IsToric (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H)
  ordinary_hyperplane_model : ∀ (K : Type u) [inst : Field K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
      1 ≤ m 0 →
        d 0 = 1 →
          ∃ (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.projectiveSpace K (m 0 - 1)),
            CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.projectiveSpaceOver K (m 0 - 1)).hom = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H
  standard_point_blowup_smooth : ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → AlgebraicGeometry.SmoothOfRelativeDimension d (AWZ.Geometry.standardPointBlowupStructureMap K d)
  standard_point_blowup_proper : ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → AlgebraicGeometry.IsProper (AWZ.Geometry.standardPointBlowupStructureMap K d)
  standard_point_blowup_nonempty : ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → Nonempty ↥(AWZ.Geometry.standardPointBlowup K d)
  standard_exceptional_cartier : ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier
  standard_exceptional_smooth : ∀ (K : Type u) [inst : Field K] (d : ℕ),
      2 ≤ d → ∀ (i : Option (Fin (d + 1))), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp (AWZ.Geometry.standardExceptionalIdeal K d i).subschemeι (AWZ.Geometry.standardPointBlowupStructureMap K d))
  standard_exceptional_disjoint : ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → Pairwise fun (i j : Option (Fin (d + 1))) => Disjoint (AWZ.Geometry.standardExceptionalIdeal K d i).support (AWZ.Geometry.standardExceptionalIdeal K d j).support
  standard_exceptional_negative : ∀ (K : Type u) [inst : Field K] (d : ℕ),
      2 ≤ d →
        ∀ (hE : ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier) (i : Option (Fin (d + 1))) (q : ℕ),
          1 ≤ q → ¬AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.divisorNormalClass (AWZ.Geometry.standardExceptionalIdeal K d i) (hE i) ^ (↑q : ℤ))
  standard_point_blowup_canonical : ∀ (K : Type u) [Field K] (d : ℕ), 2 ≤ d →
        ∀ [AlgebraicGeometry.SmoothOfRelativeDimension d (AWZ.Geometry.standardPointBlowupStructureMap K d)]
          (hE : ∀ i, (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier),
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (AWZ.Geometry.standardBlowupCanonicalBundle K d) =
          AWZ.Geometry.standardBlowupHyperplaneClass K d ^ (-(d : ℤ) - 1) *
            ∏ i, AWZ.Geometry.standardExceptionalClass K d i (hE i) ^ (-((d : ℤ) - 1))
  standard_blowup_polynomial_sections : ∀ (K : Type u) [inst : Field K] (d : ℕ),
      2 ≤ d →
        ∀ (hE : ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier) (D : ℕ) (m : Option (Fin (d + 1)) → ℕ),
          AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.standardBlowupPolynomialClass K d D hE m) →
            ∃ (G : MvPolynomial (Fin (d + 1)) K), G ≠ 0 ∧ G.IsHomogeneous D ∧ (∀ (i : Fin (d + 1)), G ∈ AWZ.coordinatePointIdeal i ^ m (Option.some i)) ∧ G ∈ AWZ.diagonalPointIdeal ^ m Option.none
  projective_frame_blowup_model : ∀ (K : Type u) [inst : Field K] (d : ℕ),
      2 ≤ d →
        ∀ (Q : Fin (d + 2) → Fin (d + 1) → K),
          AWZ.Geometry.InGeneralLinearPosition K d Q →
            ∃ (e : AWZ.Geometry.pointBlowup K d Q ≅ AWZ.Geometry.standardPointBlowup K d),
              CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.standardPointBlowupStructureMap K d) = AWZ.Geometry.pointBlowupStructureMap K d Q
  negative_divisors_compatible_section : ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} [Nonempty ↥X] (s : X ⟶ AWZ.Geometry.fieldBase K) (n : ℕ)
      [AlgebraicGeometry.SmoothOfRelativeDimension n s] [AlgebraicGeometry.IsProper s] (ω : TauCeti.AlgebraicGeometry.InvertibleSheaf X),
      Nonempty (ω.obj ≅ TauCeti.AlgebraicGeometry.differentialForms K s n) →
        ∀ {ι : Type v} [inst_6 : Fintype ι] (J : ι → X.IdealSheafData) (hJ : ∀ (i : ι), (J i).IsEffectiveCartier),
          (∀ (i : ι), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp (J i).subschemeι s)) →
            (Pairwise fun (i j : ι) => Disjoint (J i).support (J j).support) →
              (∀ (i : ι) (q : ℕ), 1 ≤ q → q ≤ p → ¬AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.divisorNormalClass (J i) (hJ i) ^ (↑q : ℤ))) →
                AWZ.Geometry.GloballyFLiftable p K X s →
                  AWZ.Geometry.HasNonzeroSectionClass (TauCeti.AlgebraicGeometry.LineBundleClass.mk ω ^ (1 - (↑p : ℤ)) * ∏ i : ι, TauCeti.AlgebraicGeometry.LineBundleClass.mk (hJ i).toInvertibleSheaf ^ ((↑p : ℤ) - 1))
  standard_blowup_lift_baseChange : ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] (L : Type u) [inst_3 : Field L] [Algebra K L] [inst_5 : CharP L p] [PerfectRing L p] (d : ℕ),
      AWZ.Geometry.GloballyFLiftable p K (AWZ.Geometry.standardPointBlowup K d) (AWZ.Geometry.standardPointBlowupStructureMap K d) →
        AWZ.Geometry.GloballyFLiftable p L (AWZ.Geometry.standardPointBlowup L d) (AWZ.Geometry.standardPointBlowupStructureMap L d)
  point_blowup_trace_splitting : ∀ (p : ℕ) (K : Type u) [inst : Field K] [Fact (Nat.Prime p)] [CharP K p] [PerfectRing K p] (d : ℕ),
      2 ≤ d →
        ∀ (G : MvPolynomial (Fin (d + 1)) K),
          G.IsHomogeneous ((d + 1) * (p - 1)) →
            (∀ (i : Fin (d + 1)), G ∈ AWZ.coordinatePointIdeal i ^ ((d - 1) * (p - 1))) →
              G ∈ AWZ.diagonalPointIdeal ^ ((d - 1) * (p - 1)) →
                (G.coeff : (Fin (d + 1) →₀ ℕ) → K) (AWZ.equalExponent (d + 1) (p - 1)) = 1 → Nonempty (AWZ.Geometry.FrobeniusSplitting p (AWZ.Geometry.standardPointBlowup K d))
  configuration_quotient_smooth : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m), AlgebraicGeometry.Smooth (AWZ.Geometry.configurationQuotientStructureMap K W.weight)
  configuration_quotient_proper : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m), AlgebraicGeometry.IsProper (AWZ.Geometry.configurationQuotientStructureMap K W.weight)
  ricci_light_common_open : ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m),
      1 ≤ m →
        (∀ (I : Finset (Fin (m + 4))), W.total < 2 * ∑ i ∈ I, W.weight i → 3 ≤ I.card) →
          Nonempty (AWZ.Geometry.CommonOpenComparison (AWZ.Geometry.configurationQuotientStructureMap K W.weight) (AWZ.Geometry.standardPointBlowupStructureMap K (m + 1)))
  polynomial_multigraded_iff_torus_character : ∀ (R : Type u) [inst : CommRing R] {ι : Type v} {σ : Type w} [inst_1 : Fintype ι] [DecidableEq ι] (w : σ → ι → ℕ) (deg : ι → ℕ) (f : MvPolynomial σ R),
      MvPolynomial.IsWeightedHomogeneous w f deg ↔
        ∀ (S : Type u) [inst_3 : CommRing S] [inst_4 : Algebra R S] (t : ι → Sˣ) (x : σ → S),
          (MvPolynomial.aeval fun (i : σ) => (∏ j : ι, (↑(t j) : S) ^ w i j) * x i : MvPolynomial σ R → S) f = (∏ j : ι, (↑(t j) : S) ^ deg j) * (MvPolynomial.aeval x : MvPolynomial σ R → S) f
  sl2_invariant_gl2_character : ∀ (R : Type u) [inst : CommRing R] {n : ℕ} (f : AWZ.Geometry.ConfigurationPolynomial R n) (h : ℕ),
      MvPolynomial.IsHomogeneous f (2 * h) →
        AWZ.Geometry.IsConfigurationInvariant R f →
          ∀ {S : Type u} [inst_1 : CommRing S] [inst_2 : Algebra R S] (a b c d : S),
            IsUnit (a * d - b * c) →
              ∀ (x y : Fin n → S),
                (AWZ.Geometry.configurationEval R (fun (i : Fin n) => a * x i + b * y i) fun (i : Fin n) => c * x i + d * y i : AWZ.Geometry.ConfigurationPolynomial R n → S) f =
                  (a * d - b * c) ^ h * (AWZ.Geometry.configurationEval R x y : AWZ.Geometry.ConfigurationPolynomial R n → S) f
  monomial_slice_proj_toric : ∀ (K : Type u) [Field K] [IsAlgClosed K] {m : ℕ}
        (W : AWZ.Geometry.ConfigurationPolarization m),
        (∀ i, 0 < AWZ.Geometry.sliceDegree W i) →
        AWZ.Geometry.sliceDegree W 0 + AWZ.Geometry.sliceDegree W 1 =
          ∑ l : Fin (m + 2), AWZ.Geometry.sliceDegree W l.succ.succ →
        AWZ.Geometry.IsToric (AWZ.Geometry.sliceQuotientStructureMap K W)
  collision_stratum_height : ∀ (K : Type u) [inst : Field K] {n : ℕ} (I : Finset (Fin n)),
      I.Nonempty → ∀ x ∈ AWZ.Geometry.configurationStratum K I, (↑(I.card - 1) : WithBot ℕ∞) ≤ ringKrullDim (↑((AWZ.Geometry.configurationAmbient K n).presheaf.stalk x) : Type u)
  collision_stratum_generic_height : ∀ (K : Type u) [inst : Field K] {n : ℕ} (I : Finset (Fin n)),
      I.Nonempty → ∃ x ∈ AWZ.Geometry.configurationStratum K I, ringKrullDim (↑((AWZ.Geometry.configurationAmbient K n).presheaf.stalk x) : Type u) = (↑(I.card - 1) : WithBot ℕ∞)
end AWZ.Geometry

namespace AWZ.Geometry.MultiprojectiveHypersurface
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [IsAlgClosed K]
theorem hypersurface_classification [hLiterature : AWZ.Geometry.LiteratureHypotheses.{u, 0, 0}] {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i) :
    (BottVanishing H.structureMap ↔ IsToric H.structureMap) ∧
      (IsToric H.structureMap ↔ ToricMultidegree m d) := by sorry
theorem hypersurface_frobenius_classification [hLiterature : AWZ.Geometry.LiteratureHypotheses.{u, 0, 0}] (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hr : 1 ≤ r)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) (hM : 4 ≤ ∑ i, m i) :
    (GloballyFLiftable p K H.scheme H.structureMap ↔ IsToric H.structureMap) ∧
      (GloballyFLiftable p K H.scheme H.structureMap ↔ ToricMultidegree m d) := by sorry
end AWZ.Geometry.MultiprojectiveHypersurface

namespace AWZ.Geometry.MultiprojectiveHypersurface
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [IsAlgClosed K] {m d : Fin 2 → ℕ} (H : MultiprojectiveHypersurface K m d)
theorem bidegree_one_split_scroll [hLiterature : AWZ.Geometry.LiteratureHypotheses.{u, 0, 0}] (hm : m 0 = 1) (hd : d 1 = 1) (hn : 1 ≤ m 1) :
    ∃ c : Fin (m 1) → ℤ,
      ∃ e : H.scheme ≅ (projectiveSpace K 1).projectiveBundle
        ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K (m 1) c)),
        e.hom ≫ ((projectiveSpace K 1).projectiveBundleToBase
          ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj (p1SplitBundle K (m 1) c)) ≫
            (projectiveSpaceOver K 1).hom) = H.structureMap := by sorry
end AWZ.Geometry.MultiprojectiveHypersurface

namespace AWZ.Geometry
open AlgebraicGeometry
variable (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
theorem configuration_full_classification [hLiterature : AWZ.Geometry.LiteratureHypotheses.{u, 0, 0}] {m : ℕ} (W : ConfigurationPolarization m) :
    Nonempty (FrobeniusSplitting p (configurationQuotient K W.weight)) ∧
      (GloballyFLiftable p K (configurationQuotient K W.weight)
        (configurationQuotientStructureMap K W.weight) ↔
          IsToric (configurationQuotientStructureMap K W.weight)) ∧
      (IsToric (configurationQuotientStructureMap K W.weight) ↔ W.HeavyPair) ∧
      (W.HeavyPair ↔ ComplementHasCodimensionOne (configurationStableOpen K W.weight).ι) := by sorry
theorem four_label_heavy (W : ConfigurationPolarization 0) : W.HeavyPair := by sorry
end AWZ.Geometry

namespace AWZ.Geometry
open CategoryTheory AlgebraicGeometry
variable (p : ℕ) (K : Type u) [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem point_blowup_theorem [hLiterature : AWZ.Geometry.LiteratureHypotheses.{u, 0, 0}] (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (d + 2) → Fin (d + 1) → K) (hQ : InGeneralLinearPosition K d Q) :
    Nonempty (FrobeniusSplitting p (pointBlowup K d Q)) ∧
      ¬ GloballyFLiftable p K (pointBlowup K d Q) (pointBlowupStructureMap K d Q) ∧
      ¬ IsToric (pointBlowupStructureMap K d Q) := by sorry
end AWZ.Geometry

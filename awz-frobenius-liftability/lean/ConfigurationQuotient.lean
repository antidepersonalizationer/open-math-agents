import TauCeti.RingTheory.GradedAlgebra.DirectSum
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic

/-! The actual invariant-section Proj defining the configuration quotient.
The definition works over any commutative coefficient ring, including Z.
Invariance is tested over all coefficient algebras, not only rational
points of the ground field. No toricity, blowup model, smoothness or
Frobenius property occurs in the definition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped DirectSum
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace AWZ.Geometry
universe u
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
    SetLike.GradedMonoid (configurationSection R w) where
  one_mem := by
    constructor
    · change IsWeightedHomogeneous configurationVariableDegree
        (1 : ConfigurationPolynomial R n) (fun i => 0 * w i)
      have h : (fun i => 0 * w i) = (0 : Fin n → ℕ) := by ext i; simp
      rw [h]
      exact MvPolynomial.isWeightedHomogeneous_one R _
    · exact (configurationInvariants R n).one_mem
  mul_mem := by
    intro i j f g hf hg
    refine ⟨?_, (configurationInvariants R n).mul_mem hf.2 hg.2⟩
    change (f * g).IsWeightedHomogeneous configurationVariableDegree (fun a => (i + j) * w a)
    convert hf.1.mul hg.1 using 1
    ext a
    exact Nat.add_mul i j (w a)

abbrev ConfigurationSectionRing (w : Fin n → ℕ) :=
  ⨁ k : ℕ, configurationSection R w k

def configurationSectionGrading (w : Fin n → ℕ) :=
  DirectSum.summand R (fun k : ℕ => ↥(configurationSection R w k))

instance configurationSubmoduleAddSubgroup (w : Fin n → ℕ) :
    AddSubgroupClass (Submodule R (ConfigurationSectionRing R w)) (ConfigurationSectionRing R w) :=
  @Submodule.addSubgroupClass R (ConfigurationSectionRing R w)
    inferInstance inferInstance inferInstance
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

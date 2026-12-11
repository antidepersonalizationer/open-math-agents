import ConfigurationQuotient
import Coordinates

/-! The actual invariant polynomials used in the Pluecker morphism.
All transformation and multidegree calculations hold over any ring. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {n : ℕ}

def pluckerCoordinate (i j : Fin n) : ConfigurationPolynomial R n :=
  X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0)

@[simp] theorem configurationEval_plucker {S : Type u} [CommRing S] [Algebra R S]
    (x y : Fin n → S) (i j : Fin n) :
    configurationEval R x y (pluckerCoordinate R i j) = x i * y j - y i * x j := by
  simp [pluckerCoordinate, configurationEval]

theorem plucker_transform {S : Type u} [CommRing S] [Algebra R S]
    (a b c d : S) (x y : Fin n → S) (i j : Fin n) :
    configurationEval R (fun i => a * x i + b * y i) (fun i => c * x i + d * y i)
      (pluckerCoordinate R i j) =
      (a * d - b * c) * configurationEval R x y (pluckerCoordinate R i j) := by
  simp only [configurationEval_plucker]
  ring

theorem plucker_invariant (i j : Fin n) :
    pluckerCoordinate R i j ∈ configurationInvariants R n := by
  intro S _ _ a b c d hdet x y
  rw [plucker_transform, hdet, one_mul]

theorem plucker_multidegree (i j : Fin n) :
    (pluckerCoordinate R i j).IsWeightedHomogeneous configurationVariableDegree
      (Pi.single i 1 + Pi.single j 1) := by
  have h₁ := (isWeightedHomogeneous_X (R := R) configurationVariableDegree (i, (0 : Fin 2))).mul
    (isWeightedHomogeneous_X (R := R) configurationVariableDegree (j, (1 : Fin 2)))
  have h₂ := (isWeightedHomogeneous_X (R := R) configurationVariableDegree (i, (1 : Fin 2))).mul
    (isWeightedHomogeneous_X (R := R) configurationVariableDegree (j, (0 : Fin 2)))
  exact h₁.sub h₂

def pluckerSectionPolynomial (s t : Fin n) (J : Finset (Fin n)) (j : Fin n) :
    ConfigurationPolynomial R n :=
  pluckerCoordinate R j t * ∏ i ∈ J.erase j, pluckerCoordinate R s i

theorem pluckerSection_invariant (s t : Fin n) (J : Finset (Fin n)) (j : Fin n) :
    pluckerSectionPolynomial R s t J j ∈ configurationInvariants R n := by
  apply (configurationInvariants R n).mul_mem (plucker_invariant R j t)
  exact Subalgebra.prod_mem _ (fun i _ => plucker_invariant R s i)

theorem pluckerSection_transform {S : Type u} [CommRing S] [Algebra R S]
    (a b c d : S) (x y : Fin n → S) (s t : Fin n) (J : Finset (Fin n)) (j : Fin n) :
    configurationEval R (fun i => a * x i + b * y i) (fun i => c * x i + d * y i)
      (pluckerSectionPolynomial R s t J j) =
      (a * d - b * c) ^ ((J.erase j).card + 1) *
        configurationEval R x y (pluckerSectionPolynomial R s t J j) := by
  simp only [pluckerSectionPolynomial, map_mul, map_prod, plucker_transform,
    Finset.prod_mul_distrib, Finset.prod_const, pow_succ]
  ring

theorem pluckerSection_multidegree (s t : Fin n) (J : Finset (Fin n)) (j : Fin n) :
    (pluckerSectionPolynomial R s t J j).IsWeightedHomogeneous configurationVariableDegree
      ((Pi.single j 1 + Pi.single t 1) +
        ∑ i ∈ J.erase j, (Pi.single s 1 + Pi.single i 1)) := by
  exact (plucker_multidegree R j t).mul
    (IsWeightedHomogeneous.prod (J.erase j) _ _ (fun i _ => plucker_multidegree R s i))

end AWZ.Geometry

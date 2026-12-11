import HypersurfaceTwists
import ProjectiveCohomology
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-! Standard cited tangent-bundle inputs. All objects are actual duals,
pullbacks, twists and differential forms. The interfaces below state
generic background results, with no manuscript-specific dimensions,
bidegree cases, inequalities or classifications assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace AWZ.Geometry
universe u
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

/-- EXTERNAL: the dual Euler sequence, Hartshorne II.8.13, with arbitrary twist. -/
theorem projective_tangent_euler_exists (n : ℕ) (a : ℤ) :
    Nonempty (ProjectiveTangentEulerData K n a) := by
  sorry

/-- EXTERNAL: tangent bundles of a product split into the two pulled-back
tangent bundles; T_(P¹) = O(2); coherent Künneth (Stacks Tag 0BEC).
This formula holds for every twist and every cohomological degree. -/
theorem tangent_kunneth_binary (m : ℕ) (a b : ℤ) (q : ℕ) :
    Module.finrank K (Cohomology (ambientTangentTwistBundle K ![1, m] ![a, b]).obj q) =
      ∑ j ∈ Finset.range (q + 1),
        (hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 (a + 2)) 0 j *
          hodgeNumber K (projectiveSpaceOver K m) (projectiveTwist K m b) 0 (q - j) +
        hodgeNumber K (projectiveSpaceOver K 1) (projectiveTwist K 1 a) 0 j *
          Module.finrank K (Cohomology (projectiveTangentTwistBundle K m b).obj (q - j))) := by
  sorry

/-- EXTERNAL: the tangent-normal sequence of a smooth effective Cartier
divisor in a smooth variety, tensored by an arbitrary line bundle;
Hartshorne II.8.17, or the dual locally split conormal sequence. -/
theorem tangent_normal_exists {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (a : Fin r → ℤ) :
    Nonempty (H.TangentNormalData a) := by
  sorry

/-- EXTERNAL: adjunction and the perfect exterior pairing for a rank-(M-1)
cotangent bundle, Hartshorne II.8.20 and III.7.2. The canonical bundle of
P^m is O(-m-1). This generic formula precedes all choices of the ample
twists made in the manuscript. -/
theorem adjunction_exterior_tangent {r : ℕ} {m d : Fin r → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hM : 2 ≤ ∑ i, m i) (a : Fin r → ℤ) :
    Nonempty (bottSheaf H.structureMap ((∑ i, m i) - 2) (H.twist a) ≅
      (H.tangentTwistBundle (fun i => a i + (d i : ℤ) - (m i : ℤ) - 1)).obj) := by
  sorry

end External
end AWZ.Geometry

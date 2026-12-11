import ExteriorSquareObstruction
import ToricGeometry

/-! Further cited background used in the classification. These statements
contain no new classification from this manuscript. Isomorphisms and all
geometric properties are the actual scheme-theoretic ones. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry.External
universe u
variable (K : Type u) [Field K]

/-- EXTERNAL: invariance of differentials, ample line bundles and sheaf
cohomology under an isomorphism; Hartshorne II.8 and III.2. -/
theorem bott_vanishing_iso {X Y : Scheme.{u}} (sX : X ⟶ fieldBase K) (sY : Y ⟶ fieldBase K)
    (e : X ≅ Y) (he : e.hom ≫ sY = sX) :
    BottVanishing sX ↔ BottVanishing sY := by
  sorry

/-- EXTERNAL: the canonical permutation isomorphism of a finite product
and transport of a Cartier divisor and its ideal line along that
isomorphism (Hartshorne II.3 and II.6). This merely identifies the two
orders of a product with a P¹ factor, and makes no Bott or toric claim. -/
theorem binary_hypersurface_presentation {m d : Fin 2 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (i j : Fin 2)
    (hij : i ≠ j) (hi : m i = 1) :
    ∃ H' : MultiprojectiveHypersurface K ![1, m j] ![d i, d j],
      ∃ e : H.scheme ≅ H'.scheme, e.hom ≫ H'.structureMap = H.structureMap := by
  sorry

/-- EXTERNAL: Kawakami--Totaro, Endomorphisms of varieties and Bott
vanishing, JAG 34 (2025), Proposition 3.2. The one-factor recursive
ambient product is canonically P^(m 0). -/
theorem ordinary_hypersurface_not_bott [IsAlgClosed K] {m d : Fin 1 → ℕ}
    (H : MultiprojectiveHypersurface K m d) (hm : 4 ≤ m 0) (hd : 2 ≤ d 0) :
    ¬ BottVanishing H.structureMap := by
  sorry

/-- EXTERNAL: Bott vanishing for smooth projective toric varieties in
every characteristic, Fujino 2007, Theorem 1.1. -/
theorem toric_bott {X : Scheme.{u}} (s : X ⟶ fieldBase K)
    [Smooth s] [IsProper s] (h : IsToric s) : BottVanishing s := by
  sorry

section PositiveCharacteristic
variable (p : ℕ) [Fact p.Prime] [CharP K p] [hPerfect : PerfectRing K p]
include hPerfect

/-- EXTERNAL: the standard toric Witt/Frobenius lifting, AWZ I,
Example 3.1.2. Perfectness is kept as an explicit hypothesis. -/
theorem toric_frobenius_liftable {X : Scheme.{u}} (s : X ⟶ fieldBase K) (h : IsToric s) :
    GloballyFLiftable p K X s := by
  sorry

/-- EXTERNAL: Buch--Thomsen--Lauritzen--Mehta 1997, Theorem 3. -/
theorem frobenius_liftable_bott {X : Scheme.{u}} (s : X ⟶ fieldBase K)
    [Smooth s] [IsProper s] (h : GloballyFLiftable p K X s) : BottVanishing s := by
  sorry

end PositiveCharacteristic
end AWZ.Geometry.External

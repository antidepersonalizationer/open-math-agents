import ProductGeometry

/-! Explicit external projective-space inputs. These apply to arbitrary
projective dimensions and twists, independently of the manuscript's
hypersurfaces and their internal computations. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

structure ProjectiveEulerData (n : ℕ) (a : ℤ) where
  f : bottSheaf (projectiveSpaceOver K n).hom 1 (projectiveTwist K n a) ⟶
    ⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a - 1)).obj)
  g : (⨁ (fun _ : Fin (n + 1) => (projectiveTwist K n (a - 1)).obj)) ⟶
    (projectiveTwist K n a).obj
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact

namespace External

/-- EXTERNAL: Euler sequence, Stacks Tag 0FMH (Lemma 50.11.1),
or Hartshorne II.8.13, tensored by the arbitrary invertible sheaf O(a). -/
theorem projective_euler_exists (n : ℕ) (a : ℤ) :
    Nonempty (ProjectiveEulerData K n a) := by
  sorry

/-- EXTERNAL: Stacks Tag 0FUK (Lemma 50.11.2(1),(2)), over an arbitrary
field. The trivial-line tensor product is identified by its unitor. -/
theorem projective_hodge (n : ℕ) (hn : 1 ≤ n) (p q : ℕ) :
    hodgeNumber K (projectiveSpaceOver K n) (InvertibleSheaf.trivial _) p q =
      if p = q ∧ p ≤ n then 1 else 0 := by
  sorry

/-- EXTERNAL: Stacks Tag 0FUK (Lemma 50.11.2(3)), positive Serre twists
have no higher cohomology for every exterior degree and every characteristic. -/
theorem projective_positive_twist (n : ℕ) (hn : 1 ≤ n) (a : ℤ) (ha : 0 < a)
    (p q : ℕ) (hq : 0 < q) :
    hodgeNumber K (projectiveSpaceOver K n) (projectiveTwist K n a) p q = 0 := by
  sorry

end External
end AWZ.Geometry

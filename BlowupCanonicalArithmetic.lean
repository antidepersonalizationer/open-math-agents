module
import all AWZDefinitions
public import WittBase
import all WittBase
public import GeometryFoundations
import all GeometryFoundations
public import GeometryBott
import all GeometryBott
public import MultiprojectiveGeometry
import all MultiprojectiveGeometry
public import ExteriorSquareExtension
import all ExteriorSquareExtension
public import SheafExteriorSquare
import all SheafExteriorSquare
public import HypersurfaceConormal
import all HypersurfaceConormal
public import CohomologyFiniteness
import all CohomologyFiniteness
public import ProductGeometry
import all ProductGeometry
public import ExternalProjectiveCohomology
import all ExternalProjectiveCohomology
public import ProjectiveCohomology
import all ProjectiveCohomology
public import MultiTwist
import all MultiTwist
public import Init.Core
import all Init.Core
public import Init.Data.Cast
import all Init.Data.Cast
public import Init.Data.Int.Basic
import all Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
import all Init.Data.Int.Lemmas
public import Init.Data.List.Basic
import all Init.Data.List.Basic
public import Init.Data.List.Perm
import all Init.Data.List.Perm
public import Init.Data.Nat.Basic
import all Init.Data.Nat.Basic
public import Init.Data.Zero
import all Init.Data.Zero
public import Init.Prelude
import all Init.Prelude
public import Init.Tactics
import all Init.Tactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
import all Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
import all Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Int.Cast.Basic
import all Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
import all Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.List.Perm.Basic
import all Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
public import Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Nat.Cast.Basic
import all Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Logic.OpClass
import all Mathlib.Logic.OpClass
public import Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.Common
public import MultiTwist
public import Mathlib.Tactic
public import ExternalInputs

public section
set_option maxHeartbeats 2000000


/-! The manuscript's canonical-divisor calculation, independently of
the generic geometric references providing that canonical divisor. -/
set_option autoImplicit false
open scoped BigOperators
namespace AWZ

theorem compatible_exceptional_class {G ι : Type*} [CommGroup G] [Fintype ι]
    (H : G) (E : ι → G) (d p : ℕ) (hp : 1 ≤ p) :
    (H ^ (-(d : ℤ) - 1) * ∏ i, E i ^ (-((d : ℤ) - 1))) ^ (1 - (p : ℤ)) *
      (∏ i, E i ^ ((p : ℤ) - 1)) =
        H ^ (((d + 1) * (p - 1) : ℕ) : ℤ) *
          ∏ i, E i ^ ((d * (p - 1) : ℕ) : ℤ) := by
  simp only [mul_zpow, Finset.prod_zpow]
  rw [mul_assoc]
  congr 1
  · rw [← zpow_mul]
    congr 1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hp, Nat.cast_one]
    ring
  · rw [← zpow_mul, ← zpow_add]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
    ring

end AWZ

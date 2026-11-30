import Mathlib

/-!
# The two conjectures in OEIS A344409

Sources: https://oeis.org/A344409, https://oeis.org/A133315, https://oeis.org/A006832.
Credit: @antidepersonalizationer
-/

namespace OMA.S_oeis_a344409

/-- `D` is the positive discriminant of a quadratic order of ordinary class number `h`.
A rank-two ℤ-subalgebra of a quadratic field is a full order. Its own class group
uses invertible fractional ideals modulo all nonzero principal fractional ideals. -/
def quadOrderDisc (D h : ℕ) : Prop :=
  0 < D ∧ ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧
    ∃ (O : Subalgebra ℤ K) (b : Module.Basis (Fin 2) ℤ O),
      Algebra.discr ℤ (fun i => b i) = (D : ℤ) ∧ Nat.card (ClassGroup O) = h

/-- `D` occurs in A006832. `NumberField.discr` uses the full ring of integers. -/
def cubicFieldDisc (D : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 3 ∧ NumberField.IsTotallyReal K ∧ NumberField.discr K = (D : ℤ)

/-- The two divisibility cases and the cubic-field criterion, all restricted to
members of A344409. An exact multiple expresses the last `D/4` condition also
when `D` is odd. -/
theorem main : ∀ D : ℕ, quadOrderDisc D 3 →
    (D % 16 = 4 → quadOrderDisc (D / 4) 3 ∨ quadOrderDisc (D / 4) 1) ∧
    (D % 16 = 0 → quadOrderDisc (D / 4) 3) ∧
    (cubicFieldDisc D ↔ ¬ ∃ d : ℕ, D = 4 * d ∧ quadOrderDisc d 3) := by
  sorry

end OMA.S_oeis_a344409

import TwoPointSliceAlgebra
import ConfigurationScaling
import Mathlib.RingTheory.Localization.FractionRing

/-! Uniqueness in two-point normalization, proved over the fraction field
of the universal coordinate ring. The argument uses the actual SL2
invariance and multidegrees; no invariant-theory theorem is admitted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MvPolynomial
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

theorem twoPointRestriction_evaluate {S : Type u} [CommRing S] [Algebra R S]
    (f : ConfigurationPolynomial R (m + 4)) (x y : Fin (m + 2) → S) :
    configurationEval R (Fin.cases 0 (fun j => Fin.cases 1 x j))
      (Fin.cases 1 (fun j => Fin.cases 0 y j)) f =
      configurationEval R x y (twoPointRestriction R f) := by
  have he : (configurationEval R x y).comp (twoPointRestriction R) =
      configurationEval R (Fin.cases 0 (fun j => Fin.cases 1 x j))
        (Fin.cases 1 (fun j => Fin.cases 0 y j)) := by
    ext ij
    rcases ij with ⟨i, c⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
      fin_cases c <;> simp [configurationEval, twoPointRestriction]
  exact (DFunLike.congr_fun he f).symm

theorem invariant_eval_zero_of_slice_zero {S : Type u} [Field S] [Algebra R S]
    (w : Fin (m + 4) → ℕ) (k : ℕ) (f : configurationSection R w k)
    (hf : twoPointRestriction R (f : ConfigurationPolynomial R (m + 4)) = 0)
    (x y : Fin (m + 4) → S) (hne : x 0 * y 1 - y 0 * x 1 ≠ 0) :
    configurationEval R x y f = 0 := by
  let Δ := x 0 * y 1 - y 0 * x 1
  let tx := fun i => y 0 * x i - x 0 * y i
  let ty := fun i => (y 1 * x i - x 1 * y i) / Δ
  have hΔ : Δ ≠ 0 := hne
  have hdet : y 0 * (-(x 1) / Δ) - (-(x 0)) * (y 1 / Δ) = 1 := by
    field_simp [hΔ, Δ]
    ring
  have hinv := f.property.2 S (y 0) (-(x 0)) (y 1 / Δ) (-(x 1) / Δ) hdet x y
  have hnormalize : configurationEval R tx ty f = configurationEval R x y f := by
    have htx : tx = (fun i => y 0 * x i + -x 0 * y i) := by funext i; dsimp [tx]; ring
    have hty : ty = (fun i => y 1 / Δ * x i + -x 1 / Δ * y i) := by funext i; dsimp [ty]; ring
    rw [htx, hty]
    exact hinv
  let bx : Fin (m + 4) → S := Fin.cases 0 (fun j => Fin.cases 1 (fun l : Fin (m + 2) => tx l.succ.succ) j)
  let baseY : Fin (m + 4) → S := Fin.cases 1 (fun j => Fin.cases 0 (fun l : Fin (m + 2) => ty l.succ.succ) j)
  have hx : (fun i => (if i = 1 then -Δ else 1) * bx i) = tx := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · simp [bx, tx]; ring
    · simp [bx, tx, Δ, show (0 : Fin (m + 3)).succ = (1 : Fin (m + 4)) from Fin.succ_zero_eq_one] <;> ring
    · simp [bx, Fin.succ_succ_ne_one]
  have hy : (fun i => (if i = 1 then -Δ else 1) * baseY i) = ty := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · simp only [baseY, Fin.cases_zero, ne_eq, show (0 : Fin (m + 4)) ≠ 1 by simp, ite_false, one_mul]
      dsimp [ty]
      field_simp [hΔ, Δ]
      ring
    · simp [baseY, ty, show (0 : Fin (m + 3)).succ = (1 : Fin (m + 4)) from Fin.succ_zero_eq_one]
      ring
    · simp [baseY, Fin.succ_succ_ne_one]
  have hzero : configurationEval R bx baseY f = 0 := by
    rw [twoPointRestriction_evaluate, hf, map_zero]
  have hscale := configuration_scale_label R (f : ConfigurationPolynomial R (m + 4))
    (fun i => k * w i) f.property.1 1 (-Δ) bx baseY
  rw [hx, hy, hzero, mul_zero, hnormalize] at hscale
  exact hscale

section Field
variable (K : Type u) [Field K]

theorem twoPointRestriction_zero_iff (w : Fin (m + 4) → ℕ) (k : ℕ)
    (f : configurationSection K w k) :
    twoPointRestriction K (f : ConfigurationPolynomial K (m + 4)) = 0 ↔
      (f : ConfigurationPolynomial K (m + 4)) = 0 := by
  constructor
  · intro hf
    let A := ConfigurationPolynomial K (m + 4)
    let F := FractionRing A
    letI : Algebra K F := ((algebraMap A F).comp (algebraMap K A)).toAlgebra
    let emb : A →ₐ[K] F :=
      { toRingHom := algebraMap A F, commutes' := fun _ => rfl }
    let x := fun i => algebraMap A F (X (i, (0 : Fin 2)))
    let y := fun i => algebraMap A F (X (i, (1 : Fin 2)))
    have hinj := IsFractionRing.injective A F
    have hp : (pluckerCoordinate K (0 : Fin (m + 4)) 1) ≠ 0 := by
      intro hp
      have h := twoPointRestriction_pair K (m := m)
      rw [hp, neg_zero, map_zero] at h
      exact zero_ne_one h
    have hΔ : x 0 * y 1 - y 0 * x 1 ≠ 0 := by
      intro h
      apply hp
      apply hinj
      simpa only [A, x, y, pluckerCoordinate, map_zero, map_sub, map_mul] using h
    have hz := invariant_eval_zero_of_slice_zero K w k f hf x y hΔ
    have he : configurationEval K x y = emb := by
      ext ij
      rcases ij with ⟨i, c⟩
      fin_cases c <;> simp [configurationEval, x, y, emb] <;> rfl
    rw [he] at hz
    have hfun : (emb : A → F) = algebraMap A F := rfl
    change (emb : A → F) (f : A) = 0 at hz
    rw [hfun] at hz
    apply hinj
    simpa only [map_zero] using hz
  · intro hf
    rw [hf, map_zero]

end Field
end AWZ.Geometry

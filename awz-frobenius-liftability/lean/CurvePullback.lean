import GenericPoint
import PolynomialBudget
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Maps

/-! Algebraic content of the curve restriction in Proposition 4.3.
The point ideals below are genuine ideals in a multivariate polynomial ring.
This file does not assume the desired multiplicity bound as an input. -/
set_option autoImplicit false
open scoped BigOperators

namespace AWZ

theorem homogeneous_substitution_natDegree_le
    {K ι : Type*} [Field K] (F : MvPolynomial ι K) {D d : ℕ}
    (hF : F.IsHomogeneous D) (v : ι → Polynomial K)
    (hv : ∀ i, (v i).natDegree ≤ d) :
    (F.eval₂ Polynomial.C v).natDegree ≤ d * D := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  calc
    (Polynomial.C (F.coeff s) * ∏ i ∈ s.support, v i ^ s i).natDegree
        ≤ (Polynomial.C (F.coeff s)).natDegree +
          (∏ i ∈ s.support, v i ^ s i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i ∈ s.support, (v i ^ s i).natDegree := by
      simp only [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i * d := by
      simp only [zero_add]
      exact Finset.sum_le_sum fun i hi => Polynomial.natDegree_pow_le_of_le _ (hv i)
    _ = d * D := by
      rw [← Finset.sum_mul, ← hF.degree_eq_sum_deg_support hs]
      exact Nat.mul_comm _ _

theorem homogeneous_eval_scale
    {K ι : Type*} [Field K] (F : MvPolynomial ι K) {D : ℕ}
    (hF : F.IsHomogeneous D) (a : ι → K) (c : K) :
    MvPolynomial.eval (fun i => c * a i) F = c ^ D * MvPolynomial.eval a F := by
  classical
  simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    RingHom.id_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hF.degree_eq_sum_deg_support hs]
  ring

theorem eval_mv_substitution
    {K ι : Type*} [Field K] (F : MvPolynomial ι K)
    (v : ι → Polynomial K) (r : K) :
    (F.eval₂ Polynomial.C v).eval r =
      MvPolynomial.eval (fun i => (v i).eval r) F := by
  have hcomp : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id K := by
    ext x
    simp
  have he := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom r) Polynomial.C v F
  rw [hcomp] at he
  exact he

theorem rootMultiplicity_of_mem_span_pow
    {K R : Type*} [Field K] [CommRing R] (φ : R →+* Polynomial K)
    (S : Set R) (r : K) {F : R} {m : ℕ}
    (hF : F ∈ Ideal.span S ^ m) (hφ : φ F ≠ 0)
    (hS : ∀ f ∈ S, (φ f).eval r = 0) :
    m ≤ (φ F).rootMultiplicity r := by
  have hmap : Ideal.map φ (Ideal.span S) ≤
      Ideal.span ({Polynomial.X - Polynomial.C r} : Set (Polynomial K)) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro f hf
    change φ f ∈ Ideal.span ({Polynomial.X - Polynomial.C r} : Set (Polynomial K))
    rw [Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.mpr (hS f hf)
  have hmem := Ideal.mem_map_of_mem φ hF
  rw [Ideal.map_pow] at hmem
  have hpow := pow_le_pow_left' hmap m
  have htarget := hpow hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at htarget
  exact (Polynomial.le_rootMultiplicity_iff hφ).mpr htarget

noncomputable def coordinatePointIdeal {K ι : Type*} [Field K] (i : ι) : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ j, j ≠ i ∧ f = MvPolynomial.X j}

noncomputable def diagonalPointIdeal {K ι : Type*} [Field K] : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ i j, f = MvPolynomial.X i - MvPolynomial.X j}

section FiniteCurves
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- An affine reparametrization of the homogeneous Lagrange curve.
The diagonal point is at parameter zero; all coordinate vertices are finite. -/
noncomputable def reciprocalCurvePolynomial (t : ι → K) (i : ι) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (t j) * Polynomial.X)

theorem reciprocalCurve_eval (t : ι → K) (i : ι) (x : K) :
    (reciprocalCurvePolynomial t i).eval x =
      ∏ j ∈ Finset.univ.erase i, (1 - t j * x) := by
  simp [reciprocalCurvePolynomial, Polynomial.eval_prod]

theorem reciprocalCurve_eval_zero (t : ι → K) (i : ι) :
    (reciprocalCurvePolynomial t i).eval 0 = 1 := by
  simp [reciprocalCurve_eval]

theorem reciprocalCurve_eval_other (t : ι → K) (ht : ∀ i, t i ≠ 0)
    (i j : ι) (hij : i ≠ j) :
    (reciprocalCurvePolynomial t j).eval (t i)⁻¹ = 0 := by
  rw [reciprocalCurve_eval]
  apply Finset.prod_eq_zero_iff.mpr
  refine ⟨i, by simp [hij], ?_⟩
  rw [mul_inv_cancel₀ (ht i), sub_self]

theorem reciprocalCurve_natDegree_le (t : ι → K) (i : ι) :
    (reciprocalCurvePolynomial t i).natDegree ≤ Fintype.card ι - 1 := by
  rw [reciprocalCurvePolynomial]
  calc
    (∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (t j) * Polynomial.X)).natDegree
        ≤ ∑ j ∈ Finset.univ.erase i,
          (1 - Polynomial.C (t j) * Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1)
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = Fintype.card ι - 1 := by simp

theorem reciprocalCurve_coverage (a : ι → K) (ha : ∀ i, a i ≠ 0) (i : ι) :
    (reciprocalCurvePolynomial (fun j => 1 - (a j)⁻¹) i).eval 1 =
      (∏ j, (a j)⁻¹) * a i := by
  rw [reciprocalCurve_eval]
  simp only [mul_one, sub_sub_cancel]
  have hp := Finset.prod_erase_mul Finset.univ (fun j => (a j)⁻¹)
    (Finset.mem_univ i)
  calc
    (∏ j ∈ Finset.univ.erase i, (a j)⁻¹) =
        ((∏ j ∈ Finset.univ.erase i, (a j)⁻¹) * (a i)⁻¹) * a i := by
      rw [mul_assoc, inv_mul_cancel₀ (ha i), mul_one]
    _ = _ := by rw [hp]

omit [DecidableEq ι] in
theorem exists_point_avoiding_zero_one_diagonals [Infinite K]
    (G : MvPolynomial ι K) (hG : G ≠ 0) :
    ∃ a : ι → K, MvPolynomial.eval a G ≠ 0 ∧
      (∀ i, a i ≠ 0) ∧ (∀ i, a i ≠ 1) ∧ Function.Injective a := by
  let P : MvPolynomial ι K := G * ∏ i, (MvPolynomial.X i - 1)
  have hP : P ≠ 0 := by
    apply mul_ne_zero hG
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hz
    have he := congrArg (MvPolynomial.eval (fun _ : ι => (0 : K))) hz
    simp at he
  obtain ⟨a, haP, ha, hinj⟩ := exists_distinct_nonzero_point_off_polynomial P hP
  have he : MvPolynomial.eval a G * ∏ i, (a i - 1) ≠ 0 := by
    simpa [P, MvPolynomial.eval_prod] using haP
  refine ⟨a, (mul_ne_zero_iff.mp he).1, ha, ?_, hinj⟩
  intro i
  exact sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp he).2
    i (Finset.mem_univ i))

omit [Fintype ι] [DecidableEq ι] in
/-- All d+2 interpolation nodes are finite after this reparametrization. -/
theorem reciprocal_nodes_injective (t : ι → K) (ht : ∀ i, t i ≠ 0)
    (hinj : Function.Injective t) :
    Function.Injective (fun o : Option ι => o.elim 0 (fun i => (t i)⁻¹)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j => exact False.elim (inv_ne_zero (ht j) h.symm)
  | some i =>
    cases y with
    | none => exact False.elim (inv_ne_zero (ht i) h)
    | some j => exact congrArg some (hinj (inv_injective h))

/-- The complete polynomial obstruction used in Proposition 4.3, in standard
coordinates. Membership in powers of the genuine homogeneous point ideals
implies vanishing; neither root multiplicities nor curve pullbacks are assumed.
The numerical budget is left general so the geometric instance is transparent. -/
theorem homogeneous_point_ideal_obstruction [Infinite K]
    (G : MvPolynomial ι K) {D m : ℕ} (hG : G.IsHomogeneous D)
    (hvertices : ∀ i : ι, G ∈ coordinatePointIdeal i ^ m)
    (hdiagonal : G ∈ (diagonalPointIdeal : Ideal (MvPolynomial ι K)) ^ m)
    (hbudget : (Fintype.card ι - 1) * D < (Fintype.card ι + 1) * m) : G = 0 := by
  by_contra hne
  obtain ⟨a, hGa, ha0, ha1, haInj⟩ := exists_point_avoiding_zero_one_diagonals G hne
  let t : ι → K := fun i => 1 - (a i)⁻¹
  have ht : ∀ i, t i ≠ 0 := by
    intro i hz
    have hi : (a i)⁻¹ = 1 := (sub_eq_zero.mp hz).symm
    exact ha1 i (inv_eq_one.mp hi)
  have htInj : Function.Injective t := by
    intro i j hij
    apply haInj
    apply inv_injective
    simpa only [t, sub_sub_cancel] using congrArg (fun x : K => 1 - x) hij
  let v := reciprocalCurvePolynomial t
  let φ := MvPolynomial.eval₂Hom Polynomial.C v
  let q : Polynomial K := φ G
  have hq : q ≠ 0 := by
    have he : q.eval 1 = (∏ i, (a i)⁻¹) ^ D * MvPolynomial.eval a G := by
      change (G.eval₂ Polynomial.C v).eval 1 = _
      rw [eval_mv_substitution]
      have hv : (fun i => (v i).eval 1) = fun i => (∏ j, (a j)⁻¹) * a i := by
        funext i
        exact reciprocalCurve_coverage a ha0 i
      rw [hv, homogeneous_eval_scale G hG]
    intro hz
    have he0 : q.eval 1 = 0 := by rw [hz, Polynomial.eval_zero]
    rw [he] at he0
    exact mul_ne_zero (pow_ne_zero _ (reciprocal_scale_ne_zero a ha0)) hGa he0
  have hrootVertices (i : ι) : m ≤ q.rootMultiplicity (t i)⁻¹ := by
    apply rootMultiplicity_of_mem_span_pow φ
      {f | ∃ j, j ≠ i ∧ f = MvPolynomial.X j} (t i)⁻¹ (hvertices i) hq
    rintro f ⟨j, hji, rfl⟩
    simpa only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] using
      reciprocalCurve_eval_other t ht i j hji.symm
  have hrootDiagonal : m ≤ q.rootMultiplicity 0 := by
    apply rootMultiplicity_of_mem_span_pow φ
      {f | ∃ i j, f = MvPolynomial.X i - MvPolynomial.X j} 0 hdiagonal hq
    rintro f ⟨i, j, rfl⟩
    simp only [φ, map_sub, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.eval_sub, v, reciprocalCurve_eval_zero, sub_self]
  let nodes : Option ι → K := fun o => o.elim 0 (fun i => (t i)⁻¹)
  have hnodes := reciprocal_nodes_injective t ht htInj
  have hroots : ∀ o : Option ι, m ≤ q.rootMultiplicity (nodes o) := by
    intro o
    cases o with
    | none => exact hrootDiagonal
    | some i => exact hrootVertices i
  have hlow := polynomial_multiplicity_budget q nodes hnodes m hroots
  have hhigh : q.natDegree ≤ (Fintype.card ι - 1) * D :=
    homogeneous_substitution_natDegree_le G hG v (reciprocalCurve_natDegree_le t)
  simp only [Fintype.card_option] at hlow
  omega

/-- The degree and multiplicity values produced by exceptional compatibility. -/
theorem blowup_homogeneous_polynomial_obstruction
    [Infinite K] {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    (G : MvPolynomial (Fin (d + 1)) K)
    (hG : G.IsHomogeneous ((d + 1) * (p - 1)))
    (hvertices : ∀ i, G ∈ coordinatePointIdeal i ^ (d * (p - 1)))
    (hdiagonal : G ∈ (diagonalPointIdeal : Ideal (MvPolynomial (Fin (d + 1)) K)) ^
      (d * (p - 1))) : G = 0 := by
  apply homogeneous_point_ideal_obstruction G hG hvertices hdiagonal
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  have hpos : 0 < d * (p - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

end FiniteCurves

end AWZ

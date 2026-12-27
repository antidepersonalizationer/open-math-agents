module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Stabilizers.Diagonal

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module

namespace AWZReview
abbrev Cyclic.Vec (n : ℕ) (K : Type*) := Fin n → K
abbrev Cyclic.Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
abbrev Minors.Rect (n b : ℕ) (R : Type*) := Matrix (Fin n) (Fin b) R
end AWZReview

section
/-
An invariant subspace for coordinate-wise Frobenius is generated
by fixed vectors. Reduce the number of allowed nonzero coefficients.
If the normalized vector is not fixed, its Frobenius difference has
smaller support and can eliminate a second coefficient.
-/

namespace AWZReview.Lang
open Cyclic Matrix
variable {n : ℕ} {K : Type*} [Field K] (p : ℕ)

private lemma reduce_support (hp : p ≠ 0) (U V : Submodule K (Vec n K))
    (hs : ∀ x ∈ U, (fun i => x i ^ p) ∈ U)
    (hfix : ∀ x ∈ U, (∀ i, x i ^ p = x i) → x ∈ V)
    (s : Finset (Fin n)) (x : Vec n K) (hx : x ∈ U)
    (h : ∀ i ∉ s, x i = 0) : x ∈ V := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h0 : ∀ i, x i = 0
    · rw [show x = 0 from funext h0];exact V.zero_mem
    push Not at h0
    obtain ⟨j,hj⟩ := h0
    have aux (i : Fin n) (his : i ∈ s) (v : Vec n K) (hu : v ∈ U)
        (hz : ∀ l ∉ s, v l = 0) (hi : v i = 0) : v ∈ V := by
      apply ih (s.erase i) (Finset.erase_ssubset his) v hu
      intro l hl
      by_cases heq : l = i
      · rwa [heq]
      exact hz l (fun he => hl (Finset.mem_erase.mpr ⟨heq,he⟩))
    let y := (x j)⁻¹ • x
    have hy : y ∈ U := U.smul_mem _ hx
    have hyj : y j = 1 := inv_mul_cancel₀ hj
    have hxy : x j • y = x := smul_inv_smul₀ hj x
    by_cases hf : ∀ i, y i ^ p = y i
    · exact hxy ▸ V.smul_mem (x j) (hfix y hy hf)
    let z : Vec n K := (fun i => y i ^ p) - y
    have hz : z ∈ U := U.sub_mem (hs y hy) hy
    have hzj : z j = 0 := by simp [z,hyj]
    have hz0 (i : Fin n) (hi : i ∉ s) : z i = 0 := by
      simp [z,y,h i hi,zero_pow hp]
    have hv := aux j (Classical.byContradiction fun hn => hj (h _ hn)) z hz hz0 hzj
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    have hzi : z i ≠ 0 := sub_ne_zero.mpr hi
    let t := x i / z i
    have hv' : x - t • z ∈ V := by
      apply aux i (Classical.byContradiction fun hn => hzi (hz0 i hn)) _ (U.sub_mem hx (U.smul_mem _ hz))
      · intro l hl;simp [h l hl,hz0 l hl]
      · simp [t,div_mul_cancel₀ _ hzi]
    simpa using V.add_mem hv' (V.smul_mem t hv)

variable [Fact p.Prime] [CharP K p]

def primeVec {R : Type*} [CommRing R] [CharP R p] (v : Vec n (ZMod p)) :
    Vec n R := (ZMod.castHom (m := p) dvd_rfl R) ∘ v

lemma fixed_iff (x : Vec n K) :
    (∀ i, x i ^ p = x i) ↔ ∃ v : Vec n (ZMod p), x = primeVec p v := by
  constructor
  · intro hx
    have ex (i) : ∃ y, (ZMod.castHom (m := p) dvd_rfl K) y = x i := by
      rw [← RingHom.mem_fieldRange,ZMod.fieldRange_castHom_eq_bot,Subfield.mem_bot_iff_pow_eq_self K p]
      exact hx i
    choose v hv using ex
    exact ⟨v,(funext hv).symm⟩
  · rintro ⟨v,rfl⟩ i
    simp only [primeVec,Function.comp_apply,← map_pow,ZMod.pow_card]

theorem prime_span (U V : Submodule K (Vec n K))
    (hs : ∀ x ∈ U, (fun i => x i ^ p) ∈ U)
    (hfix : ∀ v : Vec n (ZMod p), primeVec p v ∈ U → primeVec p v ∈ V) : U ≤ V := by
  intro x hx
  apply reduce_support p (Fact.out : p.Prime).ne_zero U V hs _ Finset.univ x hx (by simp)
  intro y hy hf
  obtain ⟨v,rfl⟩ := (fixed_iff p y).mp hf
  exact hfix v hy

end AWZReview.Lang

end

section
/-
In a common eigenbasis the infinitesimal equations are sums with
integer coefficients, one for each nonzero tensor entry. Therefore
their solution space is defined over the prime field.
-/

namespace AWZReview.Tensor
open Function Module Cyclic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p n : ℕ}

def variation (B : Form p K V) (D : End K (Dual K V)) (v : V) :
    MultilinearMap (RingHom.id K) (fun _ : Fin p => Dual K V) K :=
  ∑ i : Fin p, (B v).compLinearMap (M₁ := fun _ => Dual K V)
    (update (fun _ => (1 : End K (Dual K V))) i D)

lemma variation_apply (B : Form p K V) (D : End K (Dual K V)) (v : V)
    (a : Fin p → Dual K V) :
    variation B D v a = ∑ i, B v (slot D a i) := by
  rw [variation,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [MultilinearMap.compLinearMap_apply]
  apply congrArg (B v)
  funext j
  by_cases h : j = i
  · subst j;simp [slot]
  · simp [slot,h]

def weights (K : Type*) [Field K] (S : Set (Fin p → Fin n)) : Submodule K (Vec n K) where
  carrier := {w | ∀ j ∈ S, ∑ i, w (j i) = 0}
  zero_mem' := by intro j _;simp
  add_mem' := by
    intro w z hw hz j hj
    simp only [Pi.add_apply,Finset.sum_add_distrib,hw j hj,hz j hj,add_zero]
  smul_mem' := by
    intro c w hw j hj
    simp only [Pi.smul_apply,← Finset.smul_sum,hw j hj,smul_zero]

def support (B : Form p K V) (e : Basis (Fin n) K (Dual K V)) :
    Set (Fin p → Fin n) := {j | ∃ v, B v (fun i => e (j i)) ≠ 0}

lemma on_entry (B : Form p K V) (D : End K (Dual K V))
    (e : Basis (Fin n) K (Dual K V)) (w : Vec n K)
    (hd : ∀ i, D (e i) = w i • e i) (v : V) (j : Fin p → Fin n) :
    variation B D v (fun i => e (j i)) =
      (∑ i, w (j i)) * B v (fun i => e (j i)) := by
  rw [variation_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slot,hd,MultilinearMap.map_update_smul,update_eq_self,smul_eq_mul,RingHom.id_apply]

theorem weight_test (B : Form p K V) (D : End K (Dual K V))
    (e : Basis (Fin n) K (Dual K V)) (w : Vec n K) (hd : ∀ i, D (e i) = w i • e i) :
    D ∈ space B ↔ w ∈ weights K (support B e) := by
  constructor
  · intro h j hj
    obtain ⟨v,hv⟩ := hj
    have hz := on_entry B D e w hd v j
    rw [variation_apply] at hz
    exact (mul_eq_zero.mp (hz.symm.trans (h v _))).resolve_right hv
  · intro h v a
    have he : variation B D v = 0 := by
      apply Basis.ext_multilinear (ιM := fun _ => Fin n) (fun _ => e)
      intro j
      rw [on_entry B D e w hd]
      by_cases hb : B v (fun i => e (j i)) = 0
      · rw [hb,mul_zero];rfl
      · rw [h j ⟨v,hb⟩,zero_mul];rfl
    change ∑ i, B v (slot D a i) = 0
    rw [← variation_apply,he];rfl

lemma prime_weights [Fact p.Prime] [CharP K p] (S : Set (Fin p → Fin n)) :
    weights K S = Submodule.span K
      {x | x ∈ weights K S ∧ ∃ v, x = Lang.primeVec p v} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (fun _ hx => hx.1))
  apply Lang.prime_span p
  · intro w hw j hj
    have h := congrArg (frobenius K p) (hw j hj)
    rw [map_sum,map_zero] at h
    exact h
  · intro v hv
    exact Submodule.subset_span ⟨hv,v,rfl⟩

end AWZReview.Tensor

end

section
/-
Prime-field rows spanning the full space of diagonal weight equations.
We also exhibit their right inverse, so the coordinate characters they
define generate the entire character group, including in characteristic two.
-/

namespace AWZReview.Tensor
open Module Matrix Cyclic
variable {n b p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [CharP K p]

lemma rows_over_prime (S : Set (Fin p → Fin n)) {b : ℕ}
    (h : finrank K (weights K S) = b) :
    ∃ U : Minors.Rect b n (ZMod p),
      (∀ i, U i ∈ weights (ZMod p) S) ∧ LinearIndependent K
        (fun i => (Lang.primeVec p (U i) : Vec n K)) := by
  classical
  let A := {x | x ∈ weights K S ∧ ∃ v, x = Lang.primeVec p v}
  obtain ⟨t,ht,he,hli⟩ := exists_linearIndependent K A
  have ht' : Submodule.span K (Set.range ((↑) : t → Vec n K)) = weights K S := by
    rw [Subtype.range_coe,he]
    exact (prime_weights S).symm
  have hfin : t.Finite := (Set.finite_range (Lang.primeVec (R := K) (n := n) p)).subset
    (by intro x hx;obtain ⟨v,hv⟩ := (ht hx).2;exact ⟨v,hv.symm⟩)
  let _ := hfin.fintype
  have hc : Fintype.card t = b := by
    rw [← h,← ht',finrank_span_eq_card hli]
  let e := Fintype.equivFinOfCardEq hc
  choose u hu using fun i : Fin b => (ht (e.symm i).property).2
  refine ⟨Matrix.of u,?_,?_⟩
  · intro i j hj
    have hw := (ht (e.symm i).property).1
    rw [hu i] at hw
    apply (ZMod.castHom (m := p) dvd_rfl K).injective
    rw [map_sum,map_zero]
    exact hw j hj
  · have hl := hli.comp e.symm e.symm.injective
    have heq : (fun i => (Lang.primeVec p (Matrix.of u i) : Vec n K)) =
        ((↑) : t → Vec n K) ∘ e.symm := funext fun i => (hu i).symm
    rwa [heq]

lemma rows_right_inverse (U : Minors.Rect b n (ZMod p))
    (hu : LinearIndependent K (fun i => (Lang.primeVec p (U i) : Vec n K))) :
    ∃ Y : Minors.Rect n b (ZMod p), U * Y = 1 := by
  let π := ZMod.castHom (m := p) dvd_rfl K
  have hker : LinearMap.ker Uᵀ.mulVecLin = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro x hx
    have h : Function.Injective ((Uᵀ.map π).mulVec) := Matrix.mulVec_injective_iff.mpr hu
    have hz : Uᵀ.map π *ᵥ (π ∘ x) = 0 := by
      ext i
      rw [← RingHom.map_mulVec,hx]
      exact map_zero _
    rw [← mulVec_zero (Uᵀ.map π)] at hz
    funext i
    apply π.injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun (h hz) i
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  apply_fun LinearMap.toMatrix' at hg
  rw [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,
    LinearMap.toMatrix'_id] at hg
  apply_fun Matrix.transpose at hg
  rw [transpose_mul,transpose_transpose,transpose_one] at hg
  exact ⟨_,hg⟩

end AWZReview.Tensor

end

section
/-
Coordinate ring of the diagonal subgroup μ_p^b. The functions on
it form the group algebra on (Z/p)^b. Testing the universal group
elements avoids replacing the group scheme by its geometric points.
-/

namespace AWZReview.Mu
open Module Matrix Cyclic Minors
abbrev RingOf (K : Type*) [Field K] (p b : ℕ) := AddMonoidAlgebra K (Vec b (ZMod p))
variable {n b p : ℕ} [Fact p.Prime] (K : Type*) [Field K]

def chi (x : Vec b (ZMod p)) : RingOf K p b := AddMonoidAlgebra.of' _ _ x

lemma chi_zero : chi K (0 : Vec b (ZMod p)) = 1 := rfl

lemma chi_add (x y : Vec b (ZMod p)) : chi K (x+y) = chi K x * chi K y :=
  map_mul (AddMonoidAlgebra.of K (Vec b (ZMod p))) (.ofAdd x) (.ofAdd y)

lemma chi_sum {ι : Type*} (s : Finset ι) (x : ι → Vec b (ZMod p)) :
    chi K (∑ i ∈ s, x i) = ∏ i ∈ s, chi K (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,chi_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,chi_add,ih]

lemma chi_nsmul (x : Vec b (ZMod p)) (k : ℕ) : chi K (k • x) = chi K x ^ k := by
  induction k with
  | zero => rw [zero_smul,pow_zero,chi_zero]
  | succ k ih => rw [succ_nsmul,chi_add,ih,pow_succ]

lemma chi_p (x : Vec b (ZMod p)) : (chi K x)^p = 1 := by
  rw [← chi_nsmul]
  have h : p • x = 0 := by
    ext j
    simp [nsmul_eq_mul]
  rw [h,chi_zero]

lemma chi_mul (x : Vec b (ZMod p)) (a : ZMod p) :
    chi K (a • x) = chi K x ^ a.val := by
  rw [← chi_nsmul]
  congr 1
  ext j
  simp [nsmul_eq_mul]

theorem dimension (p b : ℕ) [Fact p.Prime] : finrank K (RingOf K p b) = p^b := by
  let e : Basis (Vec b (ZMod p)) K (RingOf K p b) := AddMonoidAlgebra.basis _ _
  rw [finrank_eq_card_basis e,Fintype.card_fun,ZMod.card,Fintype.card_fin]

variable (U : Rect b n (ZMod p))

lemma support_condition {S : Set (Fin p → Fin n)} (hw : ∀ i, U i ∈ Tensor.weights (ZMod p) S)
    (j : Fin p → Fin n) (hj : j ∈ S) :
    ∏ i, chi K (U.col (j i)) = 1 := by
  rw [← chi_sum K Finset.univ (fun i => U.col (j i))]
  have hz : ∑ i, U.col (j i) = 0 := by
    ext l;rw [Finset.sum_apply];exact hw l j hj
  rw [hz,chi_zero]

lemma image {R : Type*} [CommRing R] [Algebra K R]
    (f : R →ₐ[K] RingOf K p b) (h : ∀ i, chi K (U.col i) ∈ f.range)
    (Y : Rect n b (ZMod p)) (hy : U * Y = 1) : Function.Surjective f := by
  have hchi (v : Vec b (ZMod p)) : chi K v ∈ f.range := by
    have he : U *ᵥ (Y *ᵥ v) = v := by rw [mulVec_mulVec,hy,one_mulVec]
    have hs : U *ᵥ (Y *ᵥ v) = ∑ i, (Y *ᵥ v) i • U.col i := by
      ext i
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [← he,hs,chi_sum]
    apply Subalgebra.prod_mem
    intro i _
    rw [chi_mul]
    exact Subalgebra.pow_mem _ (h i) _
  intro a
  change a ∈ f.range
  induction a using AddMonoidAlgebra.induction_on with
  | of v => exact hchi v
  | add a b ha hb => exact f.range.add_mem ha hb
  | smul r a ha => exact f.range.smul_mem ha r

end AWZReview.Mu

end

end
end

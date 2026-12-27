module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module

section
/-
Length estimate for the first Frobenius kernel, Section 6.
Lift a basis of the cotangent space by Nakayama. Products of these
lifts span the entire local algebra by nilpotence. Each exponent
less than p suffices. No smoothness of the stabilizer is assumed.
-/
open Module IsLocalRing
open scoped Pointwise

namespace AWZReview.Length
variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra K R]
  {b : ℕ} (x : Fin b → R) (p : ℕ)

def mon (e : Fin b → Fin p) : R := ∏ i, (x i)^(e i).val

lemma prod_exp (k : ℕ) (y : R) (hy : y ∈ (Set.range x)^k) :
    ∃ e : Fin b → ℕ, y = ∏ i, x i ^ e i := by
  classical
  induction k generalizing y with
  | zero =>
    rw [pow_zero,Set.mem_one] at hy
    exact ⟨fun _ => 0,by simp [hy]⟩
  | succ k ih =>
    rw [pow_succ,Set.mem_mul] at hy
    obtain ⟨u,hu,_,⟨i,rfl⟩,rfl⟩ := hy
    obtain ⟨e,rfl⟩ := ih u hu
    refine ⟨fun j => e j + if j = i then 1 else 0,?_⟩
    simp only [pow_add,Finset.prod_mul_distrib]
    simp

lemma prod_mon (hx : ∀ i, x i ^ p = 0)
    (k : ℕ) (y : R) (hy : y ∈ (Set.range x)^k) :
    y ∈ Submodule.span K (Set.range (mon x p)) := by
  obtain ⟨e,rfl⟩ := prod_exp x k y hy
  by_cases h : ∀ i, e i < p
  · exact Submodule.subset_span ⟨fun i => ⟨e i,h i⟩,rfl⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz : x i ^ e i = 0 := by
    rw [← Nat.add_sub_of_le hi,pow_add,hx,zero_mul]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
  exact Submodule.zero_mem _

lemma span_powers (k : ℕ) :
    (Ideal.span (Set.range x))^k = Ideal.span ((Set.range x)^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,Ideal.span_one,Ideal.one_eq_top]
  | succ k ih => rw [pow_succ,ih,Ideal.span_mul_span,pow_succ]

lemma descend {I : Ideal R} (hI : I = Ideal.span (Set.range x))
    (hs : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ I)
    (hx : ∀ i, x i ^ p = 0) (k : ℕ) (S : Submodule K R)
    (hS : Submodule.span K (Set.range (mon x p)) ≤ S)
    (hn : ∀ y ∈ I^(k+1), y ∈ S) : ∀ y ∈ I^k, y ∈ S := by
  intro y hy
  rw [hI,span_powers] at hy
  change y ∈ Submodule.span R ((Set.range x)^k) at hy
  suffices h : ∀ r : R, r * y ∈ S by simpa using h 1
  induction hy using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => intro r;rw [mul_add];exact S.add_mem (ha r) (hb r)
  | smul a b _ hb => intro r;rw [smul_eq_mul,← mul_assoc];exact hb _
  | mem u hu =>
    intro r
    obtain ⟨c,hc⟩ := hs r
    have ha : u ∈ I^k := by rw [hI,span_powers];exact Ideal.subset_span hu
    have hz : (r - algebraMap K R c) * u ∈ I^(k+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc ha
    have hv := S.add_mem (hn _ hz) (S.smul_mem c (hS (prod_mon x p hx k u hu)))
    rwa [sub_mul,Algebra.smul_def,sub_add_cancel] at hv

lemma mon_span {I : Ideal R} (hI : I = Ideal.span (Set.range x))
    (hs : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ I)
    (hx : ∀ i, x i ^ p = 0) (hn : IsNilpotent I) :
    Submodule.span K (Set.range (mon x p)) = ⊤ := by
  let S := Submodule.span K (Set.range (mon x p))
  obtain ⟨m,hm⟩ := hn
  have aux : ∀ k : ℕ, (∀ y ∈ I^k, y ∈ S) → S = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro hh
      rw [pow_zero,Ideal.one_eq_top] at hh
      exact top_unique (fun y _ => hh y (Submodule.mem_top))
    | succ k ih =>
      exact fun h => ih (descend x p hI hs hx k S le_rfl h)
  exact aux m (by rw [hm];simp)

end AWZReview.Length

end

section
/-
Augmented form of the length bound. Work directly over the ground
field, for the explicit presentation of the tensor stabilizer.
-/

namespace AWZReview.Length
open Module
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

lemma finite_cot [Module.Finite K R] (I : Ideal R) : Module.Finite K I.Cotangent := by
  have : Module.Finite K I :=
    Module.Finite.of_injective (I.subtype.restrictScalars K) (Submodule.injective_subtype I)
  exact Module.Finite.of_surjective (I.toCotangent.restrictScalars K) (I.toCotangent_surjective)

theorem aug_generators (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    [Module.Finite K R] (I : Ideal R) (hi : I ≤ nilradical R) :
    ∃ x : Fin (finrank K I.Cotangent) → R, (∀ i, x i ∈ I) ∧
      I = Ideal.span (Set.range x) := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite K R
  have : Module.Finite K I.Cotangent := finite_cot I
  let e := finBasis K I.Cotangent
  choose y hy using fun i => I.toCotangent_surjective (e i)
  let J := Ideal.span (Set.range (I.subtype ∘ y))
  have hji : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (y j).property
  have him : ∀ z : I.Cotangent, ∃ w : I, w.val ∈ J ∧ I.toCotangent w = z := by
    intro z
    let w : I := ∑ i, (e.repr z i) • y i
    refine ⟨w,?_,?_⟩
    · change I.subtype w ∈ J
      unfold w
      rw [map_sum]
      apply Ideal.sum_mem
      intro j _
      rw [LinearMap.map_smul_of_tower,Algebra.smul_def]
      exact J.mul_mem_left _ (Ideal.subset_span ⟨j,rfl⟩)
    · unfold w
      rw [map_sum]
      simp only [LinearMap.map_smul_of_tower,hy,e.sum_repr]
  refine ⟨I.subtype ∘ y,fun i => (y i).property,le_antisymm ?_ hji⟩
  have hij : I ≤ (⊥ : Ideal R).jacobson := hi.trans Ideal.radical_le_jacobson
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian I)
      (by rw [← Ideal.jacobson_bot]; exact hij : I ≤ _)
  intro z hz
  obtain ⟨w,hw,he⟩ := him (I.toCotangent ⟨z,hz⟩)
  have he' : z - w.val ∈ I^2 := I.toCotangent_eq.mp he.symm
  rw [pow_two,← smul_eq_mul] at he'
  exact Submodule.mem_sup.mpr ⟨w.val,hw,z - w.val,he',add_sub_cancel _ _⟩

theorem augmented [Module.Finite K R] (I : Ideal R) (p : ℕ)
    (hs : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ I) (hp : ∀ r ∈ I, r^p = 0) :
    finrank K R ≤ p ^ finrank K I.Cotangent := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite K R
  have hi : I ≤ nilradical R := fun x hx => ⟨p,hp x hx⟩
  obtain ⟨x,hx,he⟩ := aug_generators K I hi
  have hn := (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian I)).mpr hi
  have ht := mon_span x p he hs (fun i => hp _ (hx i)) hn
  have h := finrank_range_le_card (R := K) (mon x p)
  change finrank K (Submodule.span K (Set.range (mon x p))) ≤ _ at h
  rw [ht,finrank_top,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end AWZReview.Length

end

section
/-
First variations at a K-valued point. Every linear functional on
I/I² gives a derivation with values at the point, and is determined
by its values on generators.
-/

namespace AWZReview.Differential
open Module
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] (ε : R →ₐ[K] K)
abbrev I := RingHom.ker ε

def center : R →ₗ[K] (I ε) where
  toFun r := ⟨r - algebraMap K R (ε r),by
    rw [RingHom.mem_ker,map_sub,AlgHom.commutes];simp⟩
  map_add' x y := by
    apply Subtype.ext
    change x+y - algebraMap K R (ε (x+y)) =
      (x - algebraMap K R (ε x)) + (y - algebraMap K R (ε y))
    rw [map_add,map_add,add_sub_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    change c • x - algebraMap K R (ε (c • x)) = c • (x - algebraMap K R (ε x))
    rw [smul_sub,map_smul,smul_eq_mul,map_mul,Algebra.smul_def c (algebraMap _ _ _)]

def linearPart : R →ₗ[K] (I ε).Cotangent :=
  ((I ε).toCotangent.restrictScalars K).comp (center ε)

lemma surj : Function.Surjective (linearPart ε) := by
  intro x
  obtain ⟨a,rfl⟩ := (I ε).toCotangent_surjective x
  have he : ε a.val = 0 := a.property
  have e : center ε a.val = a := by
    apply Subtype.ext
    change a.val - algebraMap K R (ε a.val) = a.val
    rw [he,map_zero,sub_zero]
  exact ⟨a.val,by change (I ε).toCotangent (center ε a.val) = _; rw [e]⟩

lemma constant (c : K) : linearPart ε (algebraMap K R c) = 0 := by
  have h : center ε (algebraMap K R c) = 0 := by
    apply Subtype.ext
    change algebraMap K R c - algebraMap K R (ε (algebraMap K R c)) = 0
    rw [AlgHom.commutes];simp
  change (I ε).toCotangent (center ε _) = 0
  rw [h,map_zero]

lemma product (x y : R) :
    linearPart ε (x*y) = ε x • linearPart ε y + ε y • linearPart ε x := by
  change (I ε).toCotangent (center ε (x*y)) =
    ε x • (I ε).toCotangent (center ε y) + ε y • (I ε).toCotangent (center ε x)
  rw [← (I ε).toCotangent.map_smul_of_tower,← (I ε).toCotangent.map_smul_of_tower,← map_add,
    Ideal.toCotangent_eq,pow_two]
  convert Ideal.mul_mem_mul (center ε x).property (center ε y).property using 1
  change x*y - algebraMap K R (ε (x*y)) -
    (ε x • (y - algebraMap K R (ε y)) + ε y • (x - algebraMap K R (ε x))) =
    (x - algebraMap K R (ε x)) * (y - algebraMap K R (ε y))
  rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
  ring

def tangent : Dual K (I ε).Cotangent →ₗ[K] Dual K R := (linearPart ε).dualMap
variable (l : Dual K (I ε).Cotangent)

lemma tangent_const (c : K) : tangent ε l (algebraMap K R c) = 0 := by
  change l (linearPart ε _) = 0
  rw [constant,map_zero]

lemma tangent_mul (x y : R) : tangent ε l (x*y) =
    ε x * tangent ε l y + ε y * tangent ε l x := by
  change l (linearPart ε (x*y)) = _
  rw [product,map_add,map_smul,map_smul]
  rfl

lemma tangent_prod {α : Type*} [DecidableEq α] (s : Finset α) (x : α → R) :
    tangent ε l (∏ i ∈ s, x i) =
      ∑ i ∈ s, tangent ε l (x i) * ∏ j ∈ s.erase i, ε (x j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,Finset.sum_empty,map_one] using tangent_const ε l 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,tangent_mul,ih,map_prod,Finset.sum_insert hi,
      Finset.erase_insert hi,add_comm,mul_comm _ (tangent ε l (x i)),Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne.symm,Finset.prod_insert (by simp [hi]),mul_left_comm]

end AWZReview.Differential

end

end
end

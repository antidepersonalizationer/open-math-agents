module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Stabilizers.Weights
public import Stabilizers.Algebras

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module

section
/-
An affine presentation of the first Frobenius kernel for a tensor.
For g acting on the dual coordinates, g^[p] is the identity (entrywise),
and the tensor output must be invariant. The determinant is automatically
invertible. We work with all test algebras, including rings with nilpotents.
-/

namespace AWZReview.First
open Matrix Cyclic
variable {p n : ℕ} {K R T ι : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing T] [Algebra K T]

abbrev ArrayOf (p n : ℕ) (ι K : Type*) := ι → (Fin p → Fin n) → K
abbrev Poly (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n × Fin n) K

def trans (a : (Fin p → Fin n) → K) (g : Mat n R) (j : Fin p → Fin n) : R :=
  ∑ u, algebraMap K R (a u) * ∏ i, g (u i) (j i)

def fixes (a : ArrayOf p n ι K) (g : Mat n R) : Prop :=
  (∀ i j, (g i j)^p = (1 : Mat n R) i j) ∧
    ∀ v j, trans (a v) g j = algebraMap K R (a v j)

lemma change (a : (Fin p → Fin n) → K) (g : Mat n R) (j : Fin p → Fin n)
    (f : R →ₐ[K] T) : f (trans a g j) = trans a (g.map f) j := by
  simp only [trans,map_sum,map_mul,map_prod,AlgHom.commutes,map_apply]

lemma diagonal (a : (Fin p → Fin n) → K) (t : Fin n → R) (j : Fin p → Fin n) :
    trans a (Matrix.diagonal t) j = algebraMap K R (a j) * ∏ i, t (j i) := by
  rw [trans,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro u _ hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    rw [Finset.prod_eq_zero (f := fun l => Matrix.diagonal t (u l) (j l))
      (Finset.mem_univ i) (diagonal_apply_ne t hi),mul_zero]

lemma identity (hp : 0 < p) (a : ArrayOf p n ι K) : fixes a (1 : Mat n K) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j;simp
    · simp [h,zero_pow hp.ne']
  · intro v j
    have he : (1 : Mat n K) = Matrix.diagonal (fun _ => (1 : K)) := rfl
    rw [he,diagonal]
    simp

def X (K : Type*) [Field K] (n : ℕ) : Mat n (Poly n K) :=
  Matrix.of fun i j => MvPolynomial.X (i,j)

def rel (a : ArrayOf p n ι K) : Ideal (Poly n K) :=
  Ideal.span ({f | ∃ i j, f = (X K n i j)^p - (1 : Mat n (Poly n K)) i j} ∪
    {f | ∃ v j, f = trans (a v) (X K n) j - algebraMap K (Poly n K) (a v j)})

abbrev Coord (a : ArrayOf p n ι K) := Poly n K ⧸ rel a
abbrev proj (a : ArrayOf p n ι K) := Ideal.Quotient.mkₐ K (rel a)
def universal (a : ArrayOf p n ι K) : Mat n (Coord a) := (X K n).map (proj a)

lemma criterion (a : ArrayOf p n ι K) (f : Poly n K →ₐ[K] R) :
    (∀ y ∈ rel a, f y = 0) ↔ fixes a ((X K n).map f) := by
  have e (i j) : f ((1 : Mat n (Poly n K)) i j) = (1 : Mat n R) i j := by
    simp only [Matrix.one_apply]; split <;> simp
  constructor
  · intro h
    constructor
    · intro i j
      have hm := h _ (Ideal.subset_span (Or.inl ⟨i,j,rfl⟩))
      rw [map_sub,map_pow,e,sub_eq_zero] at hm
      exact hm
    · intro v j
      have hm := h _ (Ideal.subset_span (Or.inr ⟨v,j,rfl⟩))
      rw [map_sub,change,AlgHom.commutes,sub_eq_zero] at hm
      exact hm
  · intro h
    change rel a ≤ RingHom.ker f
    apply Ideal.span_le.mpr
    intro y hy
    rw [SetLike.mem_coe,RingHom.mem_ker]
    rcases hy with ⟨i,j,rfl⟩|⟨v,j,rfl⟩
    · rw [map_sub,map_pow,e,sub_eq_zero]
      exact h.1 i j
    · rw [map_sub,change,AlgHom.commutes,sub_eq_zero]
      exact h.2 v j

theorem universal_fixes (a : ArrayOf p n ι K) : fixes a (universal a) :=
  (criterion a (proj a)).mp fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mpr hy

theorem specialize (a : ArrayOf p n ι K) (g : Mat n R) (hg : fixes a g) :
    ∃ f : Coord a →ₐ[K] R, (universal a).map f = g := by
  let h : Poly n K →ₐ[K] R := MvPolynomial.aeval (fun t => g t.1 t.2)
  have he : (X K n).map h = g := by
    ext i j
    exact MvPolynomial.aeval_X _ (i,j)
  have hr := (criterion a h).mpr (he.symm ▸ hg)
  refine ⟨Ideal.Quotient.liftₐ (rel a) h hr,?_⟩
  ext i j
  exact congrArg (fun M => M i j) he

lemma generate (a : ArrayOf p n ι K) (P : Coord a → Prop)
    (hc : ∀ c : K, P (algebraMap K _ c)) (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ x i j, P x → P (x * universal a i j)) : ∀ r, P r := by
  intro r
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rel a) r
  induction q using MvPolynomial.induction_on with
  | C c =>
    change P (proj a (algebraMap K _ c))
    rw [AlgHom.commutes];exact hc c
  | add x y hx hy => rw [map_add];exact ha _ _ hx hy
  | mul_X x t hx => rw [map_mul];exact hm _ t.1 t.2 hx

end AWZReview.First

end

section
/-
The equations cut out a finite augmented algebra. Frobenius on every
element agrees with the p-th power of its scalar value at the identity.
The linear part of the generators detects all tangent functionals.
-/

namespace AWZReview.First
open Matrix Cyclic Module Differential
variable {p n : ℕ} {K ι : Type*} [Field K] (a : ArrayOf p n ι K)
    (ε : Coord a →ₐ[K] K) (hε : (universal a).map ε = 1)

lemma detects (l : Dual K (I ε).Cotangent)
    (h : ∀ i j, tangent ε l (universal a i j) = 0) : l = 0 := by
  have hz : ∀ x, tangent ε l x = 0 := by
    apply generate a (fun x => tangent ε l x = 0)
    · exact tangent_const ε l
    · intro x y hx hy;rw [map_add,hx,hy,zero_add]
    · intro x i j hx;rw [tangent_mul,h,hx,mul_zero,mul_zero,add_zero]
  ext y
  obtain ⟨r,rfl⟩ := surj ε y
  exact hz r

variable [Fact p.Prime] [CharP K p]

include hε in
lemma frob_point (x : Coord a) :
    x^p = algebraMap K (Coord a) ((ε x)^p) := by
  have : Nontrivial (Coord a) := ε.toRingHom.domain_nontrivial
  have : CharP (Coord a) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (Coord a)) p (Fact.out : p.Prime).ne_zero
  apply generate a (fun x => x^p = algebraMap K (Coord a) ((ε x)^p))
  · intro c
    rw [AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,map_pow]
  · intro u v hu hv
    rw [add_pow_char,hu,hv,map_add,add_pow_char,map_add]
  · intro u i j hu
    have he : ε (universal a i j) = (1 : Mat n K) i j := congrArg (fun M => M i j) hε
    rw [mul_pow,hu,(universal_fixes a).1,map_mul,mul_pow,map_mul,he]
    by_cases hz : i = j
    · subst j;simp
    · simp [hz,zero_pow (Fact.out : p.Prime).ne_zero]

include hε in
theorem finite_coord : Module.Finite K (Coord a) := by
  have : Algebra.IsIntegral K (Coord a) := by
    constructor
    intro x
    apply IsIntegral.of_pow (Fact.out : p.Prime).pos
    rw [frob_point a ε hε]
    exact isIntegral_algebraMap
  have : Algebra.FiniteType K (Coord a) := Algebra.FiniteType.of_surjective
    (proj a) (Ideal.Quotient.mkₐ_surjective K _)
  exact Algebra.IsIntegral.finite

include hε in
theorem upper : finrank K (Coord a) ≤ p ^ finrank K (I ε).Cotangent := by
  have := finite_coord a ε hε
  apply Length.augmented
  · exact fun x => ⟨ε x,(center ε x).property⟩
  · intro x hx
    change ε x = 0 at hx
    rw [frob_point a ε hε,hx,zero_pow (Fact.out : p.Prime).ne_zero,map_zero]

end AWZReview.First

end

section
/-
Differentiate the affine tensor equations. At the identity all but
one slot contribute Kronecker deltas, so only one index can vary.
-/

namespace AWZReview.First
open Matrix Cyclic Module Differential Function
variable {p n : ℕ} {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]

def lin (a : (Fin p → Fin n) → K) (D : Mat n K) (j : Fin p → Fin n) : K :=
  ∑ i, ∑ u, a (update j i u) * D u (j i)

lemma isolate (a : (Fin p → Fin n) → K) (D : Mat n K)
    (j : Fin p → Fin n) (i : Fin p) :
    (∑ u : Fin p → Fin n, a u * (D (u i) (j i) *
        ∏ l ∈ Finset.univ.erase i, (1 : Mat n K) (u l) (j l))) =
      ∑ k, a (update j i k) * D k (j i) := by
  classical
  let s := Finset.univ.image (fun k => update j i k)
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · have inj : Function.Injective (fun k => update j i k) := by
      intro x y he
      simpa using congrFun he i
    unfold s
    rw [Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro k _
    rw [update_self,Finset.prod_eq_one,mul_one]
    intro l hl
    rw [update_of_ne (Finset.mem_erase.mp hl).1,one_apply_eq]
  · intro u _ hu
    have ne : ∃ l, l ≠ i ∧ u l ≠ j l := by
      by_contra! h
      apply hu
      apply Finset.mem_image.mpr
      refine ⟨u i,Finset.mem_univ _,?_⟩
      funext l
      by_cases e : l = i
      · subst l;rw [update_self]
      · rw [update_of_ne e,h l e]
    obtain ⟨l,hl,hne⟩ := ne
    rw [Finset.prod_eq_zero (f := fun k => (1 : Mat n K) (u k) (j k))
      (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩) (one_apply_ne hne),mul_zero,mul_zero]

def variationMatrix (g : Mat n R) (ε : R →ₐ[K] K) (l : Dual K (I ε).Cotangent) :
    Mat n K := g.map (tangent ε l)

lemma differentiated (a : (Fin p → Fin n) → K) (j : Fin p → Fin n)
    (g : Mat n R) (ε : R →ₐ[K] K) (hε : g.map ε = 1) (l : Dual K (I ε).Cotangent) :
    tangent ε l (trans a g j) = lin a (variationMatrix g ε l) j := by
  have he (x y) : ε (g x y) = (1 : Mat n K) x y := congrArg (fun M => M x y) hε
  rw [trans,map_sum]
  simp only [tangent_mul,tangent_const,AlgHom.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,mul_zero,add_zero,tangent_prod,he,Finset.mul_sum]
  rw [Finset.sum_comm,lin]
  apply Finset.sum_congr rfl
  intro i _
  exact isolate a (variationMatrix g ε l) j i

theorem tangent_equation (a : ArrayOf p n ι K) (g : Mat n R) (hg : fixes a g)
    (ε : R →ₐ[K] K) (hε : g.map ε = 1) (l : Dual K (I ε).Cotangent)
    (v : ι) (j : Fin p → Fin n) : lin (a v) (variationMatrix g ε l) j = 0 := by
  rw [← differentiated _ _ _ _ hε,hg.2,tangent_const]

end AWZReview.First

end

section
/-
The linearized coordinate equations coincide with the Lie algebra
tested by the diagonal tensor identity. In a simultaneous eigenbasis
they have no off-diagonal solutions.
-/

namespace AWZReview.First
open Module Matrix Function Cyclic Tensor
variable {n p : ℕ} {V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form p K V) (e : Basis (Fin n) K (Dual K V))

def entries : ArrayOf p n V K := fun v j => B v (fun i => e (j i))

def endOf (D : Mat n K) : End K (Dual K V) :=
  e.constr K (fun j => ∑ i, D i j • e i)

lemma endOf_basis (D : Mat n K) (j : Fin n) :
    endOf e D (e j) = ∑ i, D i j • e i := e.constr_basis _ _ _

lemma entry_linear (v : V) (j : Fin p → Fin n) (D : Mat n K) :
    variation B (endOf e D) v (fun i => e (j i)) = lin (entries B e v) D j := by
  rw [variation_apply,lin]
  apply Finset.sum_congr rfl
  intro i _
  rw [slot,endOf_basis,MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [MultilinearMap.map_update_smul,smul_eq_mul,mul_comm,entries]
  congr 1
  apply congrArg (B v)
  funext l
  by_cases hl : l = i
  · subst l;simp
  · simp [hl]

lemma of_equations (D : Mat n K) (h : ∀ v j, lin (entries B e v) D j = 0) :
    endOf e D ∈ space B := by
  intro v a
  have he : variation B (endOf e D) v = 0 := by
    apply Basis.ext_multilinear (ιM := fun _ => Fin n) (fun _ => e)
    intro j
    rw [entry_linear,h];rfl
  change ∑ i, B v (slot (endOf e D) a i) = 0
  rw [← variation_apply,he];rfl

def common : Prop := ∀ D ∈ space B, ∃ w : Fin n → K, ∀ i, D (e i) = w i • e i

lemma diagonal_solution (hc : common B e) (D : Mat n K)
    (h : ∀ v j, lin (entries B e v) D j = 0) :
    (fun i => D i i) ∈ weights K (support B e) ∧
      D = Matrix.diagonal (fun i => D i i) := by
  have hx := of_equations B e D h
  obtain ⟨w,hw⟩ := hc _ hx
  have hw' := (weight_test B _ e w hw).mp hx
  have he : D = Matrix.diagonal w := by
    ext i j
    have eq := hw j
    rw [endOf_basis] at eq
    apply_fun e.repr at eq
    have ht := DFunLike.congr_fun eq i
    simp only [map_sum,map_smul,Basis.repr_self,
      Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul] at ht
    by_cases hi : i = j
    · subst i;simpa [Finsupp.single_apply] using ht
    · simpa [Finsupp.single_apply,diagonal_apply_ne w hi,hi,Ne.symm hi] using ht
  rw [he]
  simpa only [diagonal_apply_eq,and_true] using hw'

end AWZReview.First

end

section
/-
The local length is at most p raised to the dimension of the space
of diagonal weights. All ring and tangent identities here refer to
the quotient by the actual Frobenius and tensor equations.
-/

namespace AWZReview.First
open Module Matrix Cyclic Tensor Differential
variable {n p : ℕ} {V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form p K V) (e : Basis (Fin n) K (Dual K V))
    (hc : common B e)

def diagMap {R : Type*} [CommRing R] [Algebra K R] (g : Mat n R) (ε : R →ₐ[K] K) :
    Dual K (I ε).Cotangent →ₗ[K] Vec n K where
  toFun l i := tangent ε l (g i i)
  map_add' l l' := by ext;rw [map_add,LinearMap.add_apply];rfl
  map_smul' r l := by ext;rw [map_smul,LinearMap.smul_apply];rfl

include hc in
lemma tangent_bound (ε : Coord (entries B e) →ₐ[K] K)
    (hε : (universal (entries B e)).map ε = 1) :
    finrank K (I ε).Cotangent ≤ finrank K (weights K (support B e)) := by
  let a := entries B e
  let g := universal a
  let W := weights K (support B e)
  have h (l : Dual K (I ε).Cotangent) :
      diagMap g ε l ∈ W ∧ variationMatrix g ε l = Matrix.diagonal (diagMap g ε l) :=
    diagonal_solution B e hc _ (tangent_equation a g (universal_fixes a) ε hε l)
  let F := (diagMap g ε).codRestrict W (fun l => (h l).1)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro l hl
    have hz : diagMap g ε l = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hl)
    have he := (h l).2
    rw [hz] at he
    have hzero : variationMatrix g ε l = 0 := he.trans (by ext i j;simp [Matrix.diagonal_apply])
    apply detects a ε l
    intro i j
    exact congrArg (fun M => M i j) hzero
  have he := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using he

variable [Fact p.Prime] [CharP K p]

include hc in
theorem upper_weights :
    Module.Finite K (Coord (entries B e)) ∧
    finrank K (Coord (entries B e)) ≤ p ^ finrank K (weights K (support B e)) := by
  obtain ⟨ε,hε⟩ := specialize (entries B e) _ (identity (Fact.out : p.Prime).pos _)
  refine ⟨finite_coord _ ε hε,(upper _ ε hε).trans ?_⟩
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (tangent_bound B e hc ε hε)

end AWZReview.First

end

section
/-
The first stabilizer kernel, as an affine scheme with its universal
matrix. In the resulting group algebra the entries of the universal
matrix are diagonal characters. This includes the nonreduced structure.
-/

namespace AWZReview.First
open Module Matrix Cyclic Tensor Mu
variable {b n p : ℕ} [Fact p.Prime] {V K : Type*} [Field K] [CharP K p]
    [AddCommGroup V] [Module K V] (B : Form p K V) (e : Basis (Fin n) K (Dual K V))

omit [CharP K p] in
lemma diagonal_test (U : Minors.Rect b n (ZMod p))
    (hw : ∀ i, U i ∈ weights (ZMod p) (support B e)) :
    fixes (entries B e) (Matrix.diagonal (fun i => chi K (U.col i))) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j;rw [diagonal_apply_eq,one_apply_eq,chi_p]
    · rw [one_apply_ne h,diagonal_apply_ne _ h,zero_pow (Fact.out : p.Prime).ne_zero]
  · intro v j
    rw [diagonal]
    by_cases h : entries B e v j = 0
    · rw [h,map_zero,zero_mul]
    · rw [support_condition K U hw j ⟨v,h⟩,mul_one]

lemma iso_of_basis (hc : common B e) (hb : finrank K (weights K (support B e)) = b) :
    ∃ (U : Minors.Rect b n (ZMod p)) (f : Coord (entries B e) ≃ₐ[K] RingOf K p b),
      (universal (entries B e)).map f =
        Matrix.diagonal (fun i => chi K (U.col i)) := by
  obtain ⟨U,hw,hu⟩ := rows_over_prime K _ hb
  obtain ⟨Y,hy⟩ := rows_right_inverse K U hu
  obtain ⟨f,hf⟩ := specialize _ _ (diagonal_test B e U hw)
  have hs : Function.Surjective f := by
    apply Mu.image K U f _ Y hy
    intro i
    exact ⟨universal (entries B e) i i,
      (congrArg (fun M => M i i) hf).trans (diagonal_apply_eq _ _)⟩
  obtain ⟨hfin,hupper⟩ := upper_weights B e hc
  have := hfin
  have : Module.Finite K (RingOf K p b) :=
    Module.Finite.of_basis (AddMonoidAlgebra.basis _ _ : Basis (Vec b (ZMod p)) K (RingOf K p b))
  have hle := LinearMap.finrank_range_le f.toLinearMap
  have hr : LinearMap.range f.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  rw [hr,finrank_top] at hle
  have he : finrank K (Coord (entries B e)) = finrank K (RingOf K p b) := by
    apply le_antisymm _ hle
    rw [hb] at hupper
    rwa [Mu.dimension]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) he).mpr hs
  exact ⟨U,AlgEquiv.ofBijective f ⟨hi,hs⟩,hf⟩

/-- For every tensor with the given diagonal identity the first kernel
has a character basis. Simplicity is unnecessary. -/
theorem first_kernel [IsAlgClosed K] [FiniteDimensional K V] (hd : Diagonal B) :
    let n := finrank K (Dual K V)
    ∃ (e : Basis (Fin n) K (Dual K V)) (b : ℕ)
      (U : Minors.Rect b n (ZMod p))
      (f : Coord (entries B e) ≃ₐ[K] RingOf K p b),
      finrank K (weights K (support B e)) = b ∧
      (universal (entries B e)).map f =
        Matrix.diagonal (fun i => chi K (U.col i)) := by
  obtain ⟨e,hc⟩ := simultaneous hd
  obtain ⟨U,f,h⟩ := iso_of_basis B e hc rfl
  exact ⟨e,_,U,f,rfl,h⟩

end AWZReview.First

end

section
/-
Rigidity for families of characters of a diagonalizable group.
All computations are over a possibly nonreduced connected base R.
The two maps out of R[M] for the two projections from D(M) × D(M)
and the multiplication map use R[M × M] explicitly.
-/

namespace AWZReview.Characters
open AddMonoidAlgebra PrimeSpectrum
variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]

lemma connected [PreconnectedSpace (PrimeSpectrum R)] (x : R) (h : IsIdempotentElem x)
    (hn : x ≠ 0) : x = 1 := by
  let C := isIdempotentElemEquivClopens (R := R)
  let a : {e : R // IsIdempotentElem e} := ⟨x,h⟩
  have he : C a ≠ ⊥ := by
    intro hc
    have ha := C.symm_apply_apply a
    rw [hc] at ha
    unfold C at ha
    rw [isIdempotentElemEquivClopens_symm_bot] at ha
    exact hn (congrArg Subtype.val ha.symm)
  have hn' : (C a : Set (PrimeSpectrum R)).Nonempty := by
    exact Set.ne_empty_iff_nonempty.mp (fun h => he (SetLike.ext' h))
  have ht : C a = ⊤ := SetLike.ext' ((C a).isClopen.eq_univ hn')
  have ha := C.symm_apply_apply a
  rw [ht] at ha
  unfold C at ha
  rw [isIdempotentElemEquivClopens_symm_top] at ha
  exact congrArg Subtype.val ha.symm

def dup : M →+ M × M := AddMonoidHom.id M |>.prod (AddMonoidHom.id M)
def inl : M →+ M × M := (AddMonoidHom.id M).prod 0
def inr : M →+ M × M := (0 : M →+ M).prod (AddMonoidHom.id M)

def push (f : M →+ N) : AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R N :=
  mapDomainAlgHom R R f

lemma push_one (f : M →+ N) (m : M) :
    push f (single m (1:R)) = single (f m) 1 := by
  exact mapDomain_single

lemma coef_add (u v : AddMonoidAlgebra R M) (i : M) : (u+v).coeff i = u.coeff i + v.coeff i := rfl
lemma coef_smul (c : R) (u : AddMonoidAlgebra R M) (i : M) : (c • u).coeff i = c * u.coeff i := rfl

lemma duplicate (u : AddMonoidAlgebra R M) (i j : M) [DecidableEq M] :
    (push dup u).coeff (i,j) = if i=j then u.coeff i else 0 := by
  induction u using AddMonoidAlgebra.induction_on with
  | of m =>
    change (push dup (single m 1 : AddMonoidAlgebra R M)).coeff (i,j) = _
    rw [push_one]
    by_cases h : i = j
    · subst j;simp [dup,Finsupp.single_apply]
    · simp [dup,Finsupp.single_apply,h]
      exact fun hi hj => (h (hi.symm.trans hj)).elim
  | add u v hu hv =>
    rw [map_add,coef_add,hu,hv,coef_add]
    split <;> simp
  | smul r u hu =>
    rw [map_smul,coef_smul,hu,coef_smul]
    split <;> simp

lemma external (u v : AddMonoidAlgebra R M) (i j : M) :
    (push inl u * push inr v).coeff (i,j) = u.coeff i * v.coeff j := by
  classical
  induction u using AddMonoidAlgebra.induction_on with
  | of m =>
    induction v using AddMonoidAlgebra.induction_on with
    | of n =>
      change (push inl (single m (1:R)) * push inr (single n (1:R))).coeff (i,j) =
        (single m (1:R)).coeff i * (single n (1:R)).coeff j
      rw [push_one,push_one,single_mul_single]
      simp only [inl,inr,AddMonoidHom.prod_apply,AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply,Prod.mk_add_mk,add_zero,zero_add,one_mul,
        AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    | add u v hu hv => rw [map_add,mul_add,coef_add,hu,hv,coef_add,mul_add]
    | smul r u hu => rw [map_smul,mul_smul_comm,coef_smul,hu,coef_smul,mul_left_comm]
  | add u v hu hv => rw [map_add,add_mul,coef_add,hu,hv,coef_add,add_mul]
  | smul r u hu => rw [map_smul,smul_mul_assoc,coef_smul,hu,coef_smul,mul_assoc]

theorem rigid [PreconnectedSpace (PrimeSpectrum R)] (u : AddMonoidAlgebra R M)
    (h : push dup u = push inl u * push inr u) (m : M) (hm : u.coeff m ≠ 0) :
    u = single m 1 := by
  classical
  have hcoeff (i j : M) : (if i=j then u.coeff i else 0) = u.coeff i * u.coeff j := by
    rw [← duplicate,h,external]
  have hm1 : u.coeff m = 1 := connected _ (by
    change u.coeff m * u.coeff m = u.coeff m
    simpa using (hcoeff m m).symm) hm
  ext j
  
  by_cases he : m = j
  · subst j;simp [hm1]
  · simpa [he,hm1,Finsupp.single_apply] using (hcoeff m j).symm

/-- In a connected family of group morphisms D(M) → D(N), agreeing
with the character homomorphism a on one fibre forces equality on
the whole base. Only one coefficient per generator needs testing. -/
theorem family [PreconnectedSpace (PrimeSpectrum R)]
    (f : AddMonoidAlgebra R N →ₐ[R] AddMonoidAlgebra R M)
    (hg : ∀ n : N, push dup (f (single n 1)) =
      push inl (f (single n 1)) * push inr (f (single n 1)))
    {K : Type*} [Field K] (ε : R →+* K) (a : N →+ M)
    (he : ∀ n : N, ε ((f (single n 1)).coeff (a n)) = 1) : f = push a := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  rw [push_one]
  apply rigid _ (hg n)
  intro h
  have e := he n
  rw [h,map_zero] at e
  exact zero_ne_one e
  exact Subsingleton.elim _ _

end AWZReview.Characters

end

end
end

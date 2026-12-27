module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Pi

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module

section
/-
The successive-kernel step in the logarithmic differential argument.
No linear algebra is needed for this step. It holds for maps of pointed sets.
-/

namespace AWZReview.Logarithm
open Function
universe u v w

theorem last_nonzero {X : Type u} [Zero X] (f : X → X) {n : ℕ} {x : X}
    (hx : x ≠ 0) (hn : f^[n] x = 0) :
    ∃ k, k < n ∧ f^[k] x ≠ 0 ∧ f (f^[k] x) = 0 := by
  induction n with
  | zero => exact (hx hn).elim
  | succ n ih =>
    by_cases h : f^[n] x = 0
    · obtain ⟨k,hk,h1,h2⟩ := ih h
      exact ⟨k,Nat.lt_succ_of_lt hk,h1,h2⟩
    · exact ⟨n,Nat.lt_succ_self n,h,by rwa [← iterate_succ_apply' f n x]⟩

end AWZReview.Logarithm

end

section
/-
Tests of the diagonal tensor identity, Section 6.2.
No division by p or averaging over the p slots is used.
-/

namespace AWZReview.Tensor
open Function Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {p : ℕ}

abbrev Form (p : ℕ) (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  V → MultilinearMap (RingHom.id K) (fun _ : Fin p => Dual K V) K

def Diagonal (B : Form p K V) : Prop := ∀ v a, B v (fun _ => a) = (a v)^p

def DualFix (B : Form p K V) (D : Module.End K (Dual K V)) : Prop :=
  ∀ v (a : Fin p → Dual K V),
    ∑ i : Fin p, B v (update a i (D (a i))) = 0

lemma dual_kernel (hp : 0 < p) {B : Form p K V} (diag : Diagonal B)
    {D : Module.End K (Dual K V)} (fix : DualFix B D)
    (b : Dual K V) (hb : D (D b) = 0) : D b = 0 := by
  let a := D b
  let j : Fin p := ⟨0,hp⟩
  let t : Fin p → Dual K V := update (fun _ => a) j b
  ext v
  have h := fix v t
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · have eq : update t j (D (t j)) = fun _ => a := by
      funext i
      by_cases e : i = j
      · subst i
        simp [t,a]
      · simp [t,e]
    rw [eq,diag] at h
    change a v = 0
    by_contra hn
    exact pow_ne_zero p hn h
  · intro i _ hi
    have killed : D (t i) = 0 := by
      unfold t
      rw [update_of_ne hi]
      exact hb
    rw [killed,MultilinearMap.map_update_zero]

def Infinitesimal (B : Form p K V) (D : Module.End K V) : Prop :=
  DualFix B D.dualMap

lemma kernel_range (hp : 0 < p) {B : Form p K V} (diag : Diagonal B)
    {D : Module.End K V} (fix : Infinitesimal B D)
    (b : Dual K V) (hb : D.dualMap (D.dualMap b) = 0) : D.dualMap b = 0 :=
  dual_kernel hp diag fix b hb

lemma dual_iterate (D : Module.End K V) (n : ℕ) (b : Dual K V) (v : V) :
    ((D.dualMap)^[n] b) v = b (D^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (D.dualMap),LinearMap.dualMap_apply,ih,iterate_succ_apply D]

/-- There is no nonzero nilpotent in the infinitesimal stabilizer. -/
theorem no_nilpotent (hp : 0 < p) {B : Form p K V} (diag : Diagonal B)
    {D : Module.End K V} (fix : Infinitesimal B D) (nil : IsNilpotent D) : D = 0 := by
  obtain ⟨n,hn⟩ := nil
  have all : ∀ b : Dual K V, D.dualMap b = 0 := by
    intro b
    by_contra hne
    have hnil : (D.dualMap)^[n] (D.dualMap b) = 0 := by
      ext v
      rw [dual_iterate,← pow_apply_eq_iterate,hn]
      simp
    obtain ⟨k,_,hnz,hz⟩ := Logarithm.last_nonzero D.dualMap hne hnil
    rw [← iterate_succ_apply,iterate_succ_apply'] at hnz hz
    exact hnz (kernel_range hp diag fix _ hz)
  ext v
  apply (Module.forall_dual_apply_eq_zero_iff K (D v)).mp
  intro b
  rw [← LinearMap.dualMap_apply,all]
  rfl

/-- Vanishing of the one-slot variation kills the tangent map to the
Grassmannian by testing the other slots on the pullback of b. -/
theorem tangent_zero {Q : Type w} [AddCommGroup Q] [Module K Q]
    {B : Form p K V} (diag : Diagonal B)
    (A : V →ₗ[K] Q)
    (projected : ∀ v (b : Dual K Q), B v (fun _ => A.dualMap b) = 0) : A = 0 := by
  ext v
  apply (Module.forall_dual_apply_eq_zero_iff K (A v)).mp
  intro b
  have h := projected v b
  rw [diag,LinearMap.dualMap_apply] at h
  by_contra hn
  exact pow_ne_zero p hn h

end AWZReview.Tensor

end

section
/-
A shorter semisimplicity proof for the stabilizer in Section 6.
Scalar shifts preserve the infinitesimal stabilizer since there are
p slots in characteristic p. Apply the original diagonal test to
D - λ·1. This precludes generalized eigenvectors of length two for
every λ, without interpolation by Frobenius powers.
-/

namespace AWZReview.Tensor
open Function Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ}
    {B : Form p K V}

def space (B : Form p K V) : Submodule K (End K (Dual K V)) where
  carrier := {D | DualFix B D}
  zero_mem' := by
    intro v a
    apply Finset.sum_eq_zero
    intro i _
    exact MultilinearMap.map_update_zero _ _ _
  add_mem' := by
    intro D E hD hE v a
    simp only [LinearMap.add_apply,MultilinearMap.map_update_add,Finset.sum_add_distrib,
      hD v a,hE v a,add_zero]
  smul_mem' := by
    intro c D hD v a
    simp only [LinearMap.smul_apply,MultilinearMap.map_update_smul,← Finset.smul_sum,
      hD v a,smul_zero]

variable [CharP K p] {D : End K (Dual K V)}

lemma scalar (B : Form p K V) (c : K) : c • (1 : End K (Dual K V)) ∈ space B := by
  intro v a
  simp only [LinearMap.smul_apply,one_apply_eq_self,MultilinearMap.map_update_smul,
    update_eq_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    CharP.cast_eq_zero K p,zero_mul]

lemma shifted (hD : D ∈ space B) (c : K) :
    D - c • (1 : End K (Dual K V)) ∈ space B := by
  intro v a
  simp only [LinearMap.sub_apply,MultilinearMap.map_update_sub,Finset.sum_sub_distrib,
    hD v a,scalar B c v a,sub_zero]

variable [Fact p.Prime]

lemma no_jordan (hd : Diagonal B) (hD : D ∈ space B) (c : K) (a : Dual K V)
    (h : (D - c • 1) ((D - c • 1) a) = 0) : (D - c • 1) a = 0 :=
  dual_kernel (Fact.out : p.Prime).pos hd (shifted hD c) a h

lemma max_le_eigen (hd : Diagonal B) (hD : D ∈ space B) (c : K) :
    D.maxGenEigenspace c ≤ D.eigenspace c := by
  intro a ha
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp ha
  rw [Module.End.mem_eigenspace_iff,← sub_eq_zero]
  change (D - c • (1 : End K (Dual K V))) a = 0
  let T := D - c • (1 : End K (Dual K V))
  by_contra hh
  have e : T^[n] (T a) = 0 := by
    rw [← iterate_succ_apply,iterate_succ_apply',← pow_apply_eq_iterate,hn,map_zero]
  obtain ⟨k,_,h1,h2⟩ := Logarithm.last_nonzero T hh e
  rw [← iterate_succ_apply,iterate_succ_apply'] at h1 h2
  exact h1 (no_jordan hd hD c _ h2)

theorem eigen_span [IsAlgClosed K] [FiniteDimensional K V] (hd : Diagonal B)
    (hD : D ∈ space B) : (⨆ c : K, D.eigenspace c) = ⊤ := by
  apply top_unique
  rw [← D.iSup_maxGenEigenspace_eq_top]
  exact iSup_mono (max_le_eigen hd hD)

end AWZReview.Tensor

end

section
/-
Closure under commutator follows by expanding the two successive
slot sums. Terms in different slots cancel pairwise. For equal
slots the remaining term is the action of the commutator.
-/

namespace AWZReview.Tensor
open Function Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ}
    {B : Form p K V} {D E : End K (Dual K V)}

def slot (D : End K (Dual K V)) (a : Fin p → Dual K V) (i : Fin p) :=
  update a i (D (a i))

lemma slot_comm (a : Fin p → Dual K V) (i j : Fin p) (h : i ≠ j) :
    slot D (slot E a i) j = slot E (slot D a j) i := by
  simp only [slot,update_of_ne h,update_of_ne h.symm]
  exact update_comm h _ _ _

lemma bracket (hD : D ∈ space B) (hE : E ∈ space B) : D * E - E * D ∈ space B := by
  intro v a
  let f := fun i j => B v (slot D (slot E a i) j) - B v (slot E (slot D a j) i)
  have hz : ∑ i, ∑ j, f i j = 0 := by
    simp only [f,Finset.sum_sub_distrib]
    have h1 (i) : ∑ j, B v (slot D (slot E a i) j) = 0 := hD v _
    have h2 (j) : ∑ i, B v (slot E (slot D a j) i) = 0 := hE v _
    rw [Finset.sum_comm (f := fun i j => B v (slot E (slot D a j) i))]
    simp only [h1,h2,Finset.sum_const_zero,sub_zero]
  rw [← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [f,slot,update_self,update_idem,LinearMap.sub_apply,mul_apply_eq_comp,
      MultilinearMap.map_update_sub]
  · intro j _ hj
    exact sub_eq_zero.mpr (congrArg (B v) (slot_comm _ _ _ (Ne.symm hj)))

variable [IsAlgClosed K] [FiniteDimensional K V] [CharP K p] [Fact p.Prime]

lemma double_zero (hd : Diagonal B) (hD : D ∈ space B)
    (hh : D * (D * E - E * D) = (D * E - E * D) * D) :
    D * E - E * D = 0 := by
  let C := D * E - E * D
  have hk : (⊤ : Submodule K (Dual K V)) ≤ LinearMap.ker C := by
    rw [← eigen_span hd hD]
    apply iSup_le
    intro c a ha
    have he := Module.End.mem_eigenspace_iff.mp ha
    have e : (D - c • 1) (E a) = C a := by
      simp only [C,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
        mul_apply_eq_comp,he,map_smul]
    have ez : (D - c • 1) ((D - c • 1) (E a)) = 0 := by
      rw [e,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero]
      have hca : D (C a) = C (D a) := DFunLike.congr_fun hh a
      rw [hca,he,map_smul]
    exact LinearMap.mem_ker.mpr (e.symm.trans (no_jordan hd hD c _ ez))
  exact LinearMap.ker_eq_top.mp (top_unique hk)

end AWZReview.Tensor

end

section
/-
No interpolation or Jordan decomposition is needed. If ad(D) is
nonzero, its restriction to its own image has an eigenvector E.
Then [E,[E,D]]=0 gives [E,D]=0. Since E lies in the image of ad(D),
applying the same argument to D forces E=0.
-/

namespace AWZReview.Tensor
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma zero_on_range [IsAlgClosed K] [FiniteDimensional K V] (f : End K V)
    (he : ∀ (x : V) (c : K), f (f x) = c • f x → f x = 0) : f = 0 := by
  by_contra hn
  have : Nontrivial (LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun h => hn (LinearMap.range_eq_bot.mp h))
  let g := f.rangeRestrict.comp (LinearMap.range f).subtype
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue g
  obtain ⟨⟨v,hv⟩,hg,hne⟩ := hc.exists_hasEigenvector
  have eq : f v = c • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hg)
  obtain ⟨x,hx⟩ := hv
  have hz := he x c (by rwa [hx])
  exact hne (Subtype.ext (hx.symm.trans hz))

section
variable (S : Submodule K (End K V)) {D E : End K V}
def adOn (hbr : ∀ {D E}, D ∈ S → E ∈ S → D * E - E * D ∈ S) (hD : D ∈ S) : End K (S) where
  toFun x := ⟨D * x.val - x.val * D,hbr hD x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change D * (x.val + y.val) - (x.val + y.val) * D =
      (D*x.val - x.val*D) + (D*y.val - y.val*D)
    rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' r x := by
    apply Subtype.ext
    change D * (r • x.val) - (r • x.val) * D = r • (D*x.val - x.val*D)
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem general_commute (hbr : ∀ {D E}, D ∈ S → E ∈ S → D * E - E * D ∈ S)
    (hh : ∀ {D E}, D ∈ S → D * (D * E - E * D) = (D * E - E * D) * D → D * E - E * D = 0) (hD : D ∈ S) (hE : E ∈ S) :
    D * E = E * D := by
  have hz : adOn S hbr hD = 0 := by
    refine zero_on_range (K := K) (V := S) (adOn S hbr hD) ?_
    intro x c he
    let F := (adOn S hbr hD x).val
    have hF : F ∈ S := (adOn S hbr hD x).property
    have hdf : D * F - F * D = c • F := congrArg Subtype.val he
    have hfd : F * D - D * F = -(c • F) := by rw [← hdf,neg_sub]
    have hcomm : F * (F * D - D * F) = (F * D - D * F) * F := by
      rw [hfd,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
    have hfe : F * D = D * F := sub_eq_zero.mp (hh hF hcomm)
    apply Subtype.ext
    exact hh hD hfe.symm
  have e := DFunLike.congr_fun hz (⟨E,hE⟩ : S)
  exact sub_eq_zero.mp (congrArg Subtype.val e)

end

variable {p : ℕ} {B : Form p K V} {D E : End K (Dual K V)}
    [IsAlgClosed K] [FiniteDimensional K V] [CharP K p] [Fact p.Prime]

theorem commute_dual (hd : Diagonal B) (hD : D ∈ space B) (hE : E ∈ space B) :
    D * E = E * D := by
  apply general_commute (space B) _ _ hD hE
  · exact fun hx hy => bracket hx hy
  · exact fun hx h => double_zero hd hx h

theorem commute {X Y : End K V} (hd : Diagonal B)
    (hX : Infinitesimal B X) (hY : Infinitesimal B Y) : X * Y = Y * X := by
  have he := commute_dual hd (D := X.dualMap) (E := Y.dualMap) hX hY
  ext v
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro a
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun he.symm a) v

end AWZReview.Tensor

end

section
/-
Simultaneous diagonalization on the dual. We use the generalized
eigenspace theorem only after verifying commutativity of the entire
infinitesimal stabilizer, then remove all generalized eigenspaces
by the scalar-shift argument.
-/

namespace AWZReview.Tensor
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma basis_from (S : Set V) (hs : Submodule.span K S = ⊤) :
    ∃ e : Basis (Fin (finrank K V)) K V, ∀ i, e i ∈ S := by
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent K S
  have h : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → V)) := by
    rw [Subtype.range_coe,hspan,hs]
  let e := Module.Basis.mk hli h
  let j := e.indexEquiv (Module.finBasis K V)
  refine ⟨e.reindex j,?_⟩
  intro i
  rw [Basis.reindex_apply]
  unfold e
  rw [Basis.mk_apply]
  exact hb (j.symm i).property

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {B : Form p K V}

theorem simultaneous (hd : Diagonal B) :
    ∃ e : Basis (Fin (finrank K (Dual K V))) K (Dual K V),
    ∀ D ∈ space B, ∃ w : Fin (finrank K (Dual K V)) → K, ∀ i, D (e i) = w i • e i := by
  let f : space B → End K (Dual K V) := Subtype.val
  have hcomm : Pairwise (fun i j => Commute (f i) (f j)) :=
    fun i j _ => commute_dual hd i.property j.property
  have ht := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f hcomm (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  let S : Set (Dual K V) := {x | ∀ i, ∃ c : K, f i x = c • x}
  have hs : Submodule.span K S = ⊤ := by
    apply top_unique
    rw [← ht]
    apply iSup_le
    intro χ x hx
    apply Submodule.subset_span
    intro i
    have hm := (Submodule.mem_iInf _).mp hx i
    exact ⟨χ i,Module.End.mem_eigenspace_iff.mp (max_le_eigen hd i.property _ hm)⟩
  obtain ⟨e,he⟩ := basis_from S hs
  refine ⟨e,?_⟩
  intro D hD
  choose w hw using fun i => he i (⟨D,hD⟩ : space B)
  exact ⟨w,hw⟩

end AWZReview.Tensor

end

end
end

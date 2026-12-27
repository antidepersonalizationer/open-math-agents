module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Infinitesimal stabilizers of tensors with Frobenius diagonal

The hypotheses concern a family of multilinear forms on the dual of V.
No symmetry, linearity in the index v, simplicity or choice of a splitting is required.
The first Frobenius kernel is presented by its defining polynomials. We identify
its coordinate algebra and the image of the universal matrix at the same time.
The last statement concerns families of maps between diagonalizable groups.

These are results from the argument of §6.2 of Hexagon 2612.02869v1.
The full connected stabilizer and the geometric conjecture lie outside the claims.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module


namespace AWZReview.Tensor
open Function Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {p : ℕ}

/-- A p-linear form on the dual space for each vector of V. -/
abbrev Form (p : ℕ) (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  V → MultilinearMap (RingHom.id K) (fun _ : Fin p => Dual K V) K

/-- The diagonal of the form indexed by v is the p-th power of evaluation at v. -/
def Diagonal (B : Form p K V) : Prop := ∀ v a, B v (fun _ => a) = (a v)^p

/-- Vanishing of the sum of the actions of D in the p input slots. -/
def DualFix (B : Form p K V) (D : Module.End K (Dual K V)) : Prop :=
  ∀ v (a : Fin p → Dual K V),
    ∑ i : Fin p, B v (update a i (D (a i))) = 0

end AWZReview.Tensor

namespace AWZReview.Tensor
open Function Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ}
    {B : Form p K V}

/-- The linear space of infinitesimal stabilizers acting on the dual. -/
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
    simp only [LinearMap.smul_apply,MultilinearMap.map_update_smul]
    rw [← Finset.smul_sum,hD v a,smul_zero]

end AWZReview.Tensor

namespace AWZReview

/-- Column vectors of length n. -/
abbrev Cyclic.Vec (n : ℕ) (K : Type*) := Fin n → K

/-- Square matrices of size n. -/
abbrev Cyclic.Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

/-- Rectangular matrices with n rows and b columns. -/
abbrev Minors.Rect (n b : ℕ) (R : Type*) := Matrix (Fin n) (Fin b) R

end AWZReview

namespace AWZReview.Tensor
open Function Module Cyclic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p n : ℕ}

/-- The linear equations requiring each multi-index in S to have weight zero. -/
def weights (K : Type*) [Field K] (S : Set (Fin p → Fin n)) : Submodule K (Vec n K) where
  carrier := {w | ∀ j ∈ S, ∑ i, w (j i) = 0}
  zero_mem' := by intro j _;simp
  add_mem' := by
    intro w z hw hz j hj
    simp only [Pi.add_apply,Finset.sum_add_distrib,hw j hj,hz j hj,add_zero]
  smul_mem' := by
    intro c w hw j hj
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum,hw j hj,smul_zero]

/-- Multi-indices at which at least one member of the family has a nonzero coefficient. -/
def support (B : Form p K V) (e : Basis (Fin n) K (Dual K V)) :
    Set (Fin p → Fin n) := {j | ∃ v, B v (fun i => e (j i)) ≠ 0}

end AWZReview.Tensor

namespace AWZReview.Mu
open Module Matrix Cyclic Minors

/-- The group algebra of b copies of the additive group of the prime field. -/
abbrev RingOf (K : Type*) [Field K] (p b : ℕ) := AddMonoidAlgebra K (Vec b (ZMod p))

variable {n b p : ℕ} [Fact p.Prime] (K : Type*) [Field K]

/-- The basis monomial of a character x, with coefficient one. -/
def chi (x : Vec b (ZMod p)) : RingOf K p b := AddMonoidAlgebra.of' _ _ x

end AWZReview.Mu

namespace AWZReview.First
open Matrix Cyclic
variable {p n : ℕ} {K R T ι : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing T] [Algebra K T]

/-- A family of coefficient arrays indexed by an arbitrary type. -/
abbrev ArrayOf (p n : ℕ) (ι K : Type*) := ι → (Fin p → Fin n) → K

/-- The polynomial algebra in the n by n matrix entries. -/
abbrev Poly (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n × Fin n) K

/-- Substitution of the columns of a matrix in the slots of a multilinear form. -/
def trans (a : (Fin p → Fin n) → K) (g : Mat n R) (j : Fin p → Fin n) : R :=
  ∑ u, algebraMap K R (a u) * ∏ i, g (u i) (j i)

/-- The matrix of coordinate indeterminates. -/
def X (K : Type*) [Field K] (n : ℕ) : Mat n (Poly n K) :=
  Matrix.of fun i j => MvPolynomial.X (i,j)

/-- The equations for entrywise Frobenius to be the identity matrix and for the
matrix to fix every coefficient array. The former already force invertibility. -/
def rel (a : ArrayOf p n ι K) : Ideal (Poly n K) :=
  Ideal.span ({f | ∃ i j, f = (X K n i j)^p - (1 : Mat n (Poly n K)) i j} ∪
    {f | ∃ v j, f = trans (a v) (X K n) j - algebraMap K (Poly n K) (a v j)})

/-- The quotient algebra representing the stabilizer inside the first Frobenius kernel. -/
abbrev Coord (a : ArrayOf p n ι K) := Poly n K ⧸ rel a

/-- The quotient map to that algebra. -/
abbrev proj (a : ArrayOf p n ι K) := Ideal.Quotient.mkₐ K (rel a)

/-- The matrix of residue classes of the coordinate indeterminates. -/
def universal (a : ArrayOf p n ι K) : Mat n (Coord a) := (X K n).map (proj a)

end AWZReview.First

namespace AWZReview.First
open Module Matrix Function Cyclic Tensor
variable {n p : ℕ} {V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form p K V) (e : Basis (Fin n) K (Dual K V))

/-- The coefficient arrays of the forms evaluated on the basis e. -/
def entries : ArrayOf p n V K := fun v j => B v (fun i => e (j i))

end AWZReview.First

namespace AWZReview.Characters
open AddMonoidAlgebra PrimeSpectrum
variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The diagonal map on the character group. -/
def dup : M →+ M × M := AddMonoidHom.id M |>.prod (AddMonoidHom.id M)

/-- Inclusion into the first factor. -/
def inl : M →+ M × M := (AddMonoidHom.id M).prod 0

/-- Inclusion into the second factor. -/
def inr : M →+ M × M := (0 : M →+ M).prod (AddMonoidHom.id M)

/-- The algebra map induced by an additive map on character groups. -/
def push (f : M →+ N) : AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R N :=
  mapDomainAlgHom R R f

end AWZReview.Characters

namespace AWZReview.Tensor
open Function Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ}
    {B : Form p K V} [CharP K p] {D : End K (Dual K V)} [Fact p.Prime]

/-- Every scalar shift has the same kernel as its square, even over a nonclosed field. -/
lemma no_jordan (hd : Diagonal B) (hD : D ∈ space B) (c : K) (a : Dual K V)
    (h : (D - c • 1) ((D - c • 1) a) = 0) : (D - c • 1) a = 0 := by sorry

end AWZReview.Tensor

namespace AWZReview.Tensor
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {p : ℕ} {B : Form p K V} {D E : End K (Dual K V)}
    [IsAlgClosed K] [FiniteDimensional K V] [CharP K p] [Fact p.Prime]

/-- The infinitesimal stabilizers commute in pairs. -/
theorem commute_dual (hd : Diagonal B) (hD : D ∈ space B) (hE : E ∈ space B) :
    D * E = E * D := by sorry

end AWZReview.Tensor

namespace AWZReview.Tensor
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {B : Form p K V}

/-- A single basis of the dual diagonalizes every infinitesimal stabilizer. -/
theorem simultaneous (hd : Diagonal B) :
    ∃ e : Basis (Fin (finrank K (Dual K V))) K (Dual K V),
    ∀ D ∈ space B, ∃ w : Fin (finrank K (Dual K V)) → K, ∀ i, D (e i) = w i • e i := by sorry

end AWZReview.Tensor

namespace AWZReview.First
open Module Matrix Cyclic Tensor Mu
variable {b n p : ℕ} [Fact p.Prime] {V K : Type*} [Field K] [CharP K p]
    [AddCommGroup V] [Module K V] (B : Form p K V) (e : Basis (Fin n) K (Dual K V))

/-- In a suitable basis the coordinate algebra is a character algebra of rank p^b.
The universal matrix becomes diagonal with characters given by the columns of U.
Here b is the dimension of the space of solutions to the support equations. -/
theorem first_kernel [IsAlgClosed K] [FiniteDimensional K V] (hd : Diagonal B) :
    let n := finrank K (Dual K V)
    ∃ (e : Basis (Fin n) K (Dual K V)) (b : ℕ)
      (U : Minors.Rect b n (ZMod p))
      (f : Coord (entries B e) ≃ₐ[K] RingOf K p b),
      finrank K (weights K (support B e)) = b ∧
      (universal (entries B e)).map f =
        Matrix.diagonal (fun i => chi K (U.col i)) := by sorry

end AWZReview.First

namespace AWZReview.Characters
open AddMonoidAlgebra PrimeSpectrum
variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Over a connected base, a group-like family matching a prescribed character
map at a field-valued point is constant. Testing one coefficient per character suffices. -/
theorem family [PreconnectedSpace (PrimeSpectrum R)]
    (f : AddMonoidAlgebra R N →ₐ[R] AddMonoidAlgebra R M)
    (hg : ∀ n : N, push dup (f (single n 1)) =
      push inl (f (single n 1)) * push inr (f (single n 1)))
    {K : Type*} [Field K] (ε : R →+* K) (a : N →+ M)
    (he : ∀ n : N, ε ((f (single n 1)).coeff (a n)) = 1) : f = push a := by sorry

end AWZReview.Characters

end
end

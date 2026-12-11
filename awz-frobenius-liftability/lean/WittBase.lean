import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Algebra.CharP.Frobenius

/-! The actual length-two Witt base used by the geometric definitions.
No replacement by dual numbers or by characteristic-p coefficient rings. -/
set_option autoImplicit false

namespace AWZ
namespace WittBase

variable {p : ℕ} [Fact p.Prime]

abbrev W2 (p : ℕ) (R : Type*) := TruncatedWittVector p 2 R

noncomputable def reduction {R : Type*} [CommRing R] : W2 p R →+* R :=
  RingHom.liftOfRightInverse (WittVector.truncate 2)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    ⟨WittVector.constantCoeff, by
      intro x hx
      change x.coeff 0 = 0
      rw [WittVector.mem_ker_truncate] at hx
      exact hx 0 (by decide)⟩

theorem reduction_coeff {R : Type*} [CommRing R] (x : W2 p R) :
    reduction x = x.coeff 0 := by
  change x.out.coeff 0 = x.coeff 0
  exact TruncatedWittVector.coeff_out x 0

noncomputable def map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : W2 p R →+* W2 p S :=
  RingHom.liftOfRightInverse (WittVector.truncate 2)
    TruncatedWittVector.out TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate 2).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      change WittVector.truncate 2 (WittVector.map f x) = 0
      ext i
      simp only [WittVector.coeff_truncate, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero, hx i i.isLt, map_zero]⟩

theorem map_coeff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : W2 p R) (i : Fin 2) :
    (map f x).coeff i = f (x.coeff i) := by
  change (WittVector.truncate 2 (WittVector.map f x.out)).coeff i = _
  simp only [WittVector.coeff_truncate, WittVector.map_coeff,
    TruncatedWittVector.coeff_out]

theorem reduction_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : W2 p R) : reduction (map f x) = f (reduction x) := by
  simp only [reduction_coeff, map_coeff]

noncomputable def frobenius {K : Type*} [CommRing K] [CharP K p] : W2 p K →+* W2 p K :=
  map (_root_.frobenius K p)

theorem frobenius_coeff {K : Type*} [CommRing K] [CharP K p]
    (x : W2 p K) (i : Fin 2) :
    (frobenius x).coeff i = x.coeff i ^ p := by
  exact map_coeff (_root_.frobenius K p) x i

theorem reduction_frobenius {K : Type*} [CommRing K] [CharP K p] (x : W2 p K) :
    reduction (frobenius x) = reduction x ^ p := by
  exact reduction_map (_root_.frobenius K p) x

end WittBase
end AWZ

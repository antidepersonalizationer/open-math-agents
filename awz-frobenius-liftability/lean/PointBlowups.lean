import MultiprojectiveGeometry
import PaperLibBlowup
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Hyperplane

/-! The actual point blowups in Main Theorem B. A nonzero coordinate
vector v determines its projective point by the linear forms annihilating
v. The center and the blowup are actual ideal sheaves and relative Proj,
not numerical stand-ins for the obstruction to be proved. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (K : Type u) [Field K]

def projectivePointIdeal (d : ℕ) (v : Fin (d + 1) → K) :
    (projectiveSpace K d).IdealSheafData :=
  ⨆ ℓ : Fin (d + 1) → K, ⨆ (_ : ∑ i, ℓ i * v i = 0),
    TauCeti.SymmetricAlgebra.hyperplaneIdeal K ℓ

def pointUnionIdeal {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) :
    (projectiveSpace K d).IdealSheafData :=
  ⨅ i, projectivePointIdeal K d (Q i)

def pointBlowup {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) : Scheme.{u} :=
  (pointUnionIdeal K d Q).blowup

def pointBlowupStructureMap {ι : Type*} (d : ℕ) (Q : ι → Fin (d + 1) → K) :
    pointBlowup K d Q ⟶ fieldBase K :=
  (pointUnionIdeal K d Q).blowupToBase ≫ (projectiveSpaceOver K d).hom

def standardProjectiveFrame (d : ℕ) : Option (Fin (d + 1)) → Fin (d + 1) → K
  | none => fun _ => 1
  | some i => Pi.single i 1

def standardPointBlowup (d : ℕ) : Scheme.{u} := pointBlowup K d (standardProjectiveFrame K d)

def standardPointBlowupStructureMap (d : ℕ) : standardPointBlowup K d ⟶ fieldBase K :=
  pointBlowupStructureMap K d (standardProjectiveFrame K d)

/-- General linear position of d+2 projective points, in any nonzero
homogeneous coordinate representatives. -/
def InGeneralLinearPosition (d : ℕ) (Q : Fin (d + 2) → Fin (d + 1) → K) : Prop :=
  (∀ i, Q i ≠ 0) ∧ ∀ I : Finset (Fin (d + 2)), I.card = d + 1 →
    LinearIndependent K (fun i : I => Q i.val)

end AWZ.Geometry

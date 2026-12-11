import WittThickening
import SchemeFrobenius

/-! Restricting an actual global Frobenius lifting along an open immersion.
The lifted open and its Frobenius morphism are constructed, rather than
postulated as a closure property of liftability. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable {p : ℕ} {K : Type u} [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {U X : Scheme.{u}} {sX : X ⟶ fieldBase K}

def FlatWittLift.liftedOpen (A : FlatWittLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] : A.model.Opens :=
  ⟨A.specialFiber '' Set.range j,
    A.specialFiber_isHomeomorph.isOpenMap _ j.isOpenEmbedding.isOpen_range⟩

def FlatWittLift.restrictedSpecialFiber (A : FlatWittLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] : U ⟶ A.liftedOpen j :=
  IsOpenImmersion.lift (A.liftedOpen j).ι (j ≫ A.specialFiber) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨A.specialFiber (j u), ⟨j u, ⟨u, rfl⟩, rfl⟩⟩, rfl⟩)

@[reassoc (attr := simp)]
theorem FlatWittLift.restrictedSpecialFiber_ι (A : FlatWittLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] :
    A.restrictedSpecialFiber j ≫ (A.liftedOpen j).ι = j ≫ A.specialFiber :=
  IsOpenImmersion.lift_fac _ _ _

theorem FlatWittLift.restrictedSpecialFiber_square (A : FlatWittLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] :
    IsPullback (A.restrictedSpecialFiber j) j (A.liftedOpen j).ι A.specialFiber := by
  apply IsOpenImmersion.isPullback
  · exact (A.restrictedSpecialFiber_ι j).symm
  · rw [Scheme.Opens.opensRange_ι]
    ext x
    change A.specialFiber x ∈ A.specialFiber '' Set.range j ↔ x ∈ Set.range j
    exact A.specialFiber_isHomeomorph.injective.mem_set_image

def FlatWittLift.restrict (A : FlatWittLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] : FlatWittLift p K U (j ≫ sX) where
  model := A.liftedOpen j
  structureMap := (A.liftedOpen j).ι ≫ A.structureMap
  flat := by
    have := A.flat
    infer_instance
  specialFiber := A.restrictedSpecialFiber j
  fiberSquare := (A.restrictedSpecialFiber_square j).paste_vert A.fiberSquare

theorem GlobalFrobeniusLift.onPoints (A : GlobalFrobeniusLift p K X sX)
    (x : A.model) : A.frobeniusLift x = x := by
  obtain ⟨y, rfl⟩ := A.toFlatWittLift.specialFiber_isHomeomorph.surjective x
  have h := congrArg (fun f : X ⟶ A.model => f y) A.reductionCommutes
  simpa only [Scheme.Hom.comp_apply, A.absoluteFrobenius.onPoints y] using h

def GlobalFrobeniusLift.restrictedFrobenius (A : GlobalFrobeniusLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] :
    (A.toFlatWittLift.liftedOpen j).toScheme ⟶ A.toFlatWittLift.liftedOpen j :=
  IsOpenImmersion.lift (A.toFlatWittLift.liftedOpen j).ι
    ((A.toFlatWittLift.liftedOpen j).ι ≫ A.frobeniusLift) (by
      rintro _ ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      change v.val = A.frobeniusLift v.val
      exact (A.onPoints v.val).symm)

@[reassoc (attr := simp)]
theorem GlobalFrobeniusLift.restrictedFrobenius_ι (A : GlobalFrobeniusLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] :
    A.restrictedFrobenius j ≫ (A.toFlatWittLift.liftedOpen j).ι =
      (A.toFlatWittLift.liftedOpen j).ι ≫ A.frobeniusLift :=
  IsOpenImmersion.lift_fac _ _ _

/-- Restriction keeps flatness, Witt semilinearity, and the entire Frobenius
reduction square. No additional geometric premise is introduced. -/
def GlobalFrobeniusLift.restrict (A : GlobalFrobeniusLift p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] : GlobalFrobeniusLift p K U (j ≫ sX) where
  toFlatWittLift := A.toFlatWittLift.restrict j
  frobeniusLift := A.restrictedFrobenius j
  overWittFrobenius := by
    change A.restrictedFrobenius j ≫ (A.toFlatWittLift.liftedOpen j).ι ≫ A.structureMap =
      ((A.toFlatWittLift.liftedOpen j).ι ≫ A.structureMap) ≫ baseFrobenius p K
    rw [← Category.assoc, A.restrictedFrobenius_ι, Category.assoc,
      A.overWittFrobenius, Category.assoc]
  specialFrobenius := schemeFrobenius (p := p) (j ≫ sX)
  absoluteFrobenius := schemeFrobenius_isAbsolute (j ≫ sX)
  reductionCommutes := by
    apply (cancel_mono (A.toFlatWittLift.liftedOpen j).ι).mp
    change (A.toFlatWittLift.restrictedSpecialFiber j ≫ A.restrictedFrobenius j) ≫ _ =
      (schemeFrobenius (p := p) (j ≫ sX) ≫ A.toFlatWittLift.restrictedSpecialFiber j) ≫ _
    rw [Category.assoc, A.restrictedFrobenius_ι, ← Category.assoc,
      A.toFlatWittLift.restrictedSpecialFiber_ι, Category.assoc, A.reductionCommutes,
      ← Category.assoc, Category.assoc (schemeFrobenius (p := p) (j ≫ sX)),
      A.toFlatWittLift.restrictedSpecialFiber_ι, ← Category.assoc]
    exact congrArg (fun f => f ≫ A.specialFiber)
      ((schemeFrobenius_isAbsolute (p := p) (j ≫ sX)).naturality
        (schemeOverField_char (j ≫ sX)) (schemeOverField_char sX)
        A.absoluteFrobenius j).symm

theorem GloballyFLiftable.restrict (h : GloballyFLiftable p K X sX)
    (j : U ⟶ X) [IsOpenImmersion j] : GloballyFLiftable p K U (j ≫ sX) := by
  obtain ⟨A⟩ := h
  exact ⟨A.restrict j⟩

end AWZ.Geometry

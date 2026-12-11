import SliceSectionRing

/-! The mutually inverse homomorphisms of actual graded section rings. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped DirectSum
open MvPolynomial CategoryTheory AlgebraicGeometry
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R] {m : ℕ}

def twoPointRestrictionRingHom (W : ConfigurationPolarization m) :
    ConfigurationSectionRing R W.weight →+* SliceSectionRing R W :=
  DirectSum.toSemiring
    (fun k => (DirectSum.of (fun i => ↥(sliceSection R W i)) k).comp
      (twoPointSectionRestriction R W k).toAddMonoidHom)
    (by
      change DirectSum.of _ 0 _ = DirectSum.of _ 0 _
      congr 1
      apply Subtype.ext
      exact map_one (twoPointRestriction R))
    (by
      intro i j f g
      simp only [AddMonoidHom.comp_apply]
      rw [DirectSum.of_mul_of]
      congr 1
      apply Subtype.ext
      exact map_mul (twoPointRestriction R) (f : ConfigurationPolynomial R (m + 4)) (g : _))

def twoPointLiftRingHom (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    SliceSectionRing R W →+* ConfigurationSectionRing R W.weight :=
  DirectSum.toSemiring
    (fun k => (DirectSum.of (fun i => ↥(configurationSection R W.weight i)) k).comp
      (twoPointSectionLift R W hheavy k).toAddMonoidHom)
    (by
      change DirectSum.of _ 0 _ = DirectSum.of _ 0 _
      congr 1
      apply Subtype.ext
      simp [twoPointSectionLift, twoPointDegreeLift])
    (by
      intro i j f g
      simp only [AddMonoidHom.comp_apply]
      rw [DirectSum.of_mul_of]
      congr 1
      apply Subtype.ext
      change twoPointDegreeLift R W (i + j) ((f : SlicePolynomial R m) * (g : SlicePolynomial R m)) =
        twoPointDegreeLift R W i f * twoPointDegreeLift R W j g
      simp only [twoPointDegreeLift, map_mul, Nat.add_mul, pow_add]
      ring)

@[simp] theorem twoPointRestrictionRingHom_of (W : ConfigurationPolarization m)
    (k : ℕ) (f : configurationSection R W.weight k) :
    twoPointRestrictionRingHom R W (DirectSum.of _ k f) =
      DirectSum.of _ k (twoPointSectionRestriction R W k f) := by
  rw [twoPointRestrictionRingHom, DirectSum.toSemiring_of]
  rfl

@[simp] theorem twoPointLiftRingHom_of (W : ConfigurationPolarization m) (hheavy : W.HeavyPair)
    (k : ℕ) (f : sliceSection R W k) :
    twoPointLiftRingHom R W hheavy (DirectSum.of _ k f) =
      DirectSum.of _ k (twoPointSectionLift R W hheavy k f) := by
  rw [twoPointLiftRingHom, DirectSum.toSemiring_of]
  rfl

theorem twoPointRestriction_comp_lift (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    (twoPointRestrictionRingHom R W).comp (twoPointLiftRingHom R W hheavy) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro k f
  simp only [RingHom.comp_apply, twoPointLiftRingHom_of, twoPointRestrictionRingHom_of,
    twoPointSectionRestriction_lift, RingHom.id_apply]

section Field
variable (K : Type u) [Field K]

theorem twoPointLift_comp_restriction (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    (twoPointLiftRingHom K W hheavy).comp (twoPointRestrictionRingHom K W) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro k f
  simp only [RingHom.comp_apply, twoPointRestrictionRingHom_of, twoPointLiftRingHom_of, RingHom.id_apply]
  exact congrArg (DirectSum.of _ k) ((twoPointSectionEquiv K W hheavy k).left_inv f)

def twoPointSectionRingEquiv (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    ConfigurationSectionRing K W.weight ≃+* SliceSectionRing K W :=
  RingEquiv.ofRingHom (twoPointRestrictionRingHom K W) (twoPointLiftRingHom K W hheavy)
    (twoPointRestriction_comp_lift K W hheavy) (twoPointLift_comp_restriction K W hheavy)

end Field

def twoPointRestrictionGradedHom (W : ConfigurationPolarization m) :
    configurationSectionGrading R W.weight →+*ᵍ sliceSectionGrading R W :=
  { twoPointRestrictionRingHom R W with
    map_mem := by
      intro k x hx
      obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
      rw [twoPointRestrictionRingHom_of]
      exact DirectSum.of_mem_summand k _ }

def twoPointLiftGradedHom (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    sliceSectionGrading R W →+*ᵍ configurationSectionGrading R W.weight :=
  { twoPointLiftRingHom R W hheavy with
    map_mem := by
      intro k x hx
      obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
      rw [twoPointLiftRingHom_of]
      exact DirectSum.of_mem_summand k _ }

def twoPointQuotientIso (K : Type u) [Field K]
    (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    configurationQuotient K W.weight ≅ sliceQuotient K W :=
  AlgebraicGeometry.Proj.mapIso (twoPointLiftGradedHom K W hheavy) (twoPointRestrictionGradedHom K W)
    (fun x => DFunLike.congr_fun (twoPointLift_comp_restriction K W hheavy) x)
    (fun x => DFunLike.congr_fun (twoPointRestriction_comp_lift K W hheavy) x)

theorem twoPointLift_coefficient (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) (r : R) :
    (twoPointLiftGradedHom R W hheavy).gradedZeroRingHom (sliceCoefficientHom R W r) =
      configurationCoefficientHom R W.weight r := by
  apply Subtype.ext
  change twoPointLiftRingHom R W hheavy (algebraMap R (SliceSectionRing R W) r) =
    algebraMap R (ConfigurationSectionRing R W.weight) r
  rw [DirectSum.algebraMap_apply, twoPointLiftRingHom_of, DirectSum.algebraMap_apply]
  congr 1
  apply Subtype.ext
  change twoPointDegreeLift R W 0 (MvPolynomial.C r) = MvPolynomial.C r
  simp [twoPointDegreeLift, twoPointTailLift]

theorem twoPointQuotientIso_over (K : Type u) [Field K]
    (W : ConfigurationPolarization m) (hheavy : W.HeavyPair) :
    (twoPointQuotientIso K W hheavy).hom ≫ sliceQuotientStructureMap K W =
      configurationQuotientStructureMap K W.weight := by
  unfold twoPointQuotientIso sliceQuotientStructureMap configurationQuotientStructureMap
  rw [Proj.mapIso_hom, ← Category.assoc, Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact twoPointLift_coefficient K W hheavy r

end AWZ.Geometry

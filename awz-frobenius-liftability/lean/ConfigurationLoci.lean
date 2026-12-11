import ConfigurationQuotient
import ConfigurationStability
import ClosedResidueFactorization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Sets.Closeds

/-! Actual configuration schemes and closed collision strata. A collision
is a pullback of the diagonal, not equality of underlying projected
topological points (which would be incorrect at generic points). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace AWZ.Geometry
universe u
variable (R : Type u) [CommRing R]

def configurationLineOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))

abbrev configurationLine := (configurationLineOver R).left

def configurationAmbientOver (n : ℕ) : Over (Spec (CommRingCat.of R)) :=
  ∏ᶜ (fun _ : Fin n => configurationLineOver R)

abbrev configurationAmbient (n : ℕ) := (configurationAmbientOver R n).left

def configurationProjection {n : ℕ} (i : Fin n) :
    configurationAmbient R n ⟶ configurationLine R :=
  (Limits.Pi.π (fun _ : Fin n => configurationLineOver R) i).left

theorem configurationProjection_over {n : ℕ} (i : Fin n) :
    configurationProjection R i ≫ (configurationLineOver R).hom =
      (configurationAmbientOver R n).hom :=
  (Limits.Pi.π (fun _ : Fin n => configurationLineOver R) i).w

def configurationPair {n : ℕ} (i j : Fin n) : configurationAmbient R n ⟶
    pullback (configurationLineOver R).hom (configurationLineOver R).hom :=
  pullback.lift (configurationProjection R i) (configurationProjection R j)
    ((configurationProjection_over R i).trans (configurationProjection_over R j).symm)

def configurationCollisionMap {n : ℕ} (i j : Fin n) :=
  pullback.fst (configurationPair R i j) (pullback.diagonal (configurationLineOver R).hom)

instance configurationCollisionMap_closed {n : ℕ} (i j : Fin n) :
    IsClosedImmersion (configurationCollisionMap R i j) := by
  have : IsSeparated (configurationLineOver R).hom := by
    change IsSeparated (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))
    infer_instance
  unfold configurationCollisionMap
  infer_instance

def configurationCollision {n : ℕ} (i j : Fin n) : Closeds (configurationAmbient R n) :=
  ⟨Set.range (configurationCollisionMap R i j),
    (configurationCollisionMap R i j).isClosedEmbedding.isClosed_range⟩

def configurationStratum {n : ℕ} (I : Finset (Fin n)) : Closeds (configurationAmbient R n) :=
  ⨅ i : I, ⨅ j : I, configurationCollision R i j

def configurationUnstable {n : ℕ} (w : Fin n → ℕ) : Closeds (configurationAmbient R n) :=
  (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i, w i) < 2 * ∑ i ∈ I, w i)).sup
    (configurationStratum R)

def configurationStableOpen {n : ℕ} (w : Fin n → ℕ) : (configurationAmbient R n).Opens :=
  (configurationUnstable R w).compl

def configurationTripleOpen {n : ℕ} (w : Fin n → ℕ) (a b c : Fin n) :
    (configurationAmbient R n).Opens :=
  configurationStableOpen R w ⊓ (configurationCollision R a b).compl ⊓
    (configurationCollision R b c).compl ⊓ (configurationCollision R a c).compl

def configurationResidueTuple {n : ℕ} (x : configurationAmbient R n) (i : Fin n) :
    Spec ((configurationAmbient R n).residueField x) ⟶ configurationLine R :=
  (configurationAmbient R n).fromSpecResidueField x ≫ configurationProjection R i

theorem collision_projection_left {n : ℕ} (i j : Fin n) :
    configurationCollisionMap R i j ≫ configurationProjection R i =
      pullback.snd (configurationPair R i j) (pullback.diagonal (configurationLineOver R).hom) := by
  have h := congrArg
    (fun g => g ≫ pullback.fst (configurationLineOver R).hom (configurationLineOver R).hom)
    (pullback.condition (f := configurationPair R i j)
      (g := pullback.diagonal (configurationLineOver R).hom))
  simpa [configurationCollisionMap, configurationPair, Category.assoc] using h

theorem collision_projection_right {n : ℕ} (i j : Fin n) :
    configurationCollisionMap R i j ≫ configurationProjection R j =
      pullback.snd (configurationPair R i j) (pullback.diagonal (configurationLineOver R).hom) := by
  have h := congrArg
    (fun g => g ≫ pullback.snd (configurationLineOver R).hom (configurationLineOver R).hom)
    (pullback.condition (f := configurationPair R i j)
      (g := pullback.diagonal (configurationLineOver R).hom))
  simpa [configurationCollisionMap, configurationPair, Category.assoc] using h

/-- The collision locus is detected by equality over the residue field,
including at non-closed points and in characteristic two. -/
theorem mem_collision_iff_residue_equal {n : ℕ} (x : configurationAmbient R n) (i j : Fin n) :
    x ∈ configurationCollision R i j ↔ configurationResidueTuple R x i =
      configurationResidueTuple R x j := by
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := residue_point_factors_of_mem_closed_range (configurationCollisionMap R i j) x hx
    unfold configurationResidueTuple
    rw [← hg, Category.assoc, Category.assoc, collision_projection_left,
      collision_projection_right]
  · intro heq
    let z := (configurationAmbient R n).fromSpecResidueField x
    have hdiag : z ≫ configurationPair R i j =
        (z ≫ configurationProjection R i) ≫ pullback.diagonal (configurationLineOver R).hom := by
      apply pullback.hom_ext
      · simp [configurationPair, Category.assoc]
      · simpa [configurationPair, Category.assoc, z, configurationResidueTuple] using heq.symm
    let g := pullback.lift z (z ≫ configurationProjection R i) hdiag
    refine ⟨g (default : Spec ((configurationAmbient R n).residueField x)), ?_⟩
    change (g ≫ configurationCollisionMap R i j)
      (default : Spec ((configurationAmbient R n).residueField x)) = x
    rw [show g ≫ configurationCollisionMap R i j = z from
      pullback.lift_fst z (z ≫ configurationProjection R i) hdiag]
    exact Scheme.fromSpecResidueField_apply x _

@[simp] theorem mem_configurationStratum {n : ℕ} (I : Finset (Fin n))
    (x : configurationAmbient R n) :
    x ∈ configurationStratum R I ↔ ∀ (i : I) (j : I), x ∈ configurationCollision R i j := by
  simp only [configurationStratum, Closeds.mem_iInf]

theorem mem_configurationStableOpen {n : ℕ} (w : Fin n → ℕ) (x : configurationAmbient R n) :
    x ∈ configurationStableOpen R w ↔
      ∀ I : Finset (Fin n), (∑ i, w i) < 2 * ∑ i ∈ I, w i →
        ¬ ∀ (i : I) (j : I), x ∈ configurationCollision R i j := by
  change x ∉ (configurationUnstable R w : Set (configurationAmbient R n)) ↔ _
  rw [configurationUnstable, Closeds.coe_finset_sup]
  simp [mem_configurationStratum]

theorem stable_open_iff_residue_stable {n : ℕ} (w : Fin n → ℕ)
    (hwall : ∀ I : Finset (Fin n), 2 * ∑ i ∈ I, w i ≠ ∑ i, w i)
    (x : configurationAmbient R n) :
    x ∈ configurationStableOpen R w ↔
      @StableConfiguration n _ (Classical.decEq _) w (configurationResidueTuple R x) := by
  classical
  rw [mem_configurationStableOpen, stable_iff_no_heavy_collisions w hwall]
  simp only [mem_collision_iff_residue_equal]

/-- The normalization charts cover the actual stable open scheme. -/
theorem stable_open_triple_cover {n : ℕ} (w : Fin n → ℕ)
    (hwall : ∀ I : Finset (Fin n), 2 * ∑ i ∈ I, w i ≠ ∑ i, w i)
    (i : Fin n) : configurationStableOpen R w =
      ⨆ j : Fin n, ⨆ k : Fin n, configurationTripleOpen R w i j k := by
  classical
  apply le_antisymm
  · intro x hx
    have hs := (stable_open_iff_residue_stable R w hwall x).mp hx
    obtain ⟨j, k, hij, hik, hjk⟩ := stable_exists_distinct_triple w (configurationResidueTuple R x) hs i
    apply Opens.mem_iSup.mpr
    refine ⟨j, Opens.mem_iSup.mpr ⟨k, ?_⟩⟩
    exact ⟨⟨⟨hx, (mem_collision_iff_residue_equal R x i j).not.mpr hij⟩,
      (mem_collision_iff_residue_equal R x j k).not.mpr hjk⟩,
      (mem_collision_iff_residue_equal R x i k).not.mpr hik⟩
  · apply iSup_le
    intro j
    apply iSup_le
    intro k
    exact inf_le_left.trans (inf_le_left.trans inf_le_left)

/-- In a heavy-pair chamber, the first two fixed labels suffice in every
normalization chart. This is a scheme-open equality over any base ring. -/
theorem heavy_pair_triple_cover {n : ℕ} (w : Fin n → ℕ)
    (hwall : ∀ I : Finset (Fin n), 2 * ∑ i ∈ I, w i ≠ ∑ i, w i)
    (i j : Fin n) (hij : i ≠ j) (hheavy : (∑ k, w k) < 2 * (w i + w j)) :
    configurationStableOpen R w = ⨆ k : Fin n, configurationTripleOpen R w i j k := by
  classical
  apply le_antisymm
  · intro x hx
    have hs := (stable_open_iff_residue_stable R w hwall x).mp hx
    have hdistinct := stable_heavy_pair_distinct w (configurationResidueTuple R x) hs i j hij hheavy
    obtain ⟨k, hik, hjk⟩ := stable_exists_third w (configurationResidueTuple R x) hs i j
    apply Opens.mem_iSup.mpr
    refine ⟨k, ?_⟩
    exact ⟨⟨⟨hx, (mem_collision_iff_residue_equal R x i j).not.mpr hdistinct⟩,
      (mem_collision_iff_residue_equal R x j k).not.mpr hjk⟩,
      (mem_collision_iff_residue_equal R x i k).not.mpr hik⟩
  · apply iSup_le
    intro k
    exact inf_le_left.trans (inf_le_left.trans inf_le_left)

end AWZ.Geometry

import OpenLiftRestriction
import SchemeSplittingExtension
import ExternalCanonicalLifting

/-! Proposition 2.2 and Corollary 2.3 on actual schemes. All internal
constructions are checked; admissions are confined to the cited external
toolkit in ExternalCanonicalLifting.lean. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace AWZ.Geometry
universe u
variable {p : ℕ} {K : Type u} [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Proposition 2.2. No codimension premise is made on the source complement. -/
theorem asymmetric_codimension_two_extension
    {U Yminus Yplus : Scheme.{u}}
    (sMinus : Yminus ⟶ fieldBase K) (sPlus : Yplus ⟶ fieldBase K)
    [Smooth sPlus] [CompactSpace Yplus]
    (jMinus : U ⟶ Yminus) (jPlus : U ⟶ Yplus)
    [IsOpenImmersion jMinus] [IsOpenImmersion jPlus]
    (hbase : jMinus ≫ sMinus = jPlus ≫ sPlus)
    (hcodim : ComplementCodimensionAtLeastTwo jPlus)
    (hMinus : GloballyFLiftable p K Yminus sMinus) :
    GloballyFLiftable p K Yplus sPlus := by
  obtain ⟨A⟩ := hMinus
  let Aopen : GlobalFrobeniusLift p K U (jPlus ≫ sPlus) := hbase ▸ A.restrict jMinus
  obtain ⟨σU⟩ := External.splitting_of_frobenius_lift p K Aopen
  let hHartogs := External.hartogs_sections K sPlus jPlus hcodim
  let σPlus := extendSplitting jPlus hHartogs σU
  obtain ⟨C⟩ := External.canonicalLiftingData_exists p K
  let B := C.lift Yplus sPlus σPlus
  let canonicalMap := C.map (sX := jPlus ≫ sPlus) (sY := sPlus) jPlus rfl σU σPlus
    (extendSplitting_compatible jPlus hHartogs σU)
  let comparison := (C.comparison σU Aopen).symm
  let liftedOpenImmersion := canonicalMap.precomposeIsom comparison
  exact External.frobenius_extension_given_target p K sPlus jPlus hcodim
    Aopen B liftedOpenImmersion

/-- Corollary 2.3: apply the asymmetric statement in the two directions. -/
theorem small_modification_invariance
    {U Yminus Yplus : Scheme.{u}}
    (sMinus : Yminus ⟶ fieldBase K) (sPlus : Yplus ⟶ fieldBase K)
    [Smooth sMinus] [Smooth sPlus] [CompactSpace Yminus] [CompactSpace Yplus]
    (jMinus : U ⟶ Yminus) (jPlus : U ⟶ Yplus)
    [IsOpenImmersion jMinus] [IsOpenImmersion jPlus]
    (hbase : jMinus ≫ sMinus = jPlus ≫ sPlus)
    (hMinus : ComplementCodimensionAtLeastTwo jMinus)
    (hPlus : ComplementCodimensionAtLeastTwo jPlus) :
    GloballyFLiftable p K Yminus sMinus ↔ GloballyFLiftable p K Yplus sPlus := by
  constructor
  · exact asymmetric_codimension_two_extension sMinus sPlus jMinus jPlus hbase hPlus
  · exact asymmetric_codimension_two_extension sPlus sMinus jPlus jMinus hbase.symm hMinus

end AWZ.Geometry

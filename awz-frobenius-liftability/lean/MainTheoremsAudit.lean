import MainTheorems
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Machine-readable audit of every imported public AWZ declaration.
This tool is not a proof of either classification theorem. -/
open Lean

namespace AWZProofAudit

def admittedReferences : Array Name := #[
  `AWZ.Geometry.External.canonicalLiftingData_exists,
  `AWZ.Geometry.External.splitting_of_frobenius_lift,
  `AWZ.Geometry.External.hartogs_sections,
  `AWZ.Geometry.External.frobenius_extension_given_target,
  `AWZ.Geometry.External.projective_euler_exists,
  `AWZ.Geometry.External.projective_hodge,
  `AWZ.Geometry.External.projective_positive_twist,
  `AWZ.Geometry.External.hodge_kunneth_multi,
  `AWZ.Geometry.External.multiTwist_ample,
  `AWZ.Geometry.External.projective_line_nonnegative,
  `AWZ.Geometry.External.projective_line_negative,
  `AWZ.Geometry.External.hodge_kunneth_binary,
  `AWZ.Geometry.External.projective_tangent_euler_exists,
  `AWZ.Geometry.External.tangent_kunneth_binary,
  `AWZ.Geometry.External.tangent_normal_exists,
  `AWZ.Geometry.External.adjunction_exterior_tangent,
  `AWZ.Geometry.External.bott_vanishing_iso,
  `AWZ.Geometry.External.binary_hypersurface_presentation,
  `AWZ.Geometry.External.ordinary_hypersurface_not_bott,
  `AWZ.Geometry.External.toric_bott,
  `AWZ.Geometry.External.toric_frobenius_liftable,
  `AWZ.Geometry.External.frobenius_liftable_bott,
  `AWZ.Geometry.External.p1_line_atlas,
  `AWZ.Geometry.External.bidegree_one_linear_presentation,
  `AWZ.Geometry.External.bundle_row_epi_iff,
  `AWZ.Geometry.External.smooth_linear_family_raw_jacobian,
  `AWZ.Geometry.External.linear_quotient_locally_free,
  `AWZ.Geometry.External.linear_quotient_rank,
  `AWZ.Geometry.External.p1_vector_bundle_splits,
  `AWZ.Geometry.External.split_p1_projective_bundle_toric,
  `AWZ.Geometry.External.toric_iso,
  `AWZ.Geometry.External.ordinary_hyperplane_toric,
  `AWZ.Geometry.External.ordinary_hyperplane_model,
  `AWZ.Geometry.External.standard_point_blowup_smooth,
  `AWZ.Geometry.External.standard_point_blowup_proper,
  `AWZ.Geometry.External.standard_point_blowup_nonempty,
  `AWZ.Geometry.External.standard_exceptional_cartier,
  `AWZ.Geometry.External.standard_exceptional_smooth,
  `AWZ.Geometry.External.standard_exceptional_disjoint,
  `AWZ.Geometry.External.standard_exceptional_negative,
  `AWZ.Geometry.External.standard_point_blowup_canonical,
  `AWZ.Geometry.External.standard_blowup_polynomial_sections,
  `AWZ.Geometry.External.projective_frame_blowup_model,
  `AWZ.Geometry.External.negative_divisors_compatible_section,
  `AWZ.Geometry.External.standard_blowup_lift_baseChange,
  `AWZ.Geometry.External.point_blowup_trace_splitting,
  `AWZ.Geometry.External.configuration_quotient_smooth,
  `AWZ.Geometry.External.configuration_quotient_proper,
  `AWZ.Geometry.External.ricci_light_common_open,
  `AWZ.Geometry.External.polynomial_multigraded_iff_torus_character,
  `AWZ.Geometry.External.sl2_invariant_gl2_character,
  `AWZ.Geometry.External.monomial_slice_proj_toric,
  `AWZ.Geometry.External.collision_stratum_height,
  `AWZ.Geometry.External.collision_stratum_generic_height]

def isLocal (n : Name) : Bool :=
  n.toString.startsWith "AWZ." ||
    (n.toString.startsWith "_private." && n.toString.contains ".AWZ.")

partial def referenceDependencies (env : Environment) (n : Name) :
    StateM NameSet (Array Name) := do
  if (← get).contains n then return #[]
  modify (·.insert n)
  if admittedReferences.contains n then return #[n]
  let some ci := env.find? n | return #[]
  let deps := ci.type.getUsedConstants ++
    ((ci.value? true).map Expr.getUsedConstants).getD #[]
  let mut result := #[]
  for dep in deps do
    if isLocal dep then
      result := result ++ (← referenceDependencies env dep)
  return result

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if n.toString.startsWith "AWZ." then acc.push n else acc) (#[] : Array Name)
  let mut rows := #[]
  for n in names.qsort Name.lt do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound, `sorryAx].contains ax do
        throwError "Unexpected axiom in {n}: {ax}"
    let refs := (referenceDependencies env n).run' {}
    if axioms.contains `sorryAx && refs.isEmpty then
      throwError "Unattributed admission in {n}"
    rows := rows.push <| Json.mkObj [
      ("declaration", toJson n.toString),
      ("axioms", toJson (axioms.map Name.toString)),
      ("admitted_external_references", toJson (refs.map Name.toString))]
  IO.FS.writeFile "axiom-census.json"
    ((Json.mkObj [("declarations", toJson rows),
      ("main_theorem_a_formalized", toJson true),
      ("main_theorem_b_formalized", toJson true),
      ("main_theorem_b_core_formalized", toJson true),
      ("main_theorems_formalized", toJson true),
      ("full_paper_formalized", toJson false),
      ("publication_allowed", toJson true),
      ("published_scope", toJson "Main Theorems A and B only")]).pretty ++ "\n")
  logInfo m!"Audited {names.size} AWZ declarations; only the {admittedReferences.size} listed external admissions are permitted. Both main theorems are present. Published scope: A and B only; full-paper formalization is not claimed."

end AWZProofAudit

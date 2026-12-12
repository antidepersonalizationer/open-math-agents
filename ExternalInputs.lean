module
public import AWZDefinitions
@[expose] public section
set_option autoImplicit false
namespace AWZ.Geometry.External
universe u v w
/-- The cited input `canonicalLiftingData_exists`, obtained from an explicit hypothesis. -/
theorem canonicalLiftingData_exists [h : Fact (AWZ.Geometry.LiteratureInput.canonicalLiftingData_exists.{u})] :
    ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p], Nonempty (AWZ.Geometry.CanonicalLiftingData p K) :=
  h.out

/-- The cited input `splitting_of_frobenius_lift`, obtained from an explicit hypothesis. -/
theorem splitting_of_frobenius_lift [h : Fact (AWZ.Geometry.LiteratureInput.splitting_of_frobenius_lift.{u})] :
    ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} {s : X ⟶ AWZ.Geometry.fieldBase K} [AlgebraicGeometry.Smooth s]
  (A : AWZ.Geometry.GlobalFrobeniusLift p K X s), Nonempty (AWZ.Geometry.FrobeniusSplitting p X) :=
  h.out

/-- The cited input `hartogs_sections`, obtained from an explicit hypothesis. -/
theorem hartogs_sections [h : Fact (AWZ.Geometry.LiteratureInput.hartogs_sections.{u})] :
    ∀ (K : Type u) [inst : Field K] {U Y : AlgebraicGeometry.Scheme} (sY : Y ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth sY] [CompactSpace ↥Y] (j : U ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j],
  AWZ.Geometry.ComplementCodimensionAtLeastTwo j → ∀ (V : Y.Opens), CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.app j V) :=
  h.out

/-- The cited input `frobenius_extension_given_target`, obtained from an explicit hypothesis. -/
theorem frobenius_extension_given_target [h : Fact (AWZ.Geometry.LiteratureInput.frobenius_extension_given_target.{u})] :
    ∀ (p : ℕ) (K : Type u) [inst : Field K] [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {U Y : AlgebraicGeometry.Scheme} (sY : Y ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth sY]
  [CompactSpace ↥Y] (j : U ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j],
  AWZ.Geometry.ComplementCodimensionAtLeastTwo j →
    ∀ (A : AWZ.Geometry.GlobalFrobeniusLift p K U (CategoryTheory.CategoryStruct.comp j sY)) (B : AWZ.Geometry.FlatWittLift p K Y sY) (f : AWZ.Geometry.FlatWittLift.Hom j A.toFlatWittLift B),
      Nonempty (AWZ.Geometry.GlobalFrobeniusLift p K Y sY) :=
  h.out

/-- The cited input `projective_euler_exists`, obtained from an explicit hypothesis. -/
theorem projective_euler_exists [h : Fact (AWZ.Geometry.LiteratureInput.projective_euler_exists.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ) (a : ℤ), Nonempty (AWZ.Geometry.ProjectiveEulerData K n a) :=
  h.out

/-- The cited input `projective_hodge`, obtained from an explicit hypothesis. -/
theorem projective_hodge [h : Fact (AWZ.Geometry.LiteratureInput.projective_hodge.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ),
  1 ≤ n →
    ∀ (p q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (AWZ.Geometry.projectiveSpaceOver K n).left) p q = if p = q ∧ p ≤ n then 1 else 0 :=
  h.out

/-- The cited input `projective_positive_twist`, obtained from an explicit hypothesis. -/
theorem projective_positive_twist [h : Fact (AWZ.Geometry.LiteratureInput.projective_positive_twist.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ), 1 ≤ n → ∀ (a : ℤ), 0 < a → ∀ (p q : ℕ), 0 < q → AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n a) p q = 0 :=
  h.out

/-- The cited input `hodge_kunneth_multi`, obtained from an explicit hypothesis. -/
theorem hodge_kunneth_multi [h : Fact (AWZ.Geometry.LiteratureInput.hodge_kunneth_multi.{u})] :
    ∀ (K : Type u) [Field K] {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ) (p q : ℕ),
    AWZ.Geometry.hodgeNumber K (AWZ.Geometry.multiprojectiveOver K m) (AWZ.Geometry.multiTwist K m a) p q =
      ∑ e : AWZ.Geometry.DegreeAllocation r p, ∑ t : AWZ.Geometry.DegreeAllocation r q,
        ∏ i, AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m i))
          (AWZ.Geometry.projectiveTwist K (m i) (a i)) (e.val i) (t.val i) :=
  h.out

/-- The cited input `multiTwist_ample`, obtained from an explicit hypothesis. -/
theorem multiTwist_ample [h : Fact (AWZ.Geometry.LiteratureInput.multiTwist_ample.{u})] :
    ∀ (K : Type u) [inst : Field K] {r : ℕ} (m : Fin r → ℕ) (a : Fin r → ℤ), (∀ (i : Fin r), 0 < a i) → (TauCeti.AlgebraicGeometry.LineBundleClass.mk (AWZ.Geometry.multiTwist K m a)).IsAmple :=
  h.out

/-- The cited input `projective_line_nonnegative`, obtained from an explicit hypothesis. -/
theorem projective_line_nonnegative [h : Fact (AWZ.Geometry.LiteratureInput.projective_line_nonnegative.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ), 1 ≤ n → ∀ (a q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n (↑a : ℤ)) 0 q = if q = 0 then (n + a).choose n else 0 :=
  h.out

/-- The cited input `projective_line_negative`, obtained from an explicit hypothesis. -/
theorem projective_line_negative [h : Fact (AWZ.Geometry.LiteratureInput.projective_line_negative.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ),
  1 ≤ n → ∀ a < 0, ∀ (q : ℕ), AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K n) (AWZ.Geometry.projectiveTwist K n a) 0 q = if q = n then (-a - 1).toNat.choose n else 0 :=
  h.out

/-- The cited input `hodge_kunneth_binary`, obtained from an explicit hypothesis. -/
theorem hodge_kunneth_binary [h : Fact (AWZ.Geometry.LiteratureInput.hodge_kunneth_binary.{u})] :
    ∀ (K : Type u) [inst : Field K] (m : Fin 2 → ℕ) (a : Fin 2 → ℤ) (p q : ℕ),
  AWZ.Geometry.hodgeNumber K (AWZ.Geometry.multiprojectiveOver K m) (AWZ.Geometry.multiTwist K m a) p q =
    ∑ i ∈ Finset.range (p + 1),
      ∑ j ∈ Finset.range (q + 1),
        AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m 0)) (AWZ.Geometry.projectiveTwist K (m 0) (a 0)) i j *
          AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K (m 1)) (AWZ.Geometry.projectiveTwist K (m 1) (a 1)) (p - i) (q - j) :=
  h.out

/-- The cited input `projective_tangent_euler_exists`, obtained from an explicit hypothesis. -/
theorem projective_tangent_euler_exists [h : Fact (AWZ.Geometry.LiteratureInput.projective_tangent_euler_exists.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ) (a : ℤ), Nonempty (AWZ.Geometry.ProjectiveTangentEulerData K n a) :=
  h.out

/-- The cited input `tangent_kunneth_binary`, obtained from an explicit hypothesis. -/
theorem tangent_kunneth_binary [h : Fact (AWZ.Geometry.LiteratureInput.tangent_kunneth_binary.{u})] :
    ∀ (K : Type u) [inst : Field K] (m : ℕ) (a b : ℤ) (q : ℕ),
  Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (AWZ.Geometry.ambientTangentTwistBundle K ![1, m] ![a, b]).obj q) =
    ∑ j ∈ Finset.range (q + 1),
      (AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K 1) (AWZ.Geometry.projectiveTwist K 1 (a + 2)) 0 j *
          AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K m) (AWZ.Geometry.projectiveTwist K m b) 0 (q - j) +
        AWZ.Geometry.hodgeNumber K (AWZ.Geometry.projectiveSpaceOver K 1) (AWZ.Geometry.projectiveTwist K 1 a) 0 j *
          Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (AWZ.Geometry.projectiveTangentTwistBundle K m b).obj (q - j))) :=
  h.out

/-- The cited input `tangent_normal_exists`, obtained from an explicit hypothesis. -/
theorem tangent_normal_exists [h : Fact (AWZ.Geometry.LiteratureInput.tangent_normal_exists.{u})] :
    ∀ (K : Type u) [inst : Field K] {r : ℕ} {m d : Fin r → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d) (a : Fin r → ℤ), Nonempty (H.TangentNormalData a) :=
  h.out

/-- The cited input `adjunction_exterior_tangent`, obtained from an explicit hypothesis. -/
theorem adjunction_exterior_tangent [h : Fact (AWZ.Geometry.LiteratureInput.adjunction_exterior_tangent.{u})] :
    ∀ (K : Type u) [inst : Field K] {r : ℕ} {m d : Fin r → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
  2 ≤ ∑ i : Fin r, m i →
    ∀ (a : Fin r → ℤ),
      Nonempty (AWZ.Geometry.bottSheaf (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H) (∑ i : Fin r, m i - 2) (H.twist a) ≅ (H.tangentTwistBundle fun (i : Fin r) => a i + (↑(d i) : ℤ) - (↑(m i) : ℤ) - 1).obj) :=
  h.out

/-- The cited input `bott_vanishing_iso`, obtained from an explicit hypothesis. -/
theorem bott_vanishing_iso [h : Fact (AWZ.Geometry.LiteratureInput.bott_vanishing_iso.{u})] :
    ∀ (K : Type u) [inst : Field K] {X Y : AlgebraicGeometry.Scheme} (sX : X ⟶ AWZ.Geometry.fieldBase K) (sY : Y ⟶ AWZ.Geometry.fieldBase K) (e : X ≅ Y),
  CategoryTheory.CategoryStruct.comp e.hom sY = sX → (AWZ.Geometry.BottVanishing sX ↔ AWZ.Geometry.BottVanishing sY) :=
  h.out

/-- The cited input `binary_hypersurface_presentation`, obtained from an explicit hypothesis. -/
theorem binary_hypersurface_presentation [h : Fact (AWZ.Geometry.LiteratureInput.binary_hypersurface_presentation.{u})] :
    ∀ (K : Type u) [inst : Field K] {m d : Fin 2 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d) (i j : Fin 2),
  i ≠ j →
    m i = 1 →
      ∃ (H' : AWZ.Geometry.MultiprojectiveHypersurface K ![1, m j] ![d i, d j]) (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.MultiprojectiveHypersurface.scheme K H'),
        CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H') = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H :=
  h.out

/-- The cited input `ordinary_hypersurface_not_bott`, obtained from an explicit hypothesis. -/
theorem ordinary_hypersurface_not_bott [h : Fact (AWZ.Geometry.LiteratureInput.ordinary_hypersurface_not_bott.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
  4 ≤ m 0 → 2 ≤ d 0 → ¬AWZ.Geometry.BottVanishing (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H) :=
  h.out

/-- The cited input `toric_bott`, obtained from an explicit hypothesis. -/
theorem toric_bott [h : Fact (AWZ.Geometry.LiteratureInput.toric_bott.{u})] :
    ∀ (K : Type u) [inst : Field K] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth s] [AlgebraicGeometry.IsProper s], AWZ.Geometry.IsToric s → AWZ.Geometry.BottVanishing s :=
  h.out

/-- The cited input `toric_frobenius_liftable`, obtained from an explicit hypothesis. -/
theorem toric_frobenius_liftable [h : Fact (AWZ.Geometry.LiteratureInput.toric_frobenius_liftable.{u})] :
    ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K),
  AWZ.Geometry.IsToric s → AWZ.Geometry.GloballyFLiftable p K X s :=
  h.out

/-- The cited input `frobenius_liftable_bott`, obtained from an explicit hypothesis. -/
theorem frobenius_liftable_bott [h : Fact (AWZ.Geometry.LiteratureInput.frobenius_liftable_bott.{u})] :
    ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} (s : X ⟶ AWZ.Geometry.fieldBase K) [AlgebraicGeometry.Smooth s]
  [AlgebraicGeometry.IsProper s], AWZ.Geometry.GloballyFLiftable p K X s → AWZ.Geometry.BottVanishing s :=
  h.out

/-- The cited input `p1_line_atlas`, obtained from an explicit hypothesis. -/
theorem p1_line_atlas [h : Fact (AWZ.Geometry.LiteratureInput.p1_line_atlas.{u})] :
    ∀ (K : Type u) [inst : Field K] (a : ℤ), Nonempty (AWZ.Geometry.P1LineAtlas K a) :=
  h.out

/-- The cited input `bidegree_one_linear_presentation`, obtained from an explicit hypothesis. -/
theorem bidegree_one_linear_presentation [h : Fact (AWZ.Geometry.LiteratureInput.bidegree_one_linear_presentation.{u})] :
    ∀ (K : Type u) [inst : Field K] {m d : Fin 2 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
  m 0 = 1 →
    d 1 = 1 →
      ∃ (φ : AWZ.Geometry.P1LinearMap K (m 1) (↑(d 0) : ℤ)),
        φ ≠ 0 ∧
          ∃ (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.linearFamilyScheme K φ),
            CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.linearFamilyStructureMap K φ) = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H :=
  h.out

/-- The cited input `bundle_row_epi_iff`, obtained from an explicit hypothesis. -/
theorem bundle_row_epi_iff [h : Fact (AWZ.Geometry.LiteratureInput.bundle_row_epi_iff.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {n : ℕ} {a : ℤ} (A : AWZ.Geometry.P1LineAtlas K a) (φ : AWZ.Geometry.P1LinearMap K n a),
  CategoryTheory.Epi φ.hom ↔
    (∀ (t : K), ∃ (i : Fin (n + 1)), Polynomial.eval t (AWZ.Geometry.coefficientOnChart K A.first φ i) ≠ 0) ∧ ∀ (t : K), ∃ (i : Fin (n + 1)), Polynomial.eval t (AWZ.Geometry.coefficientOnChart K A.second φ i) ≠ 0 :=
  h.out

/-- The cited input `smooth_linear_family_raw_jacobian`, obtained from an explicit hypothesis. -/
theorem smooth_linear_family_raw_jacobian [h : Fact (AWZ.Geometry.LiteratureInput.smooth_linear_family_raw_jacobian.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a),
  φ ≠ 0 →
    ∀ (C : AWZ.Geometry.P1LineChart K a) [AlgebraicGeometry.Smooth (AWZ.Geometry.linearFamilyStructureMap K φ)] (t : K) (y : Fin (n + 1) → K),
      y ≠ 0 →
        (MvPolynomial.eval fun (z : Option (Fin (n + 1))) => z.elim t y : MvPolynomial (Option (Fin (n + 1))) K → K) (AWZ.linearFamilyEquation (AWZ.Geometry.coefficientOnChart K C φ)) = 0 →
          ∃ (j : Option (Fin (n + 1))),
            (MvPolynomial.eval fun (z : Option (Fin (n + 1))) => z.elim t y : MvPolynomial (Option (Fin (n + 1))) K → K)
                ((MvPolynomial.pderiv j : MvPolynomial (Option (Fin (n + 1))) K → MvPolynomial (Option (Fin (n + 1))) K) (AWZ.linearFamilyEquation (AWZ.Geometry.coefficientOnChart K C φ))) ≠
              0 :=
  h.out

/-- The cited input `linear_quotient_locally_free`, obtained from an explicit hypothesis. -/
theorem linear_quotient_locally_free [h : Fact (AWZ.Geometry.LiteratureInput.linear_quotient_locally_free.{u})] :
    ∀ (K : Type u) [inst : Field K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a) [CategoryTheory.Epi φ.hom],
  AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree (AWZ.Geometry.projectiveSpace K 1) (AWZ.Geometry.linearFamilyQuotient K φ).obj :=
  h.out

/-- The cited input `linear_quotient_rank`, obtained from an explicit hypothesis. -/
theorem linear_quotient_rank [h : Fact (AWZ.Geometry.LiteratureInput.linear_quotient_rank.{u})] :
    ∀ (K : Type u) [inst : Field K] {n : ℕ} {a : ℤ} (φ : AWZ.Geometry.P1LinearMap K n a) [CategoryTheory.Epi φ.hom]
  (hE : AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree (AWZ.Geometry.projectiveSpace K 1) (AWZ.Geometry.linearFamilyQuotient K φ).obj) (x : ↥(AWZ.Geometry.projectiveSpace K 1)),
  (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank { obj := (AWZ.Geometry.linearFamilyQuotient K φ).obj, property := hE } : ↥(AWZ.Geometry.projectiveSpace K 1) → ℕ) x = n :=
  h.out

/-- The cited input `p1_vector_bundle_splits`, obtained from an explicit hypothesis. -/
theorem p1_vector_bundle_splits [h : Fact (AWZ.Geometry.LiteratureInput.p1_vector_bundle_splits.{u})] :
    ∀ (K : Type u) [inst : Field K] (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (AWZ.Geometry.projectiveSpace K 1)) (n : ℕ),
  (∀ (x : ↥(AWZ.Geometry.projectiveSpace K 1)), (E.rank : ↥(AWZ.Geometry.projectiveSpace K 1) → ℕ) x = n) → ∃ (a : Fin n → ℤ), Nonempty (E ≅ AWZ.Geometry.p1SplitBundle K n a) :=
  h.out

/-- The cited input `split_p1_projective_bundle_toric`, obtained from an explicit hypothesis. -/
theorem split_p1_projective_bundle_toric [h : Fact (AWZ.Geometry.LiteratureInput.split_p1_projective_bundle_toric.{u})] :
    ∀ (K : Type u) [inst : Field K] (n : ℕ),
  1 ≤ n →
    ∀ (a : Fin n → ℤ),
      AWZ.Geometry.IsToric
        (CategoryTheory.CategoryStruct.comp
          ((AWZ.Geometry.projectiveSpace K 1).projectiveBundleToBase ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent (AWZ.Geometry.projectiveSpace K 1)).obj (AWZ.Geometry.p1SplitBundle K n a)))
          (AWZ.Geometry.projectiveSpaceOver K 1).hom) :=
  h.out

/-- The cited input `toric_iso`, obtained from an explicit hypothesis. -/
theorem toric_iso [h : Fact (AWZ.Geometry.LiteratureInput.toric_iso.{u})] :
    ∀ (K : Type u) [inst : Field K] {X Y : AlgebraicGeometry.Scheme} (sX : X ⟶ AWZ.Geometry.fieldBase K) (sY : Y ⟶ AWZ.Geometry.fieldBase K) (e : X ≅ Y),
  CategoryTheory.CategoryStruct.comp e.hom sY = sX → (AWZ.Geometry.IsToric sX ↔ AWZ.Geometry.IsToric sY) :=
  h.out

/-- The cited input `ordinary_hyperplane_toric`, obtained from an explicit hypothesis. -/
theorem ordinary_hyperplane_toric [h : Fact (AWZ.Geometry.LiteratureInput.ordinary_hyperplane_toric.{u})] :
    ∀ (K : Type u) [inst : Field K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d), 1 ≤ m 0 → d 0 = 1 → AWZ.Geometry.IsToric (AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H) :=
  h.out

/-- The cited input `ordinary_hyperplane_model`, obtained from an explicit hypothesis. -/
theorem ordinary_hyperplane_model [h : Fact (AWZ.Geometry.LiteratureInput.ordinary_hyperplane_model.{u})] :
    ∀ (K : Type u) [inst : Field K] {m d : Fin 1 → ℕ} (H : AWZ.Geometry.MultiprojectiveHypersurface K m d),
  1 ≤ m 0 →
    d 0 = 1 →
      ∃ (e : AWZ.Geometry.MultiprojectiveHypersurface.scheme K H ≅ AWZ.Geometry.projectiveSpace K (m 0 - 1)),
        CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.projectiveSpaceOver K (m 0 - 1)).hom = AWZ.Geometry.MultiprojectiveHypersurface.structureMap K H :=
  h.out

/-- The cited input `standard_point_blowup_smooth`, obtained from an explicit hypothesis. -/
theorem standard_point_blowup_smooth [h : Fact (AWZ.Geometry.LiteratureInput.standard_point_blowup_smooth.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → AlgebraicGeometry.SmoothOfRelativeDimension d (AWZ.Geometry.standardPointBlowupStructureMap K d) :=
  h.out

/-- The cited input `standard_point_blowup_proper`, obtained from an explicit hypothesis. -/
theorem standard_point_blowup_proper [h : Fact (AWZ.Geometry.LiteratureInput.standard_point_blowup_proper.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → AlgebraicGeometry.IsProper (AWZ.Geometry.standardPointBlowupStructureMap K d) :=
  h.out

/-- The cited input `standard_point_blowup_nonempty`, obtained from an explicit hypothesis. -/
theorem standard_point_blowup_nonempty [h : Fact (AWZ.Geometry.LiteratureInput.standard_point_blowup_nonempty.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → Nonempty ↥(AWZ.Geometry.standardPointBlowup K d) :=
  h.out

/-- The cited input `standard_exceptional_cartier`, obtained from an explicit hypothesis. -/
theorem standard_exceptional_cartier [h : Fact (AWZ.Geometry.LiteratureInput.standard_exceptional_cartier.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier :=
  h.out

/-- The cited input `standard_exceptional_smooth`, obtained from an explicit hypothesis. -/
theorem standard_exceptional_smooth [h : Fact (AWZ.Geometry.LiteratureInput.standard_exceptional_smooth.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ),
  2 ≤ d → ∀ (i : Option (Fin (d + 1))), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp (AWZ.Geometry.standardExceptionalIdeal K d i).subschemeι (AWZ.Geometry.standardPointBlowupStructureMap K d)) :=
  h.out

/-- The cited input `standard_exceptional_disjoint`, obtained from an explicit hypothesis. -/
theorem standard_exceptional_disjoint [h : Fact (AWZ.Geometry.LiteratureInput.standard_exceptional_disjoint.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ), 2 ≤ d → Pairwise fun (i j : Option (Fin (d + 1))) => Disjoint (AWZ.Geometry.standardExceptionalIdeal K d i).support (AWZ.Geometry.standardExceptionalIdeal K d j).support :=
  h.out

/-- The cited input `standard_exceptional_negative`, obtained from an explicit hypothesis. -/
theorem standard_exceptional_negative [h : Fact (AWZ.Geometry.LiteratureInput.standard_exceptional_negative.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ),
  2 ≤ d →
    ∀ (hE : ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier) (i : Option (Fin (d + 1))) (q : ℕ),
      1 ≤ q → ¬AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.divisorNormalClass (AWZ.Geometry.standardExceptionalIdeal K d i) (hE i) ^ (↑q : ℤ)) :=
  h.out

/-- The cited input `standard_point_blowup_canonical`, obtained from an explicit hypothesis. -/
theorem standard_point_blowup_canonical [h : Fact (AWZ.Geometry.LiteratureInput.standard_point_blowup_canonical.{u})] :
    ∀ (K : Type u) [Field K] (d : ℕ), 2 ≤ d →
    ∀ [AlgebraicGeometry.SmoothOfRelativeDimension d (AWZ.Geometry.standardPointBlowupStructureMap K d)]
      (hE : ∀ i, (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier),
    TauCeti.AlgebraicGeometry.LineBundleClass.mk (AWZ.Geometry.standardBlowupCanonicalBundle K d) =
      AWZ.Geometry.standardBlowupHyperplaneClass K d ^ (-(d : ℤ) - 1) *
        ∏ i, AWZ.Geometry.standardExceptionalClass K d i (hE i) ^ (-((d : ℤ) - 1)) :=
  h.out

/-- The cited input `standard_blowup_polynomial_sections`, obtained from an explicit hypothesis. -/
theorem standard_blowup_polynomial_sections [h : Fact (AWZ.Geometry.LiteratureInput.standard_blowup_polynomial_sections.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ),
  2 ≤ d →
    ∀ (hE : ∀ (i : Option (Fin (d + 1))), (AWZ.Geometry.standardExceptionalIdeal K d i).IsEffectiveCartier) (D : ℕ) (m : Option (Fin (d + 1)) → ℕ),
      AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.standardBlowupPolynomialClass K d D hE m) →
        ∃ (G : MvPolynomial (Fin (d + 1)) K), G ≠ 0 ∧ G.IsHomogeneous D ∧ (∀ (i : Fin (d + 1)), G ∈ AWZ.coordinatePointIdeal i ^ m (Option.some i)) ∧ G ∈ AWZ.diagonalPointIdeal ^ m Option.none :=
  h.out

/-- The cited input `projective_frame_blowup_model`, obtained from an explicit hypothesis. -/
theorem projective_frame_blowup_model [h : Fact (AWZ.Geometry.LiteratureInput.projective_frame_blowup_model.{u})] :
    ∀ (K : Type u) [inst : Field K] (d : ℕ),
  2 ≤ d →
    ∀ (Q : Fin (d + 2) → Fin (d + 1) → K),
      AWZ.Geometry.InGeneralLinearPosition K d Q →
        ∃ (e : AWZ.Geometry.pointBlowup K d Q ≅ AWZ.Geometry.standardPointBlowup K d),
          CategoryTheory.CategoryStruct.comp e.hom (AWZ.Geometry.standardPointBlowupStructureMap K d) = AWZ.Geometry.pointBlowupStructureMap K d Q :=
  h.out

/-- The cited input `negative_divisors_compatible_section`, obtained from an explicit hypothesis. -/
theorem negative_divisors_compatible_section [h : Fact (AWZ.Geometry.LiteratureInput.negative_divisors_compatible_section.{u, v})] :
    ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] {X : AlgebraicGeometry.Scheme} [Nonempty ↥X] (s : X ⟶ AWZ.Geometry.fieldBase K) (n : ℕ)
  [AlgebraicGeometry.SmoothOfRelativeDimension n s] [AlgebraicGeometry.IsProper s] (ω : TauCeti.AlgebraicGeometry.InvertibleSheaf X),
  Nonempty (ω.obj ≅ TauCeti.AlgebraicGeometry.differentialForms K s n) →
    ∀ {ι : Type v} [inst_6 : Fintype ι] (J : ι → X.IdealSheafData) (hJ : ∀ (i : ι), (J i).IsEffectiveCartier),
      (∀ (i : ι), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp (J i).subschemeι s)) →
        (Pairwise fun (i j : ι) => Disjoint (J i).support (J j).support) →
          (∀ (i : ι) (q : ℕ), 1 ≤ q → q ≤ p → ¬AWZ.Geometry.HasNonzeroSectionClass (AWZ.Geometry.divisorNormalClass (J i) (hJ i) ^ (↑q : ℤ))) →
            AWZ.Geometry.GloballyFLiftable p K X s →
              AWZ.Geometry.HasNonzeroSectionClass (TauCeti.AlgebraicGeometry.LineBundleClass.mk ω ^ (1 - (↑p : ℤ)) * ∏ i : ι, TauCeti.AlgebraicGeometry.LineBundleClass.mk (hJ i).toInvertibleSheaf ^ ((↑p : ℤ) - 1)) :=
  h.out

/-- The cited input `standard_blowup_lift_baseChange`, obtained from an explicit hypothesis. -/
theorem standard_blowup_lift_baseChange [h : Fact (AWZ.Geometry.LiteratureInput.standard_blowup_lift_baseChange.{u})] :
    ∀ (K : Type u) [inst : Field K] (p : ℕ) [inst_1 : Fact (Nat.Prime p)] [inst_2 : CharP K p] [hPerfect : PerfectRing K p] (L : Type u) [inst_3 : Field L] [Algebra K L] [inst_5 : CharP L p] [PerfectRing L p] (d : ℕ),
  AWZ.Geometry.GloballyFLiftable p K (AWZ.Geometry.standardPointBlowup K d) (AWZ.Geometry.standardPointBlowupStructureMap K d) →
    AWZ.Geometry.GloballyFLiftable p L (AWZ.Geometry.standardPointBlowup L d) (AWZ.Geometry.standardPointBlowupStructureMap L d) :=
  h.out

/-- The cited input `point_blowup_trace_splitting`, obtained from an explicit hypothesis. -/
theorem point_blowup_trace_splitting [h : Fact (AWZ.Geometry.LiteratureInput.point_blowup_trace_splitting.{u})] :
    ∀ (p : ℕ) (K : Type u) [inst : Field K] [Fact (Nat.Prime p)] [CharP K p] [PerfectRing K p] (d : ℕ),
  2 ≤ d →
    ∀ (G : MvPolynomial (Fin (d + 1)) K),
      G.IsHomogeneous ((d + 1) * (p - 1)) →
        (∀ (i : Fin (d + 1)), G ∈ AWZ.coordinatePointIdeal i ^ ((d - 1) * (p - 1))) →
          G ∈ AWZ.diagonalPointIdeal ^ ((d - 1) * (p - 1)) →
            (G.coeff : (Fin (d + 1) →₀ ℕ) → K) (AWZ.equalExponent (d + 1) (p - 1)) = 1 → Nonempty (AWZ.Geometry.FrobeniusSplitting p (AWZ.Geometry.standardPointBlowup K d)) :=
  h.out

/-- The cited input `configuration_quotient_smooth`, obtained from an explicit hypothesis. -/
theorem configuration_quotient_smooth [h : Fact (AWZ.Geometry.LiteratureInput.configuration_quotient_smooth.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m), AlgebraicGeometry.Smooth (AWZ.Geometry.configurationQuotientStructureMap K W.weight) :=
  h.out

/-- The cited input `configuration_quotient_proper`, obtained from an explicit hypothesis. -/
theorem configuration_quotient_proper [h : Fact (AWZ.Geometry.LiteratureInput.configuration_quotient_proper.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m), AlgebraicGeometry.IsProper (AWZ.Geometry.configurationQuotientStructureMap K W.weight) :=
  h.out

/-- The cited input `ricci_light_common_open`, obtained from an explicit hypothesis. -/
theorem ricci_light_common_open [h : Fact (AWZ.Geometry.LiteratureInput.ricci_light_common_open.{u})] :
    ∀ (K : Type u) [inst : Field K] [IsAlgClosed K] {m : ℕ} (W : AWZ.Geometry.ConfigurationPolarization m),
  1 ≤ m →
    (∀ (I : Finset (Fin (m + 4))), W.total < 2 * ∑ i ∈ I, W.weight i → 3 ≤ I.card) →
      Nonempty (AWZ.Geometry.CommonOpenComparison (AWZ.Geometry.configurationQuotientStructureMap K W.weight) (AWZ.Geometry.standardPointBlowupStructureMap K (m + 1))) :=
  h.out

/-- The cited input `polynomial_multigraded_iff_torus_character`, obtained from an explicit hypothesis. -/
theorem polynomial_multigraded_iff_torus_character [h : Fact (AWZ.Geometry.LiteratureInput.polynomial_multigraded_iff_torus_character.{u, v, w})] :
    ∀ (R : Type u) [inst : CommRing R] {ι : Type v} {σ : Type w} [inst_1 : Fintype ι] [DecidableEq ι] (w : σ → ι → ℕ) (deg : ι → ℕ) (f : MvPolynomial σ R),
  MvPolynomial.IsWeightedHomogeneous w f deg ↔
    ∀ (S : Type u) [inst_3 : CommRing S] [inst_4 : Algebra R S] (t : ι → Sˣ) (x : σ → S),
      (MvPolynomial.aeval fun (i : σ) => (∏ j : ι, (↑(t j) : S) ^ w i j) * x i : MvPolynomial σ R → S) f = (∏ j : ι, (↑(t j) : S) ^ deg j) * (MvPolynomial.aeval x : MvPolynomial σ R → S) f :=
  h.out

/-- The cited input `sl2_invariant_gl2_character`, obtained from an explicit hypothesis. -/
theorem sl2_invariant_gl2_character [h : Fact (AWZ.Geometry.LiteratureInput.sl2_invariant_gl2_character.{u})] :
    ∀ (R : Type u) [inst : CommRing R] {n : ℕ} (f : AWZ.Geometry.ConfigurationPolynomial R n) (h : ℕ),
  MvPolynomial.IsHomogeneous f (2 * h) →
    AWZ.Geometry.IsConfigurationInvariant R f →
      ∀ {S : Type u} [inst_1 : CommRing S] [inst_2 : Algebra R S] (a b c d : S),
        IsUnit (a * d - b * c) →
          ∀ (x y : Fin n → S),
            (AWZ.Geometry.configurationEval R (fun (i : Fin n) => a * x i + b * y i) fun (i : Fin n) => c * x i + d * y i : AWZ.Geometry.ConfigurationPolynomial R n → S) f =
              (a * d - b * c) ^ h * (AWZ.Geometry.configurationEval R x y : AWZ.Geometry.ConfigurationPolynomial R n → S) f :=
  h.out

/-- The cited input `monomial_slice_proj_toric`, obtained from an explicit hypothesis. -/
theorem monomial_slice_proj_toric [h : Fact (AWZ.Geometry.LiteratureInput.monomial_slice_proj_toric.{u})] :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] {m : ℕ}
    (W : AWZ.Geometry.ConfigurationPolarization m),
    (∀ i, 0 < AWZ.Geometry.sliceDegree W i) →
    AWZ.Geometry.sliceDegree W 0 + AWZ.Geometry.sliceDegree W 1 =
      ∑ l : Fin (m + 2), AWZ.Geometry.sliceDegree W l.succ.succ →
    AWZ.Geometry.IsToric (AWZ.Geometry.sliceQuotientStructureMap K W) :=
  h.out

/-- The cited input `collision_stratum_height`, obtained from an explicit hypothesis. -/
theorem collision_stratum_height [h : Fact (AWZ.Geometry.LiteratureInput.collision_stratum_height.{u})] :
    ∀ (K : Type u) [inst : Field K] {n : ℕ} (I : Finset (Fin n)),
  I.Nonempty → ∀ x ∈ AWZ.Geometry.configurationStratum K I, (↑(I.card - 1) : WithBot ℕ∞) ≤ ringKrullDim (↑((AWZ.Geometry.configurationAmbient K n).presheaf.stalk x) : Type u) :=
  h.out

/-- The cited input `collision_stratum_generic_height`, obtained from an explicit hypothesis. -/
theorem collision_stratum_generic_height [h : Fact (AWZ.Geometry.LiteratureInput.collision_stratum_generic_height.{u})] :
    ∀ (K : Type u) [inst : Field K] {n : ℕ} (I : Finset (Fin n)),
  I.Nonempty → ∃ x ∈ AWZ.Geometry.configurationStratum K I, ringKrullDim (↑((AWZ.Geometry.configurationAmbient K n).presheaf.stalk x) : Type u) = (↑(I.card - 1) : WithBot ℕ∞) :=
  h.out

end AWZ.Geometry.External

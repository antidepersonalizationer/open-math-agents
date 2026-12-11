# Conditional formalization of Main Theorems A and B

Companion to [Global Frobenius liftability for multiprojective hypersurfaces
and GIT quotients of (P¹)ⁿ, Hexagon 2612.01278v1](https://hexagonmath.org/2612.01278).

This project proves **conditional versions** of the manuscript's two main
theorems. The 54 literature inputs are explicit fields of the proposition
`AWZ.Geometry.LiteratureHypotheses`. The project neither proves that this
proposition is inhabited nor asserts it as an axiom. Each result that uses
these inputs has an explicit typeclass parameter in its statement.

The proof development contains no `sorry` or custom axioms. The six main
statements and eight auxiliary proposition-valued statement obligations
in `Challenge.lean` have deliberate `sorry` placeholders.
The resulting proof is therefore not an unconditional formal proof of the
paper or of its cited literature. Consistency, applicability and fidelity of
the 54 mathematical inputs still require mathematical assessment.

## Compared statements

All names below are in `AWZ.Geometry`, unless qualified otherwise.

| Lean declaration | Mathematical content |
| --- | --- |
| `MultiprojectiveHypersurface.hypersurface_classification` | Theorem A in every characteristic: for a smooth hypersurface of strictly positive multidegree in a product of positive-dimensional projective spaces, with ambient dimension at least four, Bott vanishing, toricity and the listed multidegrees are equivalent. |
| `MultiprojectiveHypersurface.hypersurface_frobenius_classification` | The positive-characteristic part of A: global Frobenius liftability is equivalent to toricity and the same degree list. |
| `MultiprojectiveHypersurface.bidegree_one_split_scroll` | The geometric description in A: the bidegree-one cases are projective bundles of split vector bundles on P¹, with the isomorphism respecting their structure maps. |
| `configuration_full_classification` | Theorem B(1): the admissible configuration quotient is Frobenius split; liftability, toricity, the heavy-pair inequality and codimension one of the unstable complement are equivalent. |
| `four_label_heavy` | The four-label boundary case of B(1). This is a finite weight argument and needs no literature-hypothesis parameter. |
| `point_blowup_theorem` | Theorem B(2): blowing up Pᵈ at d+2 points in general linear position, d≥2, gives a Frobenius split but nonliftable, nontoric variety. The formal statement works over a perfect field of positive characteristic, hence in particular over the algebraically closed fields of the paper. |

The definitions use schemes, sheaves, Witt vectors, relative differentials,
sheaf cohomology, torus actions, invariant graded rings and blowups from the
pinned libraries. Bott vanishing, toricity and liftability are not defined
by the classifications to be proved. `Challenge.lean` repeats the actual
statement definitions independently of the proof modules, and imports only
Lean, Mathlib and Tau Ceti. `AWZDefinitions.lean` supplies the same definitions
to the proof development. Comparator is configured to compare all six results
and their transitively referenced definitions, including the geometric predicates.
There are no missing definition bodies for a solver to fill.

The eight auxiliary obligations are already proved in `AWZDefinitions.lean`
and are also compared by Comparator. They are not additional mathematical
hypotheses: `projective_smooth` and `multiprojective_smooth` prove smoothness;
`configurationSectionGraded` and `sliceSectionGraded` prove closure of the
gradings; `configurationSubmoduleAddSubgroup` and `sliceSubmoduleAddSubgroup`
record additive closure; `configurationProjection_over` proves compatibility
with the base; and `configurationCollisionMap_closed` proves that the
collision immersion is closed. Their full types are listed in
[statement-proof-obligations.json](statement-proof-obligations.json).
Only proofs are placeholders in Challenge; the geometric data and definitions
are fully specified there. Solution supplies every one of these proofs.

## Literature assumptions and scope

[external-references.json](external-references.json) maps every field to its
source, URL and intended scope. `ExternalInputs.lean` projects those fields;
it contains no proof admission. The assumptions include projective-space
cohomology and Künneth formulae, the standard implications between toricity,
Bott vanishing and liftability, geometric presentations, Ricci's configuration
chamber comparisons, and canonical lifting/extension results.

Bundling the inputs uniformly is convenient but adds all 54 hypotheses to
each signature requiring the bundle, even when its proof uses fewer fields.
The second and third universe parameters are zero in the main-theorem
instances, because the indexing types there are finite types.

Scope is restricted to Main Theorems A/B and their dependencies. In particular,
the separate integral Plücker-chart construction is not formalized here:
the configuration comparison is an explicit literature input. The manuscript's
corollaries, zero-degree extension and remaining discussion are outside this
release. No claim is made to have closed their formalization obligations.

## Reproducibility

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`.
- Tau Ceti: `a802e1ff5d104bc19cc1fa2dd99cf19f3d89fc03`.
- `lake-manifest.json` pins all transitive Git dependencies.
- Build: `lake build`; compare: `lake comparator --config comparator.json`.
- `comparator.json` permits only `propext`, `Quot.sound`, `Classical.choice`.
- The Palomar workflow is pinned to
  `e54accd4d2753bddebc7a485cad6f6ca73ec6df5` and runs the full mechanical
  preflight, including the independent kernel checks required by that pipeline.

The proof sources, the local compilation report and the transitive axiom
census are included in this snapshot. A local check is not a Palomar
registration; any registry claim must be supported by an actual public entry.

## Authorship, review and reuse

The mathematical manuscript and Lean development were primarily AI generated
under zihan xiang's direction, using Codex and earlier Gemini/Antigravity work.
The contributor has not claimed to understand or personally check the full
proofs. AI audits and kernel checks do not constitute human mathematical
review. No independent human peer review is claimed.

The work is offered as mathematical research data. The contributor accepts
responsibility for correcting identified errors in these data and can provide
more detailed original dialogue records to interested researchers. This
description does not assign scholarly credit to unspecified future authors.

The earlier release at
[`7ad730aa31eeb5e6572719db71930fdffde0f87b`](https://github.com/antidepersonalizationer/open-math-agents/tree/7ad730aa31eeb5e6572719db71930fdffde0f87b/awz-frobenius-liftability)
used 54 admitted external theorems. This version replaces them by explicit
assumptions and ports the dependency closure to the module system. It does
not claim that changing the packaging proves the literature inputs.

The project is Apache-2.0. The two adapted DeepMind PaperLib excerpts and
Tau Ceti adaptations retain their source credits and notices; see
[NOTICE](NOTICE) and [third-party/](third-party/).

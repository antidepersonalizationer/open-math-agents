# Lean formalization of Main Theorems A and B

Companion code for *Global Frobenius liftability for multiprojective
hypersurfaces and GIT quotients of (P^1)^n*.

**Scope: the two main theorems and their dependencies.** This release does
not claim to formalize every argument or corollary in the 17-page manuscript.
The proof terms use actual schemes, sheaves, Witt liftings, cohomology and
torus actions. The classification conditions do not define the geometric
properties being classified.

- Theorem A: positive-multidegree smooth multiprojective hypersurfaces of
  dimension at least three over an algebraically closed field. Bott
  vanishing, toricity and the stated degree list are equivalent; in positive
  characteristic, global Frobenius liftability is also equivalent.
- Theorem B(1): admissible weighted PGL2 configuration quotients are globally
  Frobenius split; liftability and toricity are equivalent to the heavy-pair
  inequality, including the unstable-locus codimension characterization.
- Theorem B(2): the blowup of P^d at d+2 points in general linear position,
  d>=2, is globally Frobenius split and is not Frobenius liftable. The
  formal statement is valid over every perfect field of positive characteristic.

See [the theorem-to-code map](SCOPE.md) and [the Lean entry point](lean/MainTheorems.lean).

## External results and verification

The proofs are relative to **54 individually listed external literature
results**, admitted with `sorry` in the named `External*.lean` modules.
They are listed with their scope in [external-references.json](lean/external-references.json).
There are no paper-internal `sorry` proofs in the published dependency closure.
This is not a formal proof of the cited external literature itself.

For Theorem B, the known field-geometric comparison from Ricci is one of
those external inputs. The manuscript's separate integral Pluecker-chart
proof is outside this release. No complete human verification or independent
peer review is claimed by these machine-check records.

Compiler: Lean 4.37.0-rc1; mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`;
Tau Ceti `a802e1ff5d104bc19cc1fa2dd99cf19f3d89fc03`. The source fingerprints, compiler log,
and transitive axiom audit are in [lean/](lean/).

## Reproduction

From `lean/`, with Lean/elan, Lake and Python 3 available:

```sh
lake update
lake exe cache get
lake build AWZMain
lake env lean MainTheoremsAudit.lean
python verify.py
```

The recorded run used the pinned Lean compiler and locally cached pinned
dependencies. A fresh network bootstrap of these Lake commands has not been
tested. The source-closure manifest records the precise Tau Ceti source
modules used; the audit checks the actual imported declarations.

## Credits and manuscript version

Two checked modules adapt Google DeepMind's public PaperLib source under
Apache-2.0; see [NOTICE](NOTICE) and [third-party/](third-party/). No private
DeepMind proving service is involved. Mathlib and Tau Ceti supply external
formal-library infrastructure.

Mathematical source SHA-256 before disclosure-only updates:
`a115539f962190a501f4b1e06cd9fa3821ad8c80baabae4bc65fad1259cec0a4`.
The mathematical statements and proofs are unchanged by the 12 December
research-purpose/AI-disclosure revision. The paper PDF is not included here.
The updated [AI provenance attachment](ai-provenance/AWZ-AI-provenance.txt)
records the exact current manuscript and signed-PDF fingerprints, the
main-theorem formalization scope, AI contributions, responsibility for
corrections, and availability of detailed source records on request.
No complete raw conversation histories are included.
This is supplementary code and research data, not a verified entry in this
repository's open-problem catalogue.

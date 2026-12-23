# A characterisation of word-representable near-triangulations containing K₄

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

A finite near-triangulation is word-representable exactly when it has no induced odd wheel with rim length at least five and admits a diagonal system. Such a system chooses a perfect matching in each four-clique. If a vertex outside the clique is adjacent to both ends of a chosen edge, it must also be adjacent to at least one of the other two vertices. The matchings of two four-cliques sharing a triangle must share an edge.

A word represents a graph if every vertex occurs and two distinct letters alternate in the subword on those letters exactly when the corresponding vertices are adjacent. For a graph with no four-clique, the matching condition is vacuous. When four-cliques are present, the same edge may constrain the choices in several cliques.

The proof passes through semi-transitive orientations. A drawing uses simple arcs in the real plane, with the entire frontier of every bounded face formed by three edges. The formulation permits cut vertices and disconnected graphs. The Jordan–Schönflies arguments use Álvaro Begué’s Lean development.

## Formal results

The declarations are in the namespace `NearTriangulations`.

| Declaration | Statement |
| --- | --- |
| [`theorem1_5`](NearTriangulations.lean) | Theorem 1.5, diagonal-system characterization |
| [`wordRepresentable_necessity_of_nearTriangulation`](NearTriangulations.lean) | Theorem 1.5, necessity without an explicit finiteness hypothesis |
| [`wordRepresentable_iff_hasSemiTransitiveOrientation`](NearTriangulations/WordOrientation.lean) | Theorem 1.1, the semi-transitive orientation criterion |

The recognition time bound and the separate enumeration of small drawings are outside this comparison.

## Reading the proof

The [diagonal system](NearTriangulations/DiagonalSystem.lean) records the local matching choices. The two directions are proved in [Necessity](NearTriangulations/Necessity.lean) and [Sufficiency](NearTriangulations/Sufficiency.lean). The [plane drawing definitions](NearTriangulations/Plane.lean) specify the topological hypotheses.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](Solution.lean) imports the proofs independently. The [axiom audit](scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 10 November 2026](https://zenodo.org/records/24095957) · [Revised preprint · 12 November 2026](https://zenodo.org/records/24174808)

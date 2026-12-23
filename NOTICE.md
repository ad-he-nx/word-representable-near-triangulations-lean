# Sources and attribution

Adam Henriksson, [A characterisation of word-representable near-triangulations containing K₄](https://zenodo.org/records/24174808), 12 November 2026. [DOI 10.5281/zenodo.24174808](https://doi.org/10.5281/zenodo.24174808). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [near-triangulations-lean_v2.zip](https://zenodo.org/records/24174808/files/near-triangulations-lean_v2.zip?download=1). The [inventory](provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| near_triangulations-v2.pdf | `43e1922f0ad17a5e2cefa48cac88a30c343c0a969542b7ffde65f6a8bdc75808` |
| near-triangulations-lean_v2.zip | `7f6ec834a57eff78756dc2d0134be4951862bb435ec5452b64402b9bbeded6aa` |

## Changes

The original toolchain was Lean 4.32.2. The port uses Lean 4.35.0 with explicit module headers and public imports. The dependency on the Jordan–Schönflies development is supplied as local sources so that the topology arguments and the graph modules can use the same toolchain.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](formalization.yaml) distinguishes that work from the preparation of this repository.

## Third-party sources

Álvaro Begué, [Jordan–Schönflies theorem in Lean](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237). The proof uses the Jordan curve and Jordan–Schönflies theorems. The imported Schoenflies sources are adapted from the pinned Apache-2.0 revision. The port updates the module headers, visibility and Mathlib interfaces. These sources retain the [Apache License 2.0](licenses/Apache-2.0.txt).

# Sources and attribution

Adam Henriksson, [Every non-word-representable graph contains an induced gluing of polygons](paper.pdf), revised 25 December 2026.

The manuscript and the accompanying Lean development are available under [CC BY 4.0](LICENSE). The manuscript contains the references and the disclosure of AI assistance.

## Source material

The reference text is the revised PDF. The [source inventory](provenance/sources.tsv) records the source path and the SHA-256 digests of the original and submitted Lean files. The original [toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) are retained for comparison.

| Reviewed input | SHA-256 |
| --- | --- |
| Every-Non-Word-Representable-Graph-Contains-an-Induced-Gluing-of-Polygons.pdf | `41f7b7e035735576d40a9ebef8be24bb6cbd9852cf525f2ee43ee527c54f5afe` |
| Every-Non-Word-Representable-Graph-Contains-an-Induced-Gluing-of-Polygons.zip | `95ef5a6772b10af369c04faae48293938728f152c67e0e642a498cd460e8da44` |

## Changes for the comparison

The modular proof in `UP0511` was updated from Lean 4.19.0 to Lean 4.35.0. The source files use module headers, public imports and exposed definitions. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) provide the comparison interface. The port updates the integer absolute-value and division lemmas, the treatment of induced embeddings and quotient maps, and the visibility of the finite-search definitions. The independent enumeration reads the adapted paths of the eleven certificates. The census is checked separately from the characterization.

An n-vertex graph is given on Fin n. Signed multiplicities encode the direction of traversal and the positive number of copies. Every vertex of the induced graph must occur as a corner. The examples, the small-order census and the additional corollaries are in the library and are outside the comparison target.

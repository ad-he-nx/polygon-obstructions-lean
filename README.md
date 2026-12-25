# Every non-word-representable graph contains an induced gluing of polygons

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

A graph is word-representable if its vertices can be written in a word in which every vertex occurs and two distinct letters alternate exactly when their vertices are adjacent. Kitaev asked for a description by forbidden induced subgraphs.

The forbidden graphs are obtained by gluing polygons. Each polygon has a direction and a positive integer weight. Take as many copies as its weight specifies and pair the sides in opposite directions. A triangle contributes one copy of its weight to a list. A polygon of length $k\geq4$ contributes $k-4$ copies. The list must have no partition into two parts of equal sum.

The corners of every polygon are distinct. A quadrilateral has at least one missing diagonal, and a polygon of length at least five has no chord. Edges left unspecified by these conditions are free.

## Main statement

[`UP0511.theorem1_full`](UP0511/Bound/Theorem.lean) proves both parts of Theorem 1.

* A finite simple graph is word-representable if and only if it has no induced subgraph obtained by the construction.
* On $n\geq3$ vertices it suffices to use at most $2^n$ polygons before taking copies. Each polygon has length at most $n$ and weight strictly less than $(n^3+1)^{2^n}$.

## Proof

[Words](UP0511/Words.lean) defines alternation and induced copies. [Polygons](UP0511/Polygons.lean) specifies the permitted chords. [Pairing](UP0511/Pairing.lean) relates the balance equations to the pairing of individual sides. A signed weight records the orientation and the number of copies. [Compression](UP0511/Compression.lean) and [the bounded construction](UP0511/Bound/Theorem.lean) give the size bounds.

The separate theorem `UP0511.Census.throughSeven` checks the table through seven vertices. There is one minimal obstruction on six vertices and there are ten on seven vertices, up to isomorphism.

## Verification

The proof uses Lean 4.35.0 and its standard library. The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) states the comparison targets independently. Its `sorry` placeholders mark the statements to be proved. [Solution.lean](Solution.lean) imports the proofs and prints their axiom dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check the examples and the census through seven vertices, run

```sh
lake build Checks
lake env lean --trust=0 Audit.lean
python3 Supplement/census.py
```

The Python enumeration checks the eleven minimal obstructions against the polygon lists in [Checks](Checks). The proof of Theorem 1 is independent of the enumeration.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the original files and the changes to the proof library.

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25618512) · [Zenodo v1](https://zenodo.org/records/25173282)

# GKZSeries for Macaulay2

Formal series solutions and structure analysis of homogeneous GKZ (A-hypergeometric) systems in Macaulay2.
The package computes, in exact arithmetic and for every rational parameter, resonant or not, the exponent lattices, the
distribution of the logarithmic degrees of all coefficients, bases of formal series solutions in the direction of a weight,
the holonomic rank, the ranks of all Euler–Koszul homology modules and the structure of the rank jumps.

## Installation

The package is a single file `GKZSeries.m2` for Macaulay2 1.24 or later. It uses only `Core` and the
package `Polyhedra`, which is distributed with Macaulay2.

```
installPackage("GKZSeries", FileName => "path/to/GKZSeries.m2")
needsPackage "GKZSeries"
```

The tests run with `M2 --script tests/run-tests.m2` in the package directory.

## Quick start

```
needsPackage "GKZSeries"
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
triangulation G          -- {{0, 1}, {1, 3}}
normalizedVolume G       -- 4
gkzRank G                -- 5
rankJump G               -- 1
logarithmicProfile G     -- {5, 0, 0}
eulerKoszulRanks G       -- {5, 1, 0}
B = seriesBasis G
seriesString(B#2, 12)    -- "x0^(-1)*x1^2"
```

The full manual, with the mathematical background, the API reference, the algorithms, the validation, benchmarks and
limitations, is `docs/manual.md`.

## Citation

Please cite GKZSeries and the three papers that provide its mathematical background.

- [HG] R. Nakano, [*Logarithmic series solutions and rank jumps of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/logarithmic-series-rank-jumps/logarithmic-series-rank-jumps.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [VK] R. Nakano, [*Variation of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-variation/koszul-column-variation.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).
- [CP] R. Nakano, [*Partitions of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*](https://github.com/NAKANORyunosuke/GKZSeries-papers/blob/007bdc8e6fc882da8b592709bda2360a47fe681d/koszul-column-partitions/koszul-column-partitions.pdf), preprint, 2026. GKZSeries-papers, tag v1 (commit 007bdc8).

```bibtex
@misc{GKZSeries,
  author = {Nakano, Ryunosuke},
  title  = {GKZSeries: formal series solutions of homogeneous GKZ systems},
  year   = {2026},
  note   = {Risa/Asir, Macaulay2 and Julia packages}
}
```

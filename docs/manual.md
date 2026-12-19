# GKZSeries for Macaulay2 manual

Formal series solutions and structure analysis of homogeneous GKZ systems in Macaulay2, in exact arithmetic.

## 1. Installation

The package is a single file `GKZSeries.m2` for Macaulay2 1.24 or later. It uses only `Core` and the
package `Polyhedra`, which is distributed with Macaulay2.

```
installPackage("GKZSeries", FileName => "path/to/GKZSeries.m2")
needsPackage "GKZSeries"
```

The tests run with `M2 --script tests/run-tests.m2` in the package directory.

## 2. Quick start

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

## 3. Mathematical background

Let `A` be an integer matrix of rank `d` with `n` columns whose row space contains `(1, …, 1)`, let `β` be a
rational vector and let `w` be a weight for which the initial ideal `in_w(I_A)` of the toric ideal is a
monomial ideal. The package computes the formal series solutions of the GKZ system `H_A(β)` in the
direction of `w` and the algebraic data that controls their logarithms, for every parameter `β`,
resonant or not.

The computation follows [HG].

- The weight `w` gives the regular triangulation `Δ_w` ([HG] §2.1, [St] Theorem 8.3). The solutions
  split along exponent lattices `Λ` ([HG] Lemma 2.2). For each lattice, the set `U` of nonintegral
  coordinates and the good faces of `Δ_w` relative to `U` define a module of Stanley–Reisner type
  `N_Λ` of a relative simplicial complex, which we call the relative face module.
- The births of the good faces give a filtration `N_r` of `N_Λ` by generating degrees ([HG] Lemma 3.1).
  With the forms `Θ` of the Euler operators, `h_r(D) = dim H_0(Θ; N_Λ/N_r)_D`, and these numbers give
  the generating function `P(t)` of the logarithmic degrees of the coefficients, the holonomic rank
  `P(1)` and the cumulative numbers `C_q` ([HG] Theorem 1.1).
- Bases of series adapted to the filtrations are constructed lattice by lattice ([HG] Propositions 2.5
  and 3.4), with the leading coefficients and their logarithmic degrees ([HG] Proposition 3.6).
- A support is realized, and the lowest points of its stratum are actual exponents, when some series has a
  term of least weight at a lowest point of the stratum ([HG] §6.2, first paragraph). For a weight that is
  generic with respect to the lattice, these agree with the exponents in the sense of [SST] by
  [Ok] Theorem 7.11 (2); for other weights, lowest points of several strata may share the least weight.
- The Koszul homology of `Θ` on `N_Λ` gives the ranks of all Euler–Koszul homology modules
  ([HG] Theorem 4.5, Corollary 5.3). The rank jump is the sum of the contributions of the lattices, and
  a lattice contributes exactly when `N_Λ` is not Cohen–Macaulay ([HG] Lemma 5.1, Corollary 5.4).
- Near `β`, the same data at `β + η` come from links of faces ([HG] Lemma 5.9, Theorem 5.10,
  Corollary 5.11), and the parameters where the Euler–Koszul ranks jump are cut out by ideals of minors
  of a minimal free resolution ([HG] Lemma 5.7, Corollary 5.8).
- Standard pairs and fake exponents follow [SST] Theorem 3.2.10.
- The numbers `c_p(s,t;D)` can also be computed from the relative links of the faces of the birth
  interval ([VK] Theorem 3.3, Corollary 3.4) and from the vanishing orders of cycle polynomials
  ([VK] Proposition 4.4). When the projected columns vary, the jump ideals of the Koszul differential
  follow [VK] Theorem 4.5 and Corollaries 4.8 and 4.9. The spectral sequence of the filtration follows
  [VK] Theorem 5.4.

References

- [HG] R. Nakano, *Logarithmic series solutions and rank jumps of homogeneous A-hypergeometric systems*, GKZSeries-papers, tag v1 (commit 007bdc8), https://github.com/NAKANORyunosuke/GKZSeries-papers/tree/007bdc8e6fc882da8b592709bda2360a47fe681d.
- [VK] R. Nakano, *Variation of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*, GKZSeries-papers, tag v1 (commit 007bdc8).
- [SST] M. Saito, B. Sturmfels and N. Takayama, *Gröbner Deformations of Hypergeometric Differential Equations*, Springer, 2000.
- [St] B. Sturmfels, *Gröbner Bases and Convex Polytopes*, American Mathematical Society, 1996.
- [Ok] G. Okuyama, *Finite directional coefficient modules over Euler fibers of A-hypergeometric systems*, preprint, arXiv:2609.02449v3.

## 4. Input assumptions

- `A` is an integer matrix. Its rows may be dependent; the package keeps a maximal set of independent
  rows, and the Euler equations must be consistent for the lattices to exist (otherwise
  `isConsistent G` is false and the space of solutions is zero).
  For inconsistent Euler equations, the Euler operators of all rows generate the unit ideal:
  `fakeIndicialIdeal G` is `{1}`, the fake exponents, the unrealized fake exponents, the actual
  exponents, the series basis and `latticeContributions G` are empty, the profiles are zero,
  `gkzRank G` and `rankJump G` are 0, and `normalizedVolume G` is unchanged. The standard pairs do not
  depend on `β`. The rank jump `gkzRank G - normalizedVolume G` is used for consistent systems only,
  where a negative value is an internal check failure; the identities with the sum of the excesses and the
  alternating sum of the higher Euler–Koszul ranks are checked there. These results do not depend on the
  order of the rows.
- The row space of `A` contains `(1, …, 1)` (homogeneity). Otherwise the input is refused as
  unsupported.
- `β` and `w` are exact rational numbers, given as integers, rationals or strings such as `"-3/4"`.
  Floating-point numbers are refused. Symbolic parameters are not supported.
- `w` must be generic: `in_w(I_A)` must be a monomial ideal for the convention that the initial term is
  the term of largest weight. Otherwise the input is refused; the package never perturbs `w`.
- Indices of columns, faces, lattices and degrees are integers starting at 0.
- Weight bounds for truncation and substitution must be nonnegative exact rationals.
  A box uses exact rational corners. The enumeration intersects each stratum with the box
  before computing coefficients.
- Three kinds of stops are distinguished: invalid input, unsupported input and a resource limit. A
  resource limit never means that a space is zero.
- For the relative face module, the projected columns must have full row rank, the columns of every
  good face must be independent and the good faces must be closed under passing to larger faces in
  between (order-convex).

## 5. API reference

| Purpose | Function |
|---|---|
| Relative face module | `relativeFaceModule(columns, goodFaces, NVertices => n)` |
| `e`, good faces, births, minimal good faces | `nforms`, `goodFaces`, `faceBirths`, `minimalGoodFaces` |
| `c_p(s,t;D)` | `intervalHomology(N, s, t, p, D, Backend => "support")` (also `"direct"`, `"link"`, `"cycles"`) |
| Number of independent cycles of the `"cycles"` backend | `cycleCount(N, s, t, p, D)` |
| All nonzero `c_p(s,t;D)`, `h_r(D)` | `intervalHomologyTable N`, `quotientDimensions N` |
| `P(t)`, `C_q`, logarithm-free solutions, `P(1)` | `logarithmicProfile`, `cumulativeDimensions`, `logarithmFreeDimension`, `solutionDimension` |
| Koszul homology and its sums | `koszulDimensions`, `eulerKoszulRanks` |
| Spectral sequence of the filtration | `spectralSequenceData(N, Verify => false)`, `imageRankDirect(N, p, s, t, D)` |
| GKZ system | `gkzSystem(A, beta, w)`, `isConsistent`, `systemRank` |
| Toric ideal, initial ideal, triangulation, volume | `toricIdeal`, `initialIdeal`, `triangulation`, `normalizedVolume` |
| Facets with their lattice indices | `simplexIndices` |
| Exponent lattices and their modules | `exponentLattices`, `relativeFaceModules` |
| Profile, holonomic rank, rank jump, Euler–Koszul ranks | `logarithmicProfile G`, `gkzRank`, `rankJump`, `eulerKoszulRanks G` |
| Base points and series bases | `canonicalBase`, `seriesBasis` |
| Coefficients and truncations | `seriesCoefficient(S, v)`, `truncatedSeries(S, K)`, `seriesInBox(S, lower, upper)`, `seriesString(S, K)` |
| Checks | `checkSeries(S, K)`, `checkBasisIndependence G` |
| Leading data | `leadingGroups`, `coefficientModules`, `leadingLogarithmicProfile`, `jointLogarithmicProfile` |
| Exponents | `standardPairs`, `fakeIndicialIdeal`, `fakeExponents`, `actualExponents`, `unrealizedFakeExponents` |
| Structure | `spectralSequenceData G`, `latticeContributions`, `parameterNeighborhood`, `nearbyParameter(G, eta)` |
| Jump ideals of the parameter | `jumpIdeals G` |
| Column variation | `columnJumpIdeals(columns, faces, s, t, p, D, NVariables => m)`, `rankDrop(J, point)` |

`spectralSequenceData`, `faceBirths` and `gkzRank` avoid clashes with existing Macaulay2 names.

### Components of the results

| Result | Keys |
|---|---|
| `ExponentLattice` | `"label"`, `"lambda"`, `"U"`, `"V"`, `"eta"`, `"simplexCount"`, `"goodFaces"`, `"module"`, `"simplices"` |
| `spectralSequenceData N` | `"E1"`, `"differentialRanks"`, `"survivors"`, `"pages"`, `"imageRanks"` |
| `spectralSequenceData G` | `"lattices"`, `"E1"`, `"differentialRanks"`, `"EInfinity"`, `"pages"`, `"cancellationPages"`, `"coefficientImages"`, `"ranks"` |
| `latticeContributions G` (each) | `"lattice"`, `"simplexCount"`, `"profile"`, `"ranks"`, `"koszul"`, `"excess"`, `"cohenMacaulay"` |
| `parameterNeighborhood G` | `"epsilon"`, `"facets"`, `"inverses"`, `"links"`, `"jumpArrangement"`, `"strata"` |
| `nearbyParameter(G, eta)` | `"eta"`, `"method"`, `"pairs"`, `"labels"`, `"profile"`, `"ranks"` |
| `jumpIdeals G` | `"variables"`, `"betti"`, `"genericRanks"`, `"differentials"`, `"I"`, `"J"` |
| `columnJumpIdeals(...)` | `"nvariables"`, `"interval"`, `"p"`, `"D"`, `"genericRank"`, `"ideals"`, `"splitIdeals"`, `"orders"` |

An ideal is a list of polynomials, each a list of `{exponents, coefficient}` in decreasing degree reverse
lexicographic order with leading coefficient one, and the list is the reduced Gröbner basis.

## 6. Algorithms

The three implementations share the mathematical specification but not code; where the principle of a step can be changed, it differs between the languages.

| Step | Principle |
|---|---|
| Toric ideal | `saturate` of the ideal of the binomials of a basis of `ker A` |
| `in_w(I_A)` and genericity | `leadTerm(1, g)` of a Gröbner basis for the `Weights` order |
| Triangulation | `independentSets` of `in_w(I_A)` |
| Volume | `degree(S/I_A)`, compared with the sum over the triangulation |
| Residue classes `ℤA/ℤA_σ` | Smith normal forms of `A` and of `A_σ` in a basis of `ℤA` |
| Lattice index of a facet | The product of the invariant factors, compared with `abs(det A_σ)/g` |
| Semigroup membership | Integer programming with Gröbner bases (Conti–Traverso), without faces of the cone |
| Lattice points of strata | `latticePoints` of the package `Polyhedra` |
| Koszul homology `c_p(s,t;D)` | Hilbert functions of `HH_p` of `koszul` tensored with the subquotient `N_t/N_s` |
| Coefficient spaces `M_D` | Degree by degree: the candidates `s_j b` (`b` in the basis of the previous degree) and the generators `s^F` of the minimal good faces are reduced by the Gröbner basis of the presentation of `M` with one generator for each minimal good face (`coker` and `basis`); the greedy choice is `columnRankProfile`; the multiplication matrices give the dual coordinates of any monomial |
| Leading coefficient spaces | Hilbert functions of quotient rings for the dimensions; the basis is chosen in the coordinates of `M_D` modulo `A_{a-1}`, scanning only the candidates `s_j b` (`b` chosen in the previous degree) and `s^{I∪F}` (`I` in the group and `F` a minimal good face with `D` elements in `I∪F`) |
| Standard pairs | Built-in `standardPairs` |
| Jump ideals of a column variation | Smith form with gcd and lcm normalization in one variable, minors in several variables |
| Minimal free resolution for the jump ideals | `pushForward` and `res` |
| Cohen–Macaulay test | Auslander–Buchsbaum formula |
| `link` backend | Cohomology of the total complex of the double complex of relative links |

## 7. Examples

```
H = gkzSystem({{1,1,1,1},{0,1,0,1},{0,0,1,1}}, {"0","0","0"}, {"0","0","0","1"})
logarithmicProfile H                        -- {1, 1, 0, 0}
seriesString((seriesBasis H)#1, 2)          -- "log(x0) - log(x1) - log(x2) + log(x3)"
G = gkzSystem({{1,1,1,1},{0,1,3,4}}, {"1","2"}, {"1","0","10","2"})
apply(latticeContributions G, c -> c#"excess")
(nearbyParameter(G, {1, 0}))#"ranks"
(jumpIdeals G)#"J"
```

## 8. Validation

Every value tested comes from hand computation, the literature or an independent reference
implementation of the author (not distributed), never from the output of this package. Agreement of the
three implementations (Risa/Asir, Macaulay2, Julia), which are written independently from the same
mathematical specification and use different principles where possible, is used as an additional check
and never as the only evidence.

- Shared test cases: 43 relative face modules (expected values from hand computation, [VK] Example 6.1 and
  the reference implementation), 24 GKZ systems with `d ≤ 3` and `n ≤ 4` (hand computation and examples of [HG]),
  12 series cases (hand computation; the binomial series and the Γ-series of the conic, of the Gauss system and
  of the Appell `F_1` system from the literature), 2 structure cases and 3 cases of the jump ideals of a column
  variation.
- Lattice indices of the facets, the facets giving each lattice, the fake indicial ideal (the fake exponents
  are zeros of its generators), expansions in boxes and invariance under a permutation of the columns are
  checked in all three languages.
- Holonomic ranks agree with the `Dmodules` package of Macaulay2 on all hand cases and on 394 parameters.
- A sweep of 851 parameters (`d ≤ 5`, `n ≤ 8`, including Appell `F_1` and Lauricella `F_D` with three
  variables) checks: agreement of the three implementations on profiles, ranks, volumes, base points,
  fake and actual exponents, standard pairs and the coefficients of 3081 series; substitution of every
  truncated series into the Euler and toric equations; linear independence of the bases; the leading
  data against initial forms of the series; invariance under row operations, column permutations and
  changes of `w` within the same chamber; the formulas of [HG] §5.3 against direct computation at 7841
  nearby parameters; and the jump ideals pointwise.
- At relative weight 1 the coefficient rows have rank 2600 and 472 are empty. Extending 489
  series to the largest minimum weight of a stratum in their lattice gives rank 3081 over the
  rationals. Each extension agrees with the original truncation on restriction.
- Each test suite also checks internal identities between ranks, profiles, Koszul homology and the
  spectral sequence of the filtration.

## 9. Benchmarks

Times in seconds on the inputs below (the conic, the quartic with a rank jump, the Gauss system, five points in the plane, Appell `F_1`, Lauricella `F_D` in three variables and an octagon of eight points). The backends compare the direct computation of `c_p(s,t;D)` with the `link` and `cycles` computations on every cell. The numbers describe these inputs only; no uniform speed-up is claimed. Each input and language was stopped after 300 seconds (420 seconds for Julia, including loading and a warm-up run), and "stopped" would mark a step that did not finish; in this run every step finished. The Risa/Asir times are CPU times, which can exceed the wall-clock time.

### Input sizes (Julia)

| input | (d, n, n-d) | volume | lattices | relative faces | max cycles | cells beyond the cycle limit | holonomic rank | max log degree |
|---|---|---|---|---|---|---|---|---|
| conic-resonant | (2, 3, 1) | 2 | 2 | 5 | 1 | 0 | 2 | 0 |
| quartic-jump | (2, 4, 2) | 4 | 3 | 7 | 0 | 0 | 5 | 0 |
| gauss-resonant | (3, 4, 1) | 2 | 1 | 12 | 10 | 0 | 2 | 1 |
| plane-five | (3, 5, 2) | 4 | 2 | 10 | 22 | 12 | 4 | 1 |
| appell-f1 | (4, 6, 2) | 3 | 1 | 32 | 43 | 40 | 3 | 1 |
| lauricella-fd3 | (5, 8, 3) | 4 | 1 | 80 | 231 | 66 | 4 | 1 |
| octagon | (3, 8, 5) | 32 | 28 | 54 | 10 | 0 | 33 | 1 |

### Stages (Macaulay2)

| input | construction | coefficient modules | log degrees | series basis | spectral sequence | total |
|---|---|---|---|---|---|---|
| conic-resonant | 0.016 | 0.164 | 0.004 | 0.000 | 0.001 | 0.184 |
| quartic-jump | 0.091 | 0.265 | 0.003 | 0.000 | 0.067 | 0.426 |
| gauss-resonant | 0.091 | 0.168 | 0.081 | 0.000 | 0.002 | 0.342 |
| plane-five | 0.123 | 0.253 | 0.009 | 0.000 | 0.002 | 0.388 |
| appell-f1 | 0.290 | 0.295 | 0.155 | 0.000 | 0.004 | 0.744 |
| lauricella-fd3 | 0.536 | 1.265 | 0.810 | 0.000 | 0.009 | 2.622 |
| octagon | 0.496 | 3.670 | 0.021 | 0.001 | 0.006 | 4.194 |

### Backends for the interval homology `c_p(s,t;D)`


All cells `(s,t,p,D)` of every relative face module of the input, on fresh modules (no shared caches). The cycles column omits the cells beyond the cycle limit; the number of cycles is computed before the timing, on another module.
| input | language | cells | direct | link | cycles (cells) |
|---|---|---|---|---|---|
| conic-resonant | Macaulay2 | 37 | 0.095 | 0.003 | 0.030 (37) |
| quartic-jump | Macaulay2 | 38 | 0.034 | 0.005 | 0.124 (38) |
| gauss-resonant | Macaulay2 | 100 | 0.136 | 0.022 | 0.493 (100) |
| plane-five | Macaulay2 | 109 | 0.171 | 0.021 | 0.704 (97) |
| appell-f1 | Macaulay2 | 225 | 0.252 | 0.376 | 1.628 (185) |
| lauricella-fd3 | Macaulay2 | 441 | 0.752 | 3.432 | 7.245 (375) |
| octagon | Macaulay2 | 247 | 0.479 | 0.150 | 1.121 (247) |

## 10. Limitations

- Only rational parameters are supported.
- All computations are exact; the cost grows quickly with `n`, with the volume and with the number of
  good faces. The `cycles` backend refuses cycle graphs with more than 14 independent cycles.
- Enumeration for a column variation is limited to 200000 candidate minors per ideal,
  including the splitting condition for each maximal face. For the differential in one variable,
  products of monic Smith factors give the determinantal ideals without enumerating minors.
- The hand-computed test cases of GKZ systems are small (`d ≤ 3`, `n ≤ 4`); larger systems are covered
  by the sweep only.
- Truncated substitution checks a series only up to the chosen weight.
- The monomial order uses primitive weights and can subtract a vector in the row space of `A`. This preserves comparisons within each fiber. Series cuts use the original weight. The chosen weights and Laurent exponents must be below `2^30`. Weighted degrees must be below `2^31`, including in intermediate calculations. A large weighted calculation may therefore reach a resource limit even when its input monomials fit.

## 11. Citation information

Please cite the papers and the package.

- [HG] R. Nakano, *Logarithmic series solutions and rank jumps of homogeneous A-hypergeometric systems*, GKZSeries-papers, tag v1 (commit 007bdc8), https://github.com/NAKANORyunosuke/GKZSeries-papers/tree/007bdc8e6fc882da8b592709bda2360a47fe681d.
- [VK] R. Nakano, *Variation of the columns in the Koszul complexes for logarithmic series solutions of homogeneous A-hypergeometric systems*, GKZSeries-papers, tag v1 (commit 007bdc8).

```bibtex
@misc{GKZSeries,
  author = {Nakano, Ryunosuke},
  title  = {GKZSeries: formal series solutions of homogeneous GKZ systems},
  year   = {2026},
  note   = {Risa/Asir, Macaulay2 and Julia packages}
}
```
